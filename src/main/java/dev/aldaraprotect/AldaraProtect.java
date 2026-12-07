package dev.aldaraprotect;

import net.kyori.adventure.text.Component;
import net.kyori.adventure.text.event.ClickEvent;
import net.kyori.adventure.text.event.HoverEvent;
import net.kyori.adventure.text.format.NamedTextColor;
import org.bukkit.Bukkit;
import org.bukkit.Chunk;
import org.bukkit.Location;
import org.bukkit.Material;
import org.bukkit.OfflinePlayer;
import org.bukkit.World;
import org.bukkit.WorldBorder;
import org.bukkit.block.BlockState;
import org.bukkit.block.Chest;
import org.bukkit.block.Container;
import org.bukkit.block.ShulkerBox;
import org.bukkit.command.Command;
import org.bukkit.command.CommandSender;
import org.bukkit.command.PluginCommand;
import org.bukkit.command.TabExecutor;
import org.bukkit.entity.Player;
import org.bukkit.inventory.Inventory;
import org.bukkit.inventory.ItemStack;
import org.bukkit.inventory.meta.BlockStateMeta;
import org.bukkit.plugin.Plugin;
import org.bukkit.plugin.java.JavaPlugin;
import org.bukkit.scheduler.BukkitRunnable;

import java.lang.reflect.Method;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.UUID;

/**
 * AldaraProtect
 *
 * Own feature (needs GriefPrevention for the user form):
 *   /aldaraprotect stash [item:<hand|material>] [user] [exact] [r:<blocks>] [world:<name>]
 *   /aldaraprotect stash claims <user>
 *   /aldaraprotect stash stop
 *
 * Shortcuts that run the real plugin's command as the sender (permissions of that plugin still apply):
 *   CoreProtect: inspect, lookup, rollback, restore, undo, near
 *   InvSee++:    invsee, endersee, invgive, invclear, invclone, endergive, enderclear, enderclone
 */
public final class AldaraProtect extends JavaPlugin implements TabExecutor {

    private static final int MAX_PENDING = 8;        // async chunk loads in flight at once
    private static final int MAX_SHOWN = 25;         // lines printed per result list
    private static final long MAX_CHUNKS = 400_000L; // safety cap
    private static final double HUGE_BORDER = 10_000; // above this, r:<blocks> is required

    private static final String PERM_STASH = "aldaraprotect.stash";
    private static final String PERM_COREPROTECT = "aldaraprotect.coreprotect";
    private static final String PERM_INVSEE = "aldaraprotect.invsee";

    /** A sub-command that is forwarded to another plugin's command. */
    private record Bridge(String target, String permission, String plugin) { }

    private static final Map<String, Bridge> BRIDGES = new LinkedHashMap<>();
    private static final Map<String, String> ALIASES = Map.of(
            "i", "inspect", "l", "lookup", "rb", "rollback", "rs", "restore");

    static {
        for (String s : List.of("inspect", "lookup", "rollback", "restore", "undo", "near")) {
            BRIDGES.put(s, new Bridge("coreprotect " + s, PERM_COREPROTECT, "CoreProtect"));
        }
        for (String s : List.of("invsee", "endersee", "invgive", "invclear", "invclone",
                "endergive", "enderclear", "enderclone")) {
            BRIDGES.put(s, new Bridge(s, PERM_INVSEE, "InvSee++"));
        }
    }

    private ScanTask scan;

    // GriefPrevention, hooked by reflection so there is no compile-time dependency
    private Object gpStore;
    private Method gpGetClaimAt;
    private Method gpGetClaims;
    private Method claimOwnerName;
    private Method claimOwnerId;
    private Method claimLesser;
    private Method claimGreater;
    private Method claimArea;

    private record Hit(World world, int x, int y, int z, Material type, int count, String owner) { }

    private record ChunkRef(World world, int x, int z) { }

    /** The rectangle of one GriefPrevention claim (block coordinates, inclusive). */
    private record ClaimBox(World world, int minX, int maxX, int minZ, int maxZ, String ownerName) {
        boolean contains(Location l) {
            return world.equals(l.getWorld())
                    && l.getBlockX() >= minX && l.getBlockX() <= maxX
                    && l.getBlockZ() >= minZ && l.getBlockZ() <= maxZ;
        }
    }

    @Override
    public void onEnable() {
        PluginCommand cmd = getCommand("aldaraprotect");
        if (cmd != null) {
            cmd.setExecutor(this);
            cmd.setTabCompleter(this);
        }
        hookGriefPrevention();
    }

    private void hookGriefPrevention() {
        Plugin gp = getServer().getPluginManager().getPlugin("GriefPrevention");
        if (gp == null || !gp.isEnabled()) {
            return;
        }
        try {
            gpStore = gp.getClass().getField("dataStore").get(gp);
            ClassLoader cl = gp.getClass().getClassLoader();
            Class<?> claimClass = Class.forName("me.ryanhamshire.GriefPrevention.Claim", true, cl);
            gpGetClaimAt = gpStore.getClass().getMethod("getClaimAt", Location.class, boolean.class, claimClass);
            claimOwnerName = claimClass.getMethod("getOwnerName");
            claimLesser = claimClass.getMethod("getLesserBoundaryCorner");
            claimGreater = claimClass.getMethod("getGreaterBoundaryCorner");
            claimArea = claimClass.getMethod("getArea");
            try {
                claimOwnerId = claimClass.getMethod("getOwnerID");
            } catch (NoSuchMethodException ignored) {
                claimOwnerId = null; // fall back to matching by name
            }
            try {
                gpGetClaims = gpStore.getClass().getMethod("getClaims");
            } catch (NoSuchMethodException ignored) {
                gpGetClaims = null;
            }
            getLogger().info("Hooked into GriefPrevention.");
        } catch (Throwable t) {
            gpStore = null;
            getLogger().warning("Could not hook GriefPrevention (claim info disabled): " + t);
        }
    }

    private String ownerAt(Location loc) {
        if (gpStore == null) {
            return null;
        }
        try {
            Object claim = gpGetClaimAt.invoke(gpStore, loc, true, null);
            return claim == null ? null : (String) claimOwnerName.invoke(claim);
        } catch (Throwable t) {
            return null;
        }
    }

    /** True if the GriefPrevention claim belongs to this player (matched by UUID when known, else by name). */
    private boolean ownedBy(Object claim, UUID uuid, String name) throws ReflectiveOperationException {
        if (uuid != null && claimOwnerId != null && uuid.equals(claimOwnerId.invoke(claim))) {
            return true;
        }
        String n = (String) claimOwnerName.invoke(claim);
        return n != null && n.equalsIgnoreCase(name);
    }

    // ------------------------------------------------------------------ commands

    @Override
    public boolean onCommand(CommandSender sender, Command command, String label, String[] args) {
        if (args.length == 0) {
            help(sender);
            return true;
        }
        String sub = canonical(args[0]);
        String[] rest = Arrays.copyOfRange(args, 1, args.length);
        if (sub.equals("stash")) {
            if (!sender.hasPermission(PERM_STASH)) {
                noPermission(sender);
            } else {
                stash(sender, rest);
            }
            return true;
        }
        Bridge bridge = BRIDGES.get(sub);
        if (bridge == null) {
            help(sender);
        } else if (!sender.hasPermission(bridge.permission())) {
            noPermission(sender);
        } else {
            runBridge(sender, bridge, rest);
        }
        return true;
    }

    private static String canonical(String s) {
        String l = s.toLowerCase(Locale.ROOT);
        return ALIASES.getOrDefault(l, l);
    }

    private static void noPermission(CommandSender s) {
        msg(s, "You don't have permission for that.", NamedTextColor.RED);
    }

    private void help(CommandSender s) {
        boolean any = false;
        if (s.hasPermission(PERM_STASH)) {
            helpStash(s);
            any = true;
        }
        if (s.hasPermission(PERM_COREPROTECT)) {
            msg(s, "/aldaraprotect inspect   (toggle the CoreProtect inspector)", NamedTextColor.YELLOW);
            msg(s, "/aldaraprotect lookup|rollback|restore <u:user t:time r:radius a:action i:include e:exclude>", NamedTextColor.YELLOW);
            msg(s, "/aldaraprotect undo | near", NamedTextColor.YELLOW);
            any = true;
        }
        if (s.hasPermission(PERM_INVSEE)) {
            msg(s, "/aldaraprotect invsee|endersee <player>", NamedTextColor.YELLOW);
            msg(s, "/aldaraprotect invgive|invclear|invclone|endergive|enderclear|enderclone ...", NamedTextColor.YELLOW);
            any = true;
        }
        if (!any) {
            noPermission(s);
        }
    }

    private void helpStash(CommandSender s) {
        msg(s, "/aldaraprotect stash [item:<hand|material>] [user] [exact] [r:<blocks>] [world:<name>]", NamedTextColor.YELLOW);
        msg(s, "   with a user, only that player's claims are scanned", NamedTextColor.GRAY);
        msg(s, "/aldaraprotect stash claims <user>", NamedTextColor.YELLOW);
        msg(s, "/aldaraprotect stash stop", NamedTextColor.YELLOW);
    }

    private static void msg(CommandSender s, String text, NamedTextColor color) {
        s.sendMessage(Component.text(text, color));
    }

    private static String dimension(World w) {
        return switch (w.getEnvironment()) {
            case NETHER -> "minecraft:the_nether";
            case THE_END -> "minecraft:the_end";
            default -> "minecraft:overworld";
        };
    }

    private static String tpCommand(World w, int x, int y, int z) {
        return "/execute in " + dimension(w) + " run tp @s " + x + " " + y + " " + z;
    }

    // ------------------------------------------------------------------ CoreProtect / InvSee++ bridge

    private void runBridge(CommandSender sender, Bridge bridge, String[] rest) {
        String root = bridge.target().split(" ", 2)[0];
        if (getServer().getPluginCommand(root) == null) {
            msg(sender, bridge.plugin() + " doesn't seem to be installed (there is no /" + root + " command).", NamedTextColor.RED);
            return;
        }
        // The first words are fixed, so the sender can only add arguments to that one command.
        // It runs as the sender, so the target plugin's own permission checks still apply.
        String line = rest.length == 0 ? bridge.target() : bridge.target() + " " + String.join(" ", rest);
        Bukkit.dispatchCommand(sender, line);
    }

    // ------------------------------------------------------------------ /aldaraprotect stash

    private void stash(CommandSender sender, String[] a) {
        if (a.length == 0) {
            helpStash(sender);
            return;
        }
        switch (a[0].toLowerCase(Locale.ROOT)) {
            case "claims" -> listClaims(sender, a);
            case "stop" -> {
                if (scan == null) {
                    msg(sender, "No scan is running.", NamedTextColor.GRAY);
                } else {
                    scan.stop();
                    scan = null;
                    msg(sender, "Scan stopped.", NamedTextColor.YELLOW);
                }
            }
            default -> startScan(sender, a);
        }
    }

    private void startScan(CommandSender sender, String[] a) {
        if (scan != null) {
            msg(sender, "A scan is already running. Use /aldaraprotect stash stop first.", NamedTextColor.RED);
            return;
        }
        Player player = (sender instanceof Player pl) ? pl : null;

        String spec = "hand";
        boolean exact = false;
        int radius = -1;
        String owner = null;
        World world = null;

        for (String t : a) {
            String l = t.toLowerCase(Locale.ROOT);
            if (l.equals("exact")) {
                exact = true;
            } else if (l.startsWith("item:")) {
                spec = t.substring(5);
                if (spec.isEmpty()) {
                    msg(sender, "Give an item after item: (item:hand or item:diamond_sword).", NamedTextColor.RED);
                    return;
                }
            } else if (l.startsWith("r:")) {
                try {
                    radius = Integer.parseInt(t.substring(2));
                } catch (NumberFormatException e) {
                    msg(sender, "Bad radius: " + t, NamedTextColor.RED);
                    return;
                }
            } else if (l.startsWith("owner:") || !l.contains(":")) {
                // a bare word is the user; owner:<user> still works too
                String name = l.startsWith("owner:") ? t.substring(6) : t;
                if (name.isEmpty()) {
                    msg(sender, "Give a player name.", NamedTextColor.RED);
                    return;
                }
                if (owner != null) {
                    msg(sender, "Only one user can be given.", NamedTextColor.RED);
                    return;
                }
                owner = name;
            } else if (l.startsWith("world:")) {
                world = Bukkit.getWorld(t.substring(6));
                if (world == null) {
                    msg(sender, "Unknown world: " + t.substring(6), NamedTextColor.RED);
                    return;
                }
            } else {
                msg(sender, "Unknown option: " + t, NamedTextColor.RED);
                return;
            }
        }

        Material mat;
        ItemStack exactStack = null;
        if (spec.equalsIgnoreCase("hand")) {
            if (player == null) {
                msg(sender, "From the console, give a material (e.g. item:diamond_sword).", NamedTextColor.RED);
                return;
            }
            ItemStack hand = player.getInventory().getItemInMainHand();
            if (hand.getType().isAir()) {
                msg(sender, "Hold the stolen item in your main hand, or use item:<material>.", NamedTextColor.RED);
                return;
            }
            mat = hand.getType();
            if (exact) {
                exactStack = hand.clone();
                exactStack.setAmount(1);
            }
        } else {
            mat = Material.matchMaterial(spec);
            if (mat == null || mat.isAir() || !mat.isItem()) {
                msg(sender, "Unknown item: " + spec, NamedTextColor.RED);
                return;
            }
            if (exact) {
                msg(sender, "'exact' only works with item:hand (it compares name, enchants and lore).", NamedTextColor.RED);
                return;
            }
        }

        if (owner != null) {
            if (radius > 0) {
                msg(sender, "r:<blocks> can't be combined with a user: the user's claims decide the area.", NamedTextColor.RED);
                return;
            }
            startClaimScan(sender, mat, exactStack, owner, world);
        } else {
            startBorderScan(sender, player, mat, exactStack, world, radius);
        }
    }

    /** Scans only the chunks that overlap this player's GriefPrevention claims. */
    private void startClaimScan(CommandSender sender, Material mat, ItemStack exactStack, String owner, World onlyWorld) {
        if (gpStore == null || gpGetClaims == null) {
            msg(sender, "GriefPrevention isn't hooked, so there are no claims to scan. Leave the user out and use r:<blocks> instead.", NamedTextColor.RED);
            return;
        }
        OfflinePlayer target = Bukkit.getOfflinePlayerIfCached(owner);
        UUID uuid = target == null ? null : target.getUniqueId();

        List<ClaimBox> boxes = new ArrayList<>();
        try {
            for (Object claim : (Collection<?>) gpGetClaims.invoke(gpStore)) {
                if (!ownedBy(claim, uuid, owner)) {
                    continue;
                }
                Location lo = (Location) claimLesser.invoke(claim);
                Location hi = (Location) claimGreater.invoke(claim);
                World w = lo.getWorld();
                if (w == null || (onlyWorld != null && !w.equals(onlyWorld))) {
                    continue;
                }
                boxes.add(new ClaimBox(w,
                        Math.min(lo.getBlockX(), hi.getBlockX()), Math.max(lo.getBlockX(), hi.getBlockX()),
                        Math.min(lo.getBlockZ(), hi.getBlockZ()), Math.max(lo.getBlockZ(), hi.getBlockZ()),
                        (String) claimOwnerName.invoke(claim)));
            }
        } catch (Throwable t) {
            msg(sender, "Claim lookup failed: " + t, NamedTextColor.RED);
            getLogger().warning("Claim lookup failed: " + t);
            return;
        }
        if (boxes.isEmpty()) {
            msg(sender, "No claims found for " + owner + (onlyWorld != null ? " in " + onlyWorld.getName() : "") + ".", NamedTextColor.YELLOW);
            return;
        }

        Set<ChunkRef> chunks = chunksCovering(boxes);
        if (chunks.size() > MAX_CHUNKS) {
            msg(sender, "Those claims cover too much land (" + chunks.size() + " chunks).", NamedTextColor.RED);
            return;
        }

        String shownName = boxes.get(0).ownerName() != null ? boxes.get(0).ownerName() : owner;
        scan = new ScanTask(sender, mat, exactStack, chunks.iterator(), chunks.size(), boxes);
        scan.runTaskTimer(this, 1L, 1L);
        msg(sender, "Scanning " + chunks.size() + " chunk(s) inside " + boxes.size() + " claim(s) of " + shownName
                + " for " + (exactStack != null ? "exact " : "") + mat.name().toLowerCase(Locale.ROOT) + " ...", NamedTextColor.GREEN);
    }

    /** Every chunk that overlaps at least one box, each listed once (neighbouring claims share chunks). */
    private static Set<ChunkRef> chunksCovering(List<ClaimBox> boxes) {
        Set<ChunkRef> chunks = new LinkedHashSet<>();
        for (ClaimBox b : boxes) {
            for (int cx = b.minX() >> 4; cx <= b.maxX() >> 4; cx++) {
                for (int cz = b.minZ() >> 4; cz <= b.maxZ() >> 4; cz++) {
                    chunks.add(new ChunkRef(b.world(), cx, cz));
                }
            }
            if (chunks.size() > MAX_CHUNKS) {
                break; // caller reports it
            }
        }
        return chunks;
    }

    /** Scans a square around the player, or the whole world border (the old behaviour). */
    private void startBorderScan(CommandSender sender, Player player, Material mat, ItemStack exactStack, World world, int radius) {
        if (world == null) {
            world = player != null ? player.getWorld() : Bukkit.getWorlds().get(0);
        }

        WorldBorder wb = world.getWorldBorder();
        double cx;
        double cz;
        double half;
        if (radius > 0) {
            Location base = (player != null && player.getWorld().equals(world)) ? player.getLocation() : wb.getCenter();
            cx = base.getX();
            cz = base.getZ();
            half = radius;
        } else if (wb.getSize() > HUGE_BORDER) {
            msg(sender, "World border is huge (" + (long) wb.getSize() + " blocks). Add r:<blocks> to scan around you, or give a user to scan their claims.", NamedTextColor.RED);
            return;
        } else {
            cx = wb.getCenter().getX();
            cz = wb.getCenter().getZ();
            half = wb.getSize() / 2.0;
        }

        int minCX = Math.floorDiv((int) Math.floor(cx - half), 16);
        int maxCX = Math.floorDiv((int) Math.floor(cx + half), 16);
        int minCZ = Math.floorDiv((int) Math.floor(cz - half), 16);
        int maxCZ = Math.floorDiv((int) Math.floor(cz + half), 16);
        long total = (long) (maxCX - minCX + 1) * (long) (maxCZ - minCZ + 1);
        if (total > MAX_CHUNKS) {
            msg(sender, "Area too large (" + total + " chunks). Use a smaller r:<blocks>.", NamedTextColor.RED);
            return;
        }

        scan = new ScanTask(sender, mat, exactStack, rectangle(world, minCX, maxCX, minCZ, maxCZ), total, null);
        scan.runTaskTimer(this, 1L, 1L);
        msg(sender, "Scanning " + total + " chunks in " + world.getName() + " for "
                + (exactStack != null ? "exact " : "") + mat.name().toLowerCase(Locale.ROOT) + " ...", NamedTextColor.GREEN);
    }

    /** Walks a chunk rectangle lazily, so a big border doesn't need a big list in memory. */
    private static Iterator<ChunkRef> rectangle(World w, int minCX, int maxCX, int minCZ, int maxCZ) {
        return new Iterator<>() {
            private int x = minCX;
            private int z = minCZ;

            @Override
            public boolean hasNext() {
                return x <= maxCX;
            }

            @Override
            public ChunkRef next() {
                ChunkRef ref = new ChunkRef(w, x, z);
                if (++z > maxCZ) {
                    z = minCZ;
                    x++;
                }
                return ref;
            }
        };
    }

    private final class ScanTask extends BukkitRunnable {
        private final CommandSender sender;
        private final Material mat;
        private final ItemStack exact;
        private final Iterator<ChunkRef> chunks;
        private final long total;
        private final List<ClaimBox> boxes; // null = no claim filter (border / radius scan)
        private long finished;
        private long skipped;
        private int pending;
        private boolean stopped;
        private long lastProgress = System.currentTimeMillis();
        private final List<Hit> hits = new ArrayList<>();

        ScanTask(CommandSender sender, Material mat, ItemStack exact,
                 Iterator<ChunkRef> chunks, long total, List<ClaimBox> boxes) {
            this.sender = sender;
            this.mat = mat;
            this.exact = exact;
            this.chunks = chunks;
            this.total = total;
            this.boxes = boxes;
        }

        void stop() {
            stopped = true;
            try {
                cancel();
            } catch (IllegalStateException ignored) {
                // not scheduled
            }
        }

        @Override
        public void run() {
            if (stopped) {
                return;
            }
            while (pending < MAX_PENDING && chunks.hasNext()) {
                ChunkRef ref = chunks.next();
                pending++;
                ref.world().getChunkAtAsync(ref.x(), ref.z(), false).whenComplete((chunk, err) ->
                        Bukkit.getScheduler().runTask(AldaraProtect.this, () -> handle(chunk, err)));
            }
            long now = System.currentTimeMillis();
            if (now - lastProgress > 10_000 && finished < total) {
                lastProgress = now;
                msg(sender, "Scanning... " + (finished * 100 / total) + "%", NamedTextColor.GRAY);
            }
        }

        /** Owner of the claim that contains this spot, or null if it isn't inside the scanned claims. */
        private String claimOwnerAt(Location loc) {
            for (ClaimBox b : boxes) {
                if (b.contains(loc)) {
                    return b.ownerName();
                }
            }
            return null;
        }

        private void handle(Chunk chunk, Throwable err) {
            if (stopped) {
                return;
            }
            pending--;
            finished++;
            if (chunk == null || err != null) {
                skipped++;
            } else {
                for (BlockState st : chunk.getTileEntities()) {
                    if (!(st instanceof Container cont)) {
                        continue;
                    }
                    Location loc = st.getLocation();
                    String owner = null;
                    if (boxes != null) {
                        // the chunk may be shared with someone else's land: skip before reading any inventory
                        owner = claimOwnerAt(loc);
                        if (owner == null) {
                            continue;
                        }
                    }
                    Inventory inv = (cont instanceof Chest chest) ? chest.getBlockInventory() : cont.getInventory();
                    int count = countIn(inv, 0);
                    if (count <= 0) {
                        continue;
                    }
                    if (boxes == null) {
                        owner = ownerAt(loc);
                    }
                    hits.add(new Hit(loc.getWorld(), loc.getBlockX(), loc.getBlockY(), loc.getBlockZ(),
                            st.getType(), count, owner));
                }
            }
            if (finished >= total) {
                finish();
            }
        }

        /** Counts matching items, including ones inside shulker boxes. */
        private int countIn(Inventory inv, int depth) {
            int n = 0;
            for (ItemStack it : inv.getContents()) {
                if (it == null || it.getType().isAir()) {
                    continue;
                }
                boolean match = (exact != null) ? it.isSimilar(exact) : it.getType() == mat;
                if (match) {
                    n += it.getAmount();
                }
                if (depth == 0 && it.getItemMeta() instanceof BlockStateMeta bsm
                        && bsm.hasBlockState() && bsm.getBlockState() instanceof ShulkerBox box) {
                    n += countIn(box.getInventory(), 1);
                }
            }
            return n;
        }

        private void finish() {
            stop();
            if (scan == this) {
                scan = null;
            }
            hits.sort((a, b) -> Integer.compare(b.count(), a.count()));
            msg(sender, "Done: " + hits.size() + " container(s) hold it (" + (finished - skipped)
                    + " chunks scanned, " + skipped + " never generated).",
                    hits.isEmpty() ? NamedTextColor.YELLOW : NamedTextColor.GREEN);

            boolean multiWorld = hits.stream().map(Hit::world).distinct().count() > 1;
            int shown = Math.min(hits.size(), MAX_SHOWN);
            for (int i = 0; i < shown; i++) {
                Hit h = hits.get(i);
                Component line = Component.text(h.count() + "x ", NamedTextColor.YELLOW)
                        .append(Component.text(h.type().name().toLowerCase(Locale.ROOT) + " ", NamedTextColor.GRAY))
                        .append(Component.text((multiWorld ? h.world().getName() + " " : "") + h.x() + " " + h.y() + " " + h.z(), NamedTextColor.WHITE))
                        .append(Component.text(h.owner() == null ? "" : "  claim: " + h.owner(), NamedTextColor.AQUA))
                        .append(Component.text("  [TP]", NamedTextColor.GREEN)
                                .clickEvent(ClickEvent.runCommand(tpCommand(h.world(), h.x(), h.y() + 1, h.z())))
                                .hoverEvent(HoverEvent.showText(Component.text("Teleport next to this container"))));
                sender.sendMessage(line);
            }
            if (hits.size() > shown) {
                msg(sender, "... and " + (hits.size() - shown) + " more. Narrow with a user, world:<name> or r:<blocks>.", NamedTextColor.GRAY);
            }
        }
    }

    // ------------------------------------------------------------------ /aldaraprotect stash claims

    private void listClaims(CommandSender sender, String[] a) {
        if (a.length < 2) {
            helpStash(sender);
            return;
        }
        if (gpStore == null || gpGetClaims == null) {
            msg(sender, "GriefPrevention isn't hooked, so claims can't be listed.", NamedTextColor.RED);
            return;
        }
        String name = a[1];
        OfflinePlayer target = Bukkit.getOfflinePlayerIfCached(name);
        UUID uuid = target == null ? null : target.getUniqueId();
        int found = 0;
        List<Component> lines = new ArrayList<>();
        try {
            Collection<?> all = (Collection<?>) gpGetClaims.invoke(gpStore);
            for (Object claim : all) {
                if (!ownedBy(claim, uuid, name)) {
                    continue;
                }
                Location lo = (Location) claimLesser.invoke(claim);
                Location hi = (Location) claimGreater.invoke(claim);
                World w = lo.getWorld();
                if (w == null) {
                    continue;
                }
                found++;
                if (lines.size() >= MAX_SHOWN) {
                    continue;
                }
                int x = (lo.getBlockX() + hi.getBlockX()) / 2;
                int z = (lo.getBlockZ() + hi.getBlockZ()) / 2;
                int y = w.getHighestBlockYAt(x, z) + 1;
                int area = (int) claimArea.invoke(claim);
                int sx = hi.getBlockX() - lo.getBlockX() + 1;
                int sz = hi.getBlockZ() - lo.getBlockZ() + 1;
                lines.add(Component.text(sx + "x" + sz + " (" + area + " blocks)  ", NamedTextColor.YELLOW)
                        .append(Component.text(w.getName() + " " + x + " " + z, NamedTextColor.WHITE))
                        .append(Component.text("  [TP]", NamedTextColor.GREEN)
                                .clickEvent(ClickEvent.runCommand(tpCommand(w, x, y, z)))
                                .hoverEvent(HoverEvent.showText(Component.text("Teleport to the middle of this claim")))));
            }
        } catch (Throwable t) {
            msg(sender, "Claim lookup failed: " + t, NamedTextColor.RED);
            getLogger().warning("Claim lookup failed: " + t);
            return;
        }
        if (found == 0) {
            msg(sender, "No claims found for " + name + ".", NamedTextColor.YELLOW);
            return;
        }
        msg(sender, name + " owns " + found + " claim(s):", NamedTextColor.GREEN);
        lines.forEach(sender::sendMessage);
        if (found > lines.size()) {
            msg(sender, "... and " + (found - lines.size()) + " more.", NamedTextColor.GRAY);
        }
    }

    // ------------------------------------------------------------------ tab complete

    @Override
    public List<String> onTabComplete(CommandSender sender, Command command, String alias, String[] args) {
        if (args.length == 1) {
            List<String> subs = new ArrayList<>();
            if (sender.hasPermission(PERM_STASH)) {
                subs.add("stash");
            }
            for (Map.Entry<String, Bridge> e : BRIDGES.entrySet()) {
                if (sender.hasPermission(e.getValue().permission())) {
                    subs.add(e.getKey());
                }
            }
            return filter(subs, args[0]);
        }
        String sub = canonical(args[0]);
        String last = args[args.length - 1];
        if (sub.equals("stash")) {
            return sender.hasPermission(PERM_STASH) ? completeStash(args, last) : List.of();
        }
        Bridge bridge = BRIDGES.get(sub);
        if (bridge == null || !sender.hasPermission(bridge.permission())) {
            return List.of();
        }
        return completeBridge(sub, args, last);
    }

    private List<String> completeStash(String[] args, String last) {
        String second = args[1].toLowerCase(Locale.ROOT);
        if (args.length >= 3 && second.equals("claims")) {
            return args.length == 3 ? filter(knownNames(), last) : List.of();
        }
        if (args.length >= 3 && second.equals("stop")) {
            return List.of();
        }
        List<String> opts = new ArrayList<>(List.of("item:hand", "exact", "r:", "world:"));
        if (args.length == 2) {
            opts.add("claims");
            opts.add("stop");
        }
        String ll = last.toLowerCase(Locale.ROOT);
        if (ll.startsWith("item:") && ll.length() >= 7) {
            for (String m : itemNames()) {
                opts.add("item:" + m);
            }
        }
        if (ll.startsWith("world:")) {
            for (World w : Bukkit.getWorlds()) {
                opts.add("world:" + w.getName());
            }
        }
        if (!ll.contains(":") && !hasUserWord(args)) {
            opts.addAll(knownNames());
        }
        return filter(opts, last);
    }

    /** Has a bare user name already been typed (anything before the word being completed)? */
    private static boolean hasUserWord(String[] args) {
        for (int i = 1; i < args.length - 1; i++) {
            String l = args[i].toLowerCase(Locale.ROOT);
            if (!l.contains(":") && !l.equals("exact")) {
                return true;
            }
        }
        return false;
    }

    private List<String> completeBridge(String sub, String[] args, String last) {
        String ll = last.toLowerCase(Locale.ROOT);
        switch (sub) {
            case "lookup", "rollback", "restore" -> {
                List<String> opts = new ArrayList<>(List.of("u:", "t:", "r:", "a:", "i:", "e:",
                        "#preview", "#count", "#verbose", "#silent"));
                if (ll.startsWith("u:")) {
                    for (String n : knownNames()) {
                        opts.add("u:" + n);
                    }
                } else if (ll.startsWith("t:")) {
                    opts.addAll(List.of("t:10m", "t:1h", "t:6h", "t:1d", "t:3d", "t:7d"));
                } else if (ll.startsWith("r:")) {
                    opts.addAll(List.of("r:5", "r:10", "r:20", "r:50", "r:100"));
                } else if (ll.startsWith("a:")) {
                    for (String act : List.of("block", "+block", "-block", "container", "+container",
                            "-container", "click", "kill", "chat", "command", "session", "username")) {
                        opts.add("a:" + act);
                    }
                }
                return filter(opts, last);
            }
            case "invsee", "endersee" -> {
                return args.length == 2 ? filter(knownNames(), last) : List.of();
            }
            case "invclone", "enderclone" -> {
                return args.length <= 3 ? filter(knownNames(), last) : List.of();
            }
            case "invgive", "endergive", "invclear", "enderclear" -> {
                if (args.length == 2) {
                    return filter(knownNames(), last);
                }
                if (args.length == 3 && ll.length() >= 2) {
                    return filter(itemNames(), last);
                }
                return List.of();
            }
            default -> {
                return List.of();
            }
        }
    }

    /** Everyone who has ever joined, online or offline. */
    private static List<String> knownNames() {
        List<String> names = new ArrayList<>();
        for (OfflinePlayer p : Bukkit.getOfflinePlayers()) {
            if (p.getName() != null) {
                names.add(p.getName());
            }
        }
        return names;
    }

    private static List<String> itemNames() {
        List<String> names = new ArrayList<>();
        for (Material m : Material.values()) {
            if (m.isItem() && !m.isLegacy()) {
                names.add(m.name().toLowerCase(Locale.ROOT));
            }
        }
        return names;
    }

    private static List<String> filter(List<String> options, String prefix) {
        String p = prefix.toLowerCase(Locale.ROOT);
        List<String> out = new ArrayList<>();
        for (String o : options) {
            if (o.toLowerCase(Locale.ROOT).startsWith(p)) {
                out.add(o);
                if (out.size() >= 40) {
                    break;
                }
            }
        }
        return out;
    }
}
