import java.io.*;
import java.util.*;
import java.util.concurrent.locks.ReentrantLock;

/**
 * Thread-safe Locking system on a full m-ary tree given in level order.
 */
class ThreadSafe {

    static class FastReader {
        BufferedReader br;
        StringTokenizer st;

        FastReader() {
            br = new BufferedReader(new InputStreamReader(System.in));
        }

        String next() throws IOException {
            while (st == null || !st.hasMoreElements()) {
                String line = br.readLine();
                if (line == null)
                    return null;
                st = new StringTokenizer(line);
            }
            return st.nextToken();
        }
    }

    // ---- Global locks ----
    static ReentrantLock[] nodeLocks;

    public static void main(String[] args) throws Exception {
        FastReader in = new FastReader();
        String tok;

        tok = in.next(); // N
        if (tok == null)
            return;
        int N = Integer.parseInt(tok);
        int m = Integer.parseInt(in.next()); // arity
        int Q = Integer.parseInt(in.next()); // queries

        // Read node names (level order)
        HashMap<String, Integer> id = new HashMap<>(N * 2);
        String[] names = new String[N];
        for (int i = 0; i < N; i++) {
            String nm = in.next();
            names[i] = nm;
            id.put(nm, i);
        }

        // Tree structure derived from level order of a full m-ary tree
        int[] parent = new int[N];
        parent[0] = -1;
        for (int i = 1; i < N; i++)
            parent[i] = (i - 1) / m;

        // Lock state
        boolean[] locked = new boolean[N];
        int[] lockedBy = new int[N];
        Arrays.fill(lockedBy, -1);

        // Count of locked nodes in subtree of each node (excluding the node itself)
        int[] subLockedCnt = new int[N];

        // Init per-node locks
        nodeLocks = new ReentrantLock[N];
        for (int i = 0; i < N; i++)
            nodeLocks[i] = new ReentrantLock();

        StringBuilder out = new StringBuilder();

        for (int qi = 0; qi < Q; qi++) {
            int op = Integer.parseInt(in.next());
            String nodeName = in.next();
            int uid = Integer.parseInt(in.next());
            int x = id.get(nodeName);

            boolean res;
            switch (op) {
                case 1:
                    res = lock(x, uid, parent, locked, lockedBy, subLockedCnt);
                    break;
                case 2:
                    res = unlock(x, uid, parent, locked, lockedBy, subLockedCnt);
                    break;
                case 3:
                    res = upgrade(x, uid, m, N, parent, locked, lockedBy, subLockedCnt);
                    break;
                default:
                    res = false;
            }
            out.append(res ? "true" : "false").append('\n');
        }

        System.out.print(out.toString());
    }

    // ---- Core operations ----

    static boolean lock(int x, int uid, int[] parent,
            boolean[] locked, int[] lockedBy, int[] subLockedCnt) {
        List<Integer> path = getPathToRoot(x, parent);
        for (int node : path)
            nodeLocks[node].lock();
        try {
            if (locked[x])
                return false;
            if (subLockedCnt[x] > 0)
                return false;
            if (hasLockedAncestor(x, parent, locked))
                return false;

            // lock x
            locked[x] = true;
            lockedBy[x] = uid;

            // increment subLockedCnt on ancestors
            for (int i = 0; i < path.size() - 1; i++) {
                subLockedCnt[path.get(i)]++;
            }
            return true;
        } finally {
            for (int i = path.size() - 1; i >= 0; i--)
                nodeLocks[path.get(i)].unlock();
        }
    }

    static boolean unlock(int x, int uid, int[] parent,
            boolean[] locked, int[] lockedBy, int[] subLockedCnt) {
        List<Integer> path = getPathToRoot(x, parent);
        for (int node : path)
            nodeLocks[node].lock();
        try {
            if (!locked[x] || lockedBy[x] != uid)
                return false;
            internalUnlock(x, parent, locked, lockedBy, subLockedCnt);
            return true;
        } finally {
            for (int i = path.size() - 1; i >= 0; i--)
                nodeLocks[path.get(i)].unlock();
        }
    }

    static boolean upgrade(int x, int uid, int m, int N, int[] parent,
            boolean[] locked, int[] lockedBy, int[] subLockedCnt) {
        // Lock entire subtree rooted at x + path to root
        List<Integer> subtree = collectSubtree(x, m, N);
        List<Integer> path = getPathToRoot(x, parent);
        Set<Integer> toLock = new HashSet<>(subtree);
        toLock.addAll(path);

        List<Integer> ordered = new ArrayList<>(toLock);
        Collections.sort(ordered); // consistent order prevents deadlocks
        for (int node : ordered)
            nodeLocks[node].lock();

        try {
            // Preconditions
            if (locked[x])
                return false;
            if (subLockedCnt[x] == 0)
                return false;
            if (hasLockedAncestor(x, parent, locked))
                return false;

            // Collect descendants to unlock
            ArrayDeque<Integer> stack = new ArrayDeque<>();
            ArrayList<Integer> toUnlock = new ArrayList<>();
            stack.push(x);
            boolean ok = true;

            while (!stack.isEmpty() && ok) {
                int u = stack.pop();
                if (u != x && locked[u]) {
                    if (lockedBy[u] != uid) {
                        ok = false;
                        break;
                    }
                    toUnlock.add(u);
                }
                long firstChild = (long) m * u + 1;
                int start = (firstChild <= Integer.MAX_VALUE) ? (int) firstChild : N;
                for (int j = 0; j < m; j++) {
                    int v = start + j;
                    if (v >= N)
                        break;
                    if (subLockedCnt[v] > 0 || locked[v])
                        stack.push(v);
                }
            }
            if (!ok || toUnlock.isEmpty())
                return false;

            // Unlock descendants
            for (int node : toUnlock)
                internalUnlock(node, parent, locked, lockedBy, subLockedCnt);

            // Lock x
            locked[x] = true;
            lockedBy[x] = uid;
            int p = parent[x];
            while (p != -1) {
                subLockedCnt[p]++;
                p = parent[p];
            }
            return true;
        } finally {
            for (int i = ordered.size() - 1; i >= 0; i--)
                nodeLocks[ordered.get(i)].unlock();
        }
    }

    // ---- Helpers ----

    static boolean hasLockedAncestor(int x, int[] parent, boolean[] locked) {
        int p = parent[x];
        while (p != -1) {
            if (locked[p])
                return true;
            p = parent[p];
        }
        return false;
    }

    static void internalUnlock(int x, int[] parent,
            boolean[] locked, int[] lockedBy, int[] subLockedCnt) {
        if (!locked[x])
            return;
        locked[x] = false;
        lockedBy[x] = -1;
        int p = parent[x];
        while (p != -1) {
            subLockedCnt[p]--;
            p = parent[p];
        }
    }

    static List<Integer> getPathToRoot(int x, int[] parent) {
        List<Integer> path = new ArrayList<>();
        int p = x;
        while (p != -1) {
            path.add(p);
            p = parent[p];
        }
        Collections.reverse(path);
        return path;
    }

    static List<Integer> collectSubtree(int root, int m, int N) {
        List<Integer> result = new ArrayList<>();
        ArrayDeque<Integer> q = new ArrayDeque<>();
        q.add(root);
        while (!q.isEmpty()) {
            int u = q.poll();
            result.add(u);
            long firstChild = (long) m * u + 1;
            int start = (firstChild <= Integer.MAX_VALUE) ? (int) firstChild : N;
            for (int j = 0; j < m; j++) {
                int v = start + j;
                if (v >= N)
                    break;
                q.add(v);
            }
        }
        return result;
    }
}
