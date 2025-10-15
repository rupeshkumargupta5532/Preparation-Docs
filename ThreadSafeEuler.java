import java.io.*;
import java.util.*;
import java.util.concurrent.locks.*;

/**
 * Thread-safe version of the optimized Euler + BIT locking system.
 * 
 * Features:
 * - Fine-grained per-node ReentrantLocks
 * - Consistent lock ordering (no deadlocks)
 * - Shared global lock for Fenwick updates
 * - Safe parallel subtree operations
 * 
 * Complexity: O(log N) per operation, same as single-threaded version.
 */
public class ThreadSafeEuler {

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

        int nextInt() throws IOException {
            return Integer.parseInt(next());
        }
    }

    static int N, m, Q;
    static String[] names;
    static HashMap<String, Integer> idMap;
    static int[] tin, tout, euler;
    static int timer = 0;

    static BitSet locked;
    static int[] lockedBy;
    static Fenwick bit;

    // Per-node fine-grained lock
    static ReentrantLock[] nodeLocks;
    // One lock for Fenwick (shared state)
    static final ReentrantLock bitLock = new ReentrantLock();

    public static void main(String[] args) throws Exception {
        FastReader in = new FastReader();
        Integer t = null;
        try {
            t = in.nextInt();
        } catch (Exception e) {
            return;
        }
        N = t;
        m = in.nextInt();
        Q = in.nextInt();

        names = new String[N];
        idMap = new HashMap<>(N * 2);
        for (int i = 0; i < N; i++) {
            String nm = in.next();
            names[i] = nm;
            idMap.put(nm, i);
        }

        tin = new int[N];
        tout = new int[N];
        euler = new int[N];
        buildEulerIterative();

        locked = new BitSet(N);
        lockedBy = new int[N];
        Arrays.fill(lockedBy, -1);
        bit = new Fenwick(N);

        nodeLocks = new ReentrantLock[N];
        for (int i = 0; i < N; i++)
            nodeLocks[i] = new ReentrantLock();

        StringBuilder out = new StringBuilder();
        for (int qi = 0; qi < Q; qi++) {
            int op = in.nextInt();
            String nodeName = in.next();
            int uid = in.nextInt();
            int x = idMap.get(nodeName);

            boolean res;
            switch (op) {
                case 1:
                    res = lock(x, uid);
                    break;
                case 2:
                    res = unlock(x, uid);
                    break;
                case 3:
                    res = upgrade(x, uid);
                    break;
                default:
                    res = false;
            }
            out.append(res ? "true" : "false").append('\n');
        }
        System.out.print(out.toString());
    }

    // ------------------- Core Methods -------------------

    static boolean lock(int x, int uid) {
        List<Integer> path = getPathToRoot(x);
        path.sort(Comparator.naturalOrder());
        for (int p : path)
            nodeLocks[p].lock();
        try {
            if (locked.get(x))
                return false;

            int L = tin[x] + 1, R = tout[x] + 1;
            bitLock.lock();
            int subtreeSum;
            try {
                subtreeSum = bit.rangeSum(L, R);
            } finally {
                bitLock.unlock();
            }
            if (subtreeSum > 0)
                return false;

            for (int p : getAncestors(x))
                if (locked.get(p))
                    return false;

            locked.set(x);
            lockedBy[x] = uid;
            bitLock.lock();
            try {
                bit.add(L, 1);
            } finally {
                bitLock.unlock();
            }
            return true;
        } finally {
            for (int i = path.size() - 1; i >= 0; i--)
                nodeLocks[path.get(i)].unlock();
        }
    }

    static boolean unlock(int x, int uid) {
        nodeLocks[x].lock();
        try {
            if (!locked.get(x) || lockedBy[x] != uid)
                return false;
            locked.clear(x);
            lockedBy[x] = -1;
            bitLock.lock();
            try {
                bit.add(tin[x] + 1, -1);
            } finally {
                bitLock.unlock();
            }
            return true;
        } finally {
            nodeLocks[x].unlock();
        }
    }

    static boolean upgrade(int x, int uid) {
        List<Integer> toLock = new ArrayList<>(getPathToRoot(x));
        toLock.sort(Comparator.naturalOrder());
        for (int n : toLock)
            nodeLocks[n].lock();
        try {
            if (locked.get(x))
                return false;
            int L = tin[x] + 1, R = tout[x] + 1;
            int subtreeSum;
            bitLock.lock();
            try {
                subtreeSum = bit.rangeSum(L, R);
            } finally {
                bitLock.unlock();
            }

            if (subtreeSum == 0)
                return false;
            for (int p : getAncestors(x))
                if (locked.get(p))
                    return false;

            // Enumerate locked nodes in subtree
            bitLock.lock();
            int pre = bit.sumPrefix(L - 1);
            List<Integer> toUnlock = new ArrayList<>();
            for (int j = 0; j < subtreeSum; j++) {
                int idx = bit.findByPrefix(pre + j + 1);
                if (idx > R)
                    break;
                int node = euler[idx - 1];
                if (lockedBy[node] != uid) {
                    // bitLock.unlock();
                    return false;
                }
                toUnlock.add(node);
            }
            bitLock.unlock();

            if (toUnlock.isEmpty())
                return false;

            // unlock all
            for (int node : toUnlock) {
                nodeLocks[node].lock();
                try {
                    locked.clear(node);
                    lockedBy[node] = -1;
                    bitLock.lock();
                    try {
                        bit.add(tin[node] + 1, -1);
                    } finally {
                        bitLock.unlock();
                    }
                } finally {
                    nodeLocks[node].unlock();
                }
            }

            // lock x
            locked.set(x);
            lockedBy[x] = uid;
            bitLock.lock();
            try {
                bit.add(L, 1);
            } finally {
                bitLock.unlock();
            }

            return true;
        } finally {
            for (int i = toLock.size() - 1; i >= 0; i--)
                nodeLocks[toLock.get(i)].unlock();
        }
    }

    // ------------------- Utilities -------------------

    static List<Integer> getPathToRoot(int x) {
        List<Integer> list = new ArrayList<>();
        while (x != -1) {
            list.add(x);
            x = parentOf(x);
        }
        return list;
    }

    static List<Integer> getAncestors(int x) {
        List<Integer> list = new ArrayList<>();
        int p = parentOf(x);
        while (p != -1) {
            list.add(p);
            p = parentOf(p);
        }
        return list;
    }

    static int parentOf(int x) {
        return (x == 0) ? -1 : (x - 1) / m;
    }

    static void buildEulerIterative() {
        int[] nextChild = new int[N];
        int[] stack = new int[N];
        int sp = 0;
        stack[sp++] = 0;

        while (sp > 0) {
            int u = stack[sp - 1];
            if (nextChild[u] == 0) {
                tin[u] = timer;
                euler[timer++] = u;
                nextChild[u] = 1;
            }
            boolean pushed = false;
            while (nextChild[u] <= m) {
                long firstChild = (long) m * u + nextChild[u];
                nextChild[u]++;
                if (firstChild >= N)
                    continue;
                stack[sp++] = (int) firstChild;
                pushed = true;
                break;
            }
            if (!pushed) {
                tout[u] = timer - 1;
                sp--;
            }
        }
    }

    // ------------------- Fenwick -------------------
    static class Fenwick {
        int n;
        int[] bit;

        Fenwick(int n) {
            this.n = n;
            this.bit = new int[n + 1];
        }

        void add(int idx, int delta) {
            for (; idx <= n; idx += idx & -idx)
                bit[idx] += delta;
        }

        int sumPrefix(int idx) {
            int s = 0;
            for (; idx > 0; idx -= idx & -idx)
                s += bit[idx];
            return s;
        }

        int rangeSum(int l, int r) {
            return sumPrefix(r) - sumPrefix(l - 1);
        }

        int findByPrefix(int target) {
            int idx = 0, bitMask = 1 << (31 - Integer.numberOfLeadingZeros(n));
            for (; bitMask != 0; bitMask >>= 1) {
                int next = idx + bitMask;
                if (next <= n && bit[next] < target) {
                    idx = next;
                    target -= bit[next];
                }
            }
            return idx + 1;
        }
    }
}
