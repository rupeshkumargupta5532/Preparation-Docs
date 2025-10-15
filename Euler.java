import java.io.*;
import java.util.*;

/**
 * Optimized version of the array-based locking system:
 * - No parent[] array (parent = (i-1)/m computed on the fly)
 * - locked[] replaced with BitSet
 * - Euler tour (tin/tout) + Fenwick (BIT) for subtree locked counts (O(log N))
 *
 * Operations:
 * 1 name uid -> lock
 * 2 name uid -> unlock
 * 3 name uid -> upgrade
 *
 * Note: upgrade enumerates locked descendants only (k locked nodes) using BIT
 * find-by-order:
 * complexity O(k log N) for enumerating, O(log N) per BIT op.
 */

public class Euler {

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

    // --- global state ---
    static int N, m, Q;
    static String[] names;
    static HashMap<String, Integer> idMap;

    // Euler tour mapping: node -> [tin, tout] (0-based tin)
    static int[] tin, tout;
    // inverse mapping: order -> node (not strictly needed here)
    static int[] euler;
    static int timer = 0;

    // locked status and owner
    static BitSet locked; // locked.get(i) == true => node i locked
    static int[] lockedBy; // lockedBy[i] == uid, or -1 if unlocked

    // Fenwick tree (1-indexed) over Euler positions: stores 1 for locked node at
    // tin[node]
    static Fenwick bit;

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

        // init Euler arrays
        tin = new int[N];
        tout = new int[N];
        euler = new int[N];
        timer = 0;

        // Build Euler tour (iterative DFS over implicit full m-ary tree)
        buildEulerIterative();

        // state structures
        locked = new BitSet(N);
        lockedBy = new int[N];
        Arrays.fill(lockedBy, -1);

        bit = new Fenwick(N); // indexes: 1..N (we'll store node at index = tin[node]+1)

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

    // ---------- Euler (iterative) ----------
    // We perform a pre-order DFS and assign tin when a node is first seen.
    // tout is set after all children processed.
    static void buildEulerIterative() {
        // Use stack of pairs: (node, nextChildToVisit)
        // nextChild in [1..m] representing child index m*u + nextChild
        int[] nextChild = new int[N]; // default 0, 0 means not yet processed (we will set nextChild to 1 on first
        // visit)
        int[] stack = new int[N];
        int sp = 0;
        stack[sp++] = 0;
        nextChild[0] = 0; // marker: not visited yet

        while (sp > 0) {
            int u = stack[sp - 1];
            if (nextChild[u] == 0) {
                // first time visiting u
                tin[u] = timer;
                euler[timer++] = u;
                nextChild[u] = 1;
            }
            // find next child to explore
            boolean pushedChild = false;
            while (nextChild[u] <= m) {
                long firstChildLong = (long) m * u + nextChild[u];
                int v = (firstChildLong <= Integer.MAX_VALUE) ? (int) firstChildLong : N;
                nextChild[u]++; // increment for next time
                if (v >= N)
                    continue; // no such child
                // push child
                stack[sp++] = v;
                // ensure child's nextChild default is 0 (unvisited)
                // if (nextChild[v] == 0) nextChild[v] = 0;
                pushedChild = true;
                break;
            }
            if (!pushedChild) {
                // all children processed -> set tout and pop
                tout[u] = timer - 1;
                sp--;
            }
        }
    }

    // ---------- helper: compute parent on-the-fly ----------
    static int parentOf(int x) {
        return (x == 0) ? -1 : (x - 1) / m;
    }

    // ---------- Fenwick (BIT) ----------
    static class Fenwick {
        int n;
        int[] bit;

        Fenwick(int n) {
            this.n = n;
            this.bit = new int[n + 1];
        }

        void add(int idx, int delta) { // idx: 1..n 
            for (; idx <= n; idx += idx & -idx) // get next idx
                bit[idx] += delta; 
        }

        int sumPrefix(int idx) {
            int s = 0;
            for (; idx > 0; idx -= idx & -idx) // get parent idx
                s += bit[idx];
            return s;
        }

        int rangeSum(int l, int r) { // l,r are 1-based indexes
            if (r < l)
                return 0;
            return sumPrefix(r) - sumPrefix(l - 1);
        }
 
        // Find smallest idx (1..n) such that prefix sum >= target.
        // If target <= 0 returns 1. If target > total sum returns n+1.
        int findByPrefix(int target) {
            if (target <= 0)
                return 1;
            int idx = 0;
            int bitMask = highestPowerOfTwoLE(n);
            for (int step = bitMask; step != 0; step >>= 1) {
                int next = idx + step;
                if (next <= n && bit[next] < target) {
                    idx = next;
                    target -= bit[next];
                }
            }
            return idx + 1; // 1-based index
        }

        // compute highest power of two <= x
        static int highestPowerOfTwoLE(int x) {
            int p = 1;
            while (p << 1 <= x)
                p <<= 1;
            return p;
        }
    }

    // ---------- Operations ----------
    // Positions:
    // tin[x] in [0..N-1]. BIT index for node x is pos = tin[x] + 1 (1-based).
    static boolean lock(int x, int uid) {
        if (locked.get(x))
            return false;

        // check descendants: subtree sum
        int L = tin[x] + 1;
        int R = tout[x] + 1;
        int subtreeSum = bit.rangeSum(L, R); // includes x (but x is currently unlocked)
        if (subtreeSum > 0)
            return false; // some descendant locked

        // check ancestors
        int p = parentOf(x);
        while (p != -1) {
            if (locked.get(p))
                return false;
            p = parentOf(p);
        }

        // lock node
        locked.set(x);
        lockedBy[x] = uid;
        bit.add(tin[x] + 1, 1);
        return true;
    }

    static boolean unlock(int x, int uid) {
        if (!locked.get(x) || lockedBy[x] != uid)
            return false;
        locked.clear(x);
        lockedBy[x] = -1;
        bit.add(tin[x] + 1, -1);
        return true;
    }

    static boolean upgrade(int x, int uid) {
        // preconditions
        if (locked.get(x))
            return false;
        int L = tin[x] + 1;
        int R = tout[x] + 1;
        int subtreeSum = bit.rangeSum(L, R); // total locked nodes in subtree (including x but x is unlocked now)
        if (subtreeSum == 0)
            return false;

        // check ancestors
        int p = parentOf(x);
        while (p != -1) {
            if (locked.get(p))
                return false;
            p = parentOf(p);
        }

        // enumerate locked descendant nodes efficiently using BIT findByPrefix
        // We'll find the first locked index >= L, by using prefix sum before L-1.
        int pre = bit.sumPrefix(L - 1); // number of locked nodes before L
        int total = subtreeSum; // number of locked nodes in [L,R]
        List<Integer> toUnlockPositions = new ArrayList<>(total);

        // For j from 1..total: find index of (pre + j)-th locked node
        int targetBase = pre + 1;
        for (int j = 0; j < total; j++) {
            int idx = bit.findByPrefix(targetBase + j); // 1-based BIT index
            if (idx > R) { // found locked outside subtree -> shouldn't happen if totals aligned, but guard
                           // anyway
                return false;
            }
            int node = euler[idx - 1]; // map back to node
            // ownership check
            if (lockedBy[node] != uid)
                return false;
            toUnlockPositions.add(node);
        }

        if (toUnlockPositions.isEmpty())
            return false;

        // unlock all collected nodes
        for (int node : toUnlockPositions) {
            // internal unlock steps
            locked.clear(node);
            lockedBy[node] = -1;
            bit.add(tin[node] + 1, -1);
        }

        // finally lock x
        locked.set(x);
        lockedBy[x] = uid;
        bit.add(tin[x] + 1, 1);

        return true;
    }
}

/*
 * Example 1 — full binary tree: m=2, N=7 (nodes 0..6)
 * Tree (level-order indices):
 * 
 * 0
 * children: 1,2
 * 1
 * children: 3,4
 * 2
 * children: 5,6
 * 3,4,5,6 are leaves
 * Expected preorder (root, left-subtree, right-subtree): 0,1,3,4,2,5,6
 * 
 * Let's trace the key steps (showing stack top and timer changes):
 * 
 * Initial:
 * 
 * stack = [0], sp=1, timer=0, nextChild all 0.
 * Step A: visit 0 (nextChild[0] == 0)
 * 
 * tin[0]=0; euler[0]=0; timer->1; nextChild[0]=1
 * Try child nextChild[0]=1 -> v = 2*0 + 1 = 1 (v < N)
 * push 1 -> stack = [0,1]; sp=2
 * Step B: visit 1 (nextChild[1]==0)
 * 
 * tin[1]=1; euler[1]=1; timer->2; nextChild[1]=1
 * Try child nextChild[1]=1 -> v = 2*1 + 1 = 3 -> push 3 -> stack=[0,1,3]
 * Step C: visit 3 (leaf)
 * 
 * tin[3]=2; euler[2]=3; timer->3; nextChild[3]=1
 * Try child nextChild[3]=1 -> v = 2*3+1=7 >= N -> skip; nextChild[3] increments
 * to 2
 * Try child nextChild[3]=2 -> v=8 >=N -> skip; nextChild[3] increments to 3
 * (>m)
 * no pushedChild -> tout[3] = timer-1 = 2; pop 3 -> stack=[0,1]
 * Back at node 1:
 * 
 * Now nextChild[1] was increased once earlier, it's now 2 -> try child 2 -> v =
 * 2*1 + 2 = 4 -> push 4
 * Visit 4: tin[4]=3; euler[3]=4; timer->4. 4 has no children in range ->
 * tout[4]=3; pop 4
 * Back at node 1:
 * 
 * nextChild[1] > m now (tried both children), so tout[1]=timer-1=3; pop 1 ->
 * stack=[0]
 * Back at node 0:
 * 
 * nextChild[0] was 1 earlier, now increased when child 1 pushed so nextChild[0]
 * is 2 -> try child 2 -> v=2*0+2=2 -> push 2
 * Visit 2: tin[2]=4; euler[4]=2; timer->5
 * Node 2 -> push child 5 -> tin[5]=5; timer->6 -> tout[5]=5 -> pop
 * Node 2 -> next child 6 -> tin[6]=6; timer->7 -> tout[6]=6 -> pop
 * Node 2 -> children exhausted -> tout[2]=6 -> pop
 * Finally node 0 -> children done -> tout[0]=6 -> pop -> stack empty -> finish.
 * 
 * Final arrays:
 * 
 * euler (by index 0..6): [0,1,3,4,2,5,6]
 * tin: [0,1,4,2,3,5,6] (tin[2]=4, tin[3]=2, tin[4]=3, etc.)
 * tout: [6,3,6,2,3,5,6] Interpretation:
 * Subtree of node 1 is [tin[1], tout[1]] = [1,3] → euler indices [1..3] =
 * [1,3,4] (nodes 1,3,4).
 * Example 2 — ternary tree with non-full last level: m=3, N=5 (nodes 0..4)
 * Children formula: for u, children are 3u+1, 3u+2, 3*u+3.
 * 
 * Nodes:
 * 
 * 0: children 1,2,3
 * 1: children 4,5,6 (only 4 exists)
 * 2: children 7,8,9 (none exist)
 * 3: children 10..12 (none)
 * 4: leaf
 * Preorder expected: 0,1,4,2,3 (visit 0, then subtree 1->4, then 2 then 3)
 * 
 * Trace:
 * 
 * start stack=[0], timer=0
 * visit 0 -> tin[0]=0, euler[0]=0, timer->1, push child 1 -> stack=[0,1]
 * visit 1 -> tin[1]=1, euler[1]=1, timer->2, push child 4 -> stack=[0,1,4]
 * visit 4 -> tin[4]=2, euler[2]=4, timer->3; child candidates 3*4+1=13 >=N skip
 * -> tout[4]=2 -> pop 4
 * back at 1 -> next children 5,6 are >=N -> tout[1]=2 -> pop 1
 * back at 0 -> next child 2 -> push 2 -> tin[2]=3, timer->4 -> tout[2]=3 -> pop
 * back at 0 -> next child 3 -> push 3 -> tin[3]=4, timer->5 -> tout[3]=4 -> pop
 * back at 0 -> children exhausted -> tout[0]=4 -> done
 * Final arrays:
 * 
 * euler = [0,1,4,2,3]
 * tin = [0,1,3,4,2]
 * tout = [4,2,3,4,2]
 * Subtree intervals:
 * 
 * Node 1 subtree = [1,2] → nodes {1,4}
 * Node 0 subtree = [0,4] → nodes {0,1,4,2,3}
 * 
 * 
 * 
 * 
 * Measurement summary (stderr):
 * Total wall-time: 0.164 ms, Total CPU-time: 0.104 ms
 * Memory before/after: no measurable change in this tiny run
 * Per-op counts and times:
 * Op 1 (lock): count=2, total wall ≈ 0.012 ms (avg ≈ 0.006 ms), total CPU ≈
 * 0.011 ms
 * Op 2 (unlock): count=2, total wall ≈ 0.004 ms
 * Op 3 (upgrade): count=1, total wall ≈ 0.022 ms
 * 
 */