// Brute-force check of the atom theorem for regular 1-tough graphs.
//
// Input: graphs in graph6 format on stdin, one per line, at most 30 vertices.
// Usage: check_atom_theorem [steps]
//
// For every r-regular graph with r >= 3 that is 1-tough, the program computes
//   * the critical edges (edges e such that G - e is not 1-tough), from all tight vertex sets S
//     (G - S has exactly |S| components) and the bridges of G - S;
//   * the small sets (nonempty proper X with fewer than r boundary edges) and the atoms
//     (inclusion-minimal small sets);
// and checks the statements of README.md:
//   no-small-cut   a graph without small sets has no critical edge;
//   atom-edge      an edge xy inside an atom A, such that at most one vertex of A other than
//                  x, y has a neighbour outside A, is not critical;
//   dichotomy      if an edge inside an atom A is a bridge of G - S for a tight S, then S holds
//                  two attachment vertices of A, or S lies inside A, avoids its attachment
//                  vertices, G - A is disconnected, A has at least four attachment vertices and
//                  at least r - 2 boundary edges;
//   deficiency     in the first case the components C of (G - e) - S outside A have
//                  sum of (r - d(C)) >= r - d(A) + t - 2, where t counts the boundary edges of A
//                  that start in S;
//   local          if G - A is connected or A has at most three attachment vertices, then
//                  (G[A] - e) - (S ∩ A) has at least |S ∩ A| + 2 - j components, where j is the
//                  number of attachment vertices in S;
//   two-atoms      if A and its complement are atoms and A has at least three boundary edges,
//                  no edge inside A is critical;
//   connected-atom a graph with an atom has an atom with connected complement;
//   disjoint, load atoms are pairwise disjoint; no vertex carries more than half of the boundary
//                  edges of its atom.
// With the argument "steps" it also checks, for every atom A, every edge xy inside A and every
// vertex set S avoiding x and y, the statements used in the proof (steps 0 to 4 and the final
// count).
//
// Output: one line per failure, starting with "BAD", then summary lines. Exit status 1 if any
// check failed, 0 otherwise.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

typedef uint32_t u32;

static int n, m, r;
static u32 adj[32], full;
static int eu[512], ev[512], eid[32][32];

static inline int pc(u32 x) { return __builtin_popcount(x); }
static inline int lo(u32 x) { return __builtin_ctz(x); }

// Returns false for lines that are not a graph on 1..30 vertices.
static bool readGraph6(const std::string &s) {
    if (s.empty() || s[0] < 63 || s[0] > 63 + 30) return false;
    n = s[0] - 63;
    if (n < 1) return false;
    size_t need = 1 + (static_cast<size_t>(n) * (n - 1) / 2 + 5) / 6;
    if (s.size() < need) return false;
    for (int i = 0; i < n; i++) adj[i] = 0;
    size_t p = 1;
    int bit = 0, val = 0;
    m = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            if (bit == 0) { val = s[p++] - 63; bit = 6; }
            bit--;
            if ((val >> bit) & 1) {
                adj[i] |= 1u << j; adj[j] |= 1u << i;
                eu[m] = i; ev[m] = j; eid[i][j] = eid[j][i] = m; m++;
            }
        }
    full = (n == 32) ? ~0u : ((1u << n) - 1);
    return true;
}

// Number of edges with exactly one end in X.
static int boundary(u32 X) {
    int b = 0;
    for (u32 t = X; t; t &= t - 1) b += pc(adj[lo(t)] & ~X);
    return b;
}

// Components of the graph with adjacency a[] induced on R. Stores their vertex sets in out.
static int components(const u32 *a, u32 R, u32 *out) {
    int c = 0;
    while (R) {
        u32 front = R & -R, seen = front;
        while (front) {
            int v = lo(front); front &= front - 1;
            u32 nw = a[v] & R & ~seen; seen |= nw; front |= nw;
        }
        R &= ~seen;
        if (out) out[c] = seen;
        c++;
    }
    return c;
}

static std::vector<int> bridges;      // edge ids found by the last call of findBridges
static int tin[32], low[32], timer_;
static u32 Rcur;
static void dfsBridge(int v, int parent) {
    tin[v] = low[v] = ++timer_;
    for (u32 t = adj[v] & Rcur; t; t &= t - 1) {
        int w = lo(t);
        if (w == parent) continue;
        if (tin[w]) low[v] = std::min(low[v], tin[w]);
        else {
            dfsBridge(w, v);
            low[v] = std::min(low[v], low[w]);
            if (low[w] > tin[v]) bridges.push_back(eid[v][w]);
        }
    }
}
static void findBridges(u32 R) {
    bridges.clear(); Rcur = R; timer_ = 0;
    for (int v = 0; v < n; v++) tin[v] = 0;
    for (u32 t = R; t; t &= t - 1) { int v = lo(t); if (!tin[v]) dfsBridge(v, -1); }
}

struct Atom {
    u32 set, terminals;
    int k;                 // number of boundary edges
    bool complConnected;
    bool complIsAtom;
};

int main(int argc, char **argv) {
    bool steps = argc > 1 && !strcmp(argv[1], "steps");
    long long graphs = 0, skipped = 0, notTough = 0, checked = 0, withoutSmall = 0, withAtoms = 0;
    long long atomsTotal = 0, atomsConn = 0, admissible = 0, critInsideAtoms = 0, caseTwoTerminals = 0;
    long long caseInside = 0, allCritical = 0, failures = 0, stepTriples = 0, criticalTotal = 0;
    long long minNonCritical = -1, maxCritical = -1, localTests = 0, atomsComplAtom = 0, admissibleDisc = 0;
    long long atomsByK[32] = {0}, atomsAllInternalCritical[32] = {0};
    std::string line;
    while (std::getline(std::cin, line)) {
        if (!readGraph6(line)) continue;
        graphs++;
        r = pc(adj[0]);
        bool regular = true;
        for (int v = 0; v < n; v++) if (pc(adj[v]) != r) regular = false;
        if (!regular || r < 3) { skipped++; continue; }

        // 1-toughness: a violating or tight set has at most n/2 vertices.
        bool tough = components(adj, full, nullptr) == 1;
        std::vector<u32> tight;
        for (u32 S = 1; S < full && tough; S++) {
            int s = pc(S);
            if (2 * s > n) continue;
            int c = components(adj, full & ~S, nullptr);
            if (c > s) tough = false;
            else if (c == s) tight.push_back(S);
        }
        if (!tough) { notTough++; continue; }
        checked++;

        // Small sets and atoms.
        std::vector<u32> small;
        for (u32 X = 1; X < full; X++) if (boundary(X) < r) small.push_back(X);
        std::sort(small.begin(), small.end(), [](u32 a, u32 b) { return pc(a) < pc(b) || (pc(a) == pc(b) && a < b); });
        std::vector<Atom> atoms;
        for (u32 X : small) {
            bool minimal = true;
            for (const Atom &A : atoms) if ((A.set & X) == A.set) { minimal = false; break; }
            if (!minimal) continue;
            Atom A; A.set = X; A.k = boundary(X); A.terminals = 0;
            for (u32 t = X; t; t &= t - 1) if (adj[lo(t)] & ~X) A.terminals |= 1u << lo(t);
            A.complConnected = components(adj, full & ~X, nullptr) == 1;
            atoms.push_back(A);
        }
        for (Atom &A : atoms) {
            A.complIsAtom = false;
            for (const Atom &other : atoms) if (other.set == (full & ~A.set)) A.complIsAtom = true;
        }
        int atomOf[32];
        for (int v = 0; v < n; v++) atomOf[v] = -1;
        for (size_t i = 0; i < atoms.size(); i++) {
            for (u32 t = atoms[i].set; t; t &= t - 1) {
                int v = lo(t);
                if (atomOf[v] >= 0) { failures++; printf("BAD-disjoint %s\n", line.c_str()); }
                atomOf[v] = static_cast<int>(i);
                if (2 * pc(adj[v] & ~atoms[i].set) > atoms[i].k) { failures++; printf("BAD-load vertex=%d %s\n", v, line.c_str()); }
            }
        }

        // Critical edges from tight sets, with the dichotomy for edges inside atoms.
        std::vector<char> critical(m, 0);
        findBridges(full);
        for (int e : bridges) critical[e] = 1;
        for (u32 S : tight) {
            findBridges(full & ~S);
            for (int e : bridges) {
                critical[e] = 1;
                int a = atomOf[eu[e]];
                if (a < 0 || a != atomOf[ev[e]]) continue;
                const Atom &A = atoms[a];
                u32 h[32], comp[32];
                for (int v = 0; v < n; v++) h[v] = adj[v];
                h[eu[e]] &= ~(1u << ev[e]); h[ev[e]] &= ~(1u << eu[e]);
                if (A.complConnected || pc(A.terminals) <= 3) {
                    localTests++;
                    if (components(h, A.set & ~S, nullptr) < pc(S & A.set) + 2 - pc(A.terminals & S)) {
                        failures++;
                        printf("BAD-local edge=%d-%d S=%x atom=%x %s\n", eu[e], ev[e], S, A.set, line.c_str());
                    }
                }
                if (pc(A.terminals & S) >= 2) {
                    caseTwoTerminals++;
                    int w = components(h, full & ~S, comp), deficiency = 0, t = 0;
                    for (int i = 0; i < w; i++) if (!(comp[i] & A.set)) deficiency += r - boundary(comp[i]);
                    for (u32 q = S & A.set; q; q &= q - 1) t += pc(adj[lo(q)] & ~A.set);
                    if (deficiency < r - A.k + t - 2) {
                        failures++;
                        printf("BAD-deficiency edge=%d-%d S=%x atom=%x %s\n", eu[e], ev[e], S, A.set, line.c_str());
                    }
                    continue;
                }
                bool inside = (S & ~A.set) == 0 && (S & A.terminals) == 0;
                if (inside && A.k >= r - 2 && !A.complConnected && pc(A.terminals) >= 4) { caseInside++; continue; }
                failures++;
                printf("BAD-dichotomy edge=%d-%d S=%x atom=%x %s\n", eu[e], ev[e], S, A.set, line.c_str());
            }
        }
        int ncrit = 0;
        for (int e = 0; e < m; e++) ncrit += critical[e];
        criticalTotal += ncrit;
        if (minNonCritical < 0 || m - ncrit < minNonCritical) minNonCritical = m - ncrit;
        if (ncrit > maxCritical) maxCritical = ncrit;
        if (ncrit == m) { allCritical++; printf("ALL-EDGES-CRITICAL r=%d n=%d %s\n", r, n, line.c_str()); }

        if (small.empty()) {
            withoutSmall++;
            if (ncrit > 0) { failures++; printf("BAD-no-small-cut critical=%d %s\n", ncrit, line.c_str()); }
        } else {
            withAtoms++;
            bool anyConn = false;
            for (const Atom &A : atoms) {
                atomsTotal++; atomsByK[A.k]++;
                if (A.complConnected) { atomsConn++; anyConn = true; }
                int internal = 0, internalCritical = 0;
                for (int e = 0; e < m; e++) {
                    if (!((A.set >> eu[e]) & 1) || !((A.set >> ev[e]) & 1)) continue;
                    internal++; internalCritical += critical[e];
                    if (pc(A.terminals & ~(1u << eu[e]) & ~(1u << ev[e])) > 1) continue;
                    admissible++;
                    if (!A.complConnected) admissibleDisc++;
                    if (critical[e]) { failures++; printf("BAD-atom-edge edge=%d-%d atom=%x %s\n", eu[e], ev[e], A.set, line.c_str()); }
                }
                critInsideAtoms += internalCritical;
                if (internal == internalCritical) atomsAllInternalCritical[A.k]++;
                if (A.complIsAtom) {
                    atomsComplAtom++;
                    if (A.k >= 3 && internalCritical > 0) {
                        failures++;
                        printf("BAD-two-atoms atom=%x %s\n", A.set, line.c_str());
                    }
                }
            }
            if (!anyConn) { failures++; printf("BAD-connected-atom %s\n", line.c_str()); }
        }

        if (!steps) continue;
        // Proof steps for every atom, every edge xy inside it and every S avoiding x and y.
        u32 h[32], comp[32];
        for (const Atom &A : atoms) {
            for (int e = 0; e < m; e++) {
                int x = eu[e], y = ev[e];
                if (!((A.set >> x) & 1) || !((A.set >> y) & 1)) continue;
                for (int v = 0; v < n; v++) h[v] = adj[v];
                h[x] &= ~(1u << y); h[y] &= ~(1u << x);
                bool applies = pc(A.terminals & ~(1u << x) & ~(1u << y)) <= 1;
                u32 outsideAndTerminals = (full & ~A.set) | A.terminals;
                u32 avoid = (1u << x) | (1u << y);
                for (u32 S = 0; S <= full; S++) {
                    if (S & avoid) continue;
                    stepTriples++;
                    int w = components(h, full & ~S, comp);
                    int pieces = 0, typeB = 0;
                    u32 compOfX = 0;
                    bool together = false;   // B and all attachment vertices in one component
                    for (int i = 0; i < w; i++) {
                        if (comp[i] & A.set) pieces++; else typeB++;
                        if ((comp[i] >> x) & 1) compOfX = comp[i];
                        if ((comp[i] & outsideAndTerminals) == outsideAndTerminals) together = true;
                    }
                    u32 SA = S & A.set, SB = S & ~A.set, TS = S & A.terminals;
                    int t = 0;
                    for (u32 q = SA; q; q &= q - 1) t += pc(adj[lo(q)] & ~A.set);
                    const char *bad = nullptr;
                    if (!SA && !((compOfX >> y) & 1)) bad = "step0";
                    if (SA && r * pieces > r * pc(SA) + A.k + 2 - 2 * t) bad = "step1";
                    if (typeB >= 1 && typeB + 1 > pc(SB) + pc(TS)) bad = "step2";
                    if (SA && !TS && !SB && together && pieces > pc(SA)) bad = "step3";
                    if (!TS && !SB && (A.complConnected || pc(A.terminals) <= 3) && !together) bad = "step4";
                    if (applies && w >= 2 && w > pc(S)) bad = "final";
                    if (bad) {
                        failures++;
                        printf("BAD-%s edge=%d-%d S=%x atom=%x %s\n", bad, x, y, S, A.set, line.c_str());
                    }
                    if (S == full) break;
                }
            }
        }
    }
    printf("graphs=%lld skipped_not_regular_or_degree_below_3=%lld not_one_tough=%lld checked=%lld "
           "without_small_set=%lld with_atoms=%lld atoms=%lld atoms_connected_complement=%lld "
           "atom_edges_covered=%lld atom_edges_covered_disconnected_complement=%lld "
           "critical_edges=%lld critical_edges_inside_atoms=%lld "
           "bridges_with_two_attachment_vertices_in_S=%lld bridges_with_S_inside_atom=%lld "
           "local_tests=%lld atoms_with_atom_complement=%lld "
           "graphs_with_all_edges_critical=%lld min_noncritical_edges=%lld max_critical_edges=%lld "
           "step_triples=%lld failures=%lld\n",
           graphs, skipped, notTough, checked, withoutSmall, withAtoms, atomsTotal, atomsConn, admissible,
           admissibleDisc,
           criticalTotal, critInsideAtoms, caseTwoTerminals, caseInside, localTests, atomsComplAtom, allCritical,
           minNonCritical,
           maxCritical, stepTriples, failures);
    for (int k = 0; k < 32; k++)
        if (atomsByK[k])
            printf("atoms boundary_edges=%d count=%lld all_internal_edges_critical=%lld\n", k, atomsByK[k],
                   atomsAllInternalCritical[k]);
    return failures ? 1 : 0;
}
