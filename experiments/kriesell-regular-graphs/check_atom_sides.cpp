// Side test for atoms of regular 1-tough graphs (Proposition G of README.md).
//
// Input: graphs in graph6 format on stdin, at most 16 vertices. Each graph is read as a side
// for the degree R: a vertex of degree R - j carries j ports.
// Usage: check_atom_sides R [list|first], with R at most 8. An atom side has fewer than R
// ports, and the tables of this program grow quickly with the number of ports.
//
// For every atom side the program decides for each edge whether it passes the side test.
// Without an option it prints "PASS <graph6>" for every atom side all of whose edges pass.
// With "list" it prints one line for every atom side with its passing edges. With "first" it
// stops at the first edge of a side that does not pass, and the summary has no edge counts.
//
// Last line: sides=... atoms=... all_edges_pass=... [edges=... edges_passing=...]
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

typedef uint32_t u32;
static const int NEG = -1000000;

static int n, m, r;
static u32 adj[32], full;
static int eu[256], ev[256];

static inline int pc(u32 x) { return __builtin_popcount(x); }
static inline int lo(u32 x) { return __builtin_ctz(x); }

static bool readGraph6(const std::string &s) {
    if (s.empty() || s[0] < 63 || s[0] > 63 + 16) return false;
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
                eu[m] = i; ev[m] = j; m++;
            }
        }
    full = (1u << n) - 1;
    return true;
}

static int components(const u32 *a, u32 R, u32 *out) {
    int c = 0;
    while (R) {
        u32 front = R & -R, seen = front;
        while (front) {
            int v = lo(front); front &= front - 1;
            u32 nw = a[v] & R & ~seen; seen |= nw; front |= nw;
        }
        R &= ~seen;
        out[c++] = seen;
    }
    return c;
}

// Patterns on k ports: label 0 = deleted, blocks numbered from 1 in order of first appearance.
static int K = -1, numKeys;
static std::vector<std::vector<int>> keys;
static std::vector<int> codeToIndex, mergedTable;
static int keyAllOne;
static std::vector<int> emptyKeys;   // patterns without a deleted port

static int codeOf(const int *lab) {
    int code = 0;
    for (int i = 0; i < K; i++) code = code * (K + 1) + lab[i];
    return code;
}

static int findRoot(int *parent, int v) {
    while (parent[v] != v) v = parent[v];
    return v;
}

static void buildKeys(int k) {
    K = k;
    keys.clear();
    std::vector<int> cur(k, 0);
    struct Rec {
        static void go(int i, int blocks, std::vector<int> &cur, std::vector<std::vector<int>> &out) {
            int k = static_cast<int>(cur.size());
            if (i == k) { out.push_back(cur); return; }
            for (int label = 0; label <= blocks + 1; label++) {
                cur[i] = label;
                go(i + 1, std::max(blocks, label), cur, out);
            }
        }
    };
    Rec::go(0, 0, cur, keys);
    numKeys = static_cast<int>(keys.size());
    int size = 1;
    for (int i = 0; i < k; i++) size *= (k + 1);
    codeToIndex.assign(size, -1);
    emptyKeys.clear();
    for (int i = 0; i < numKeys; i++) {
        codeToIndex[codeOf(keys[i].data())] = i;
        bool noZero = true, allOne = true;
        for (int x : keys[i]) { if (x == 0) noZero = false; if (x != 1) allOne = false; }
        if (noZero) emptyKeys.push_back(i);
        if (allOne) keyAllOne = i;
    }
    mergedTable.assign(static_cast<size_t>(numKeys) * numKeys, 0);
    for (int a = 0; a < numKeys; a++)
        for (int b = 0; b < numKeys; b++) {
            int parent[40];
            bool used[40] = {false};
            for (int i = 0; i < 2 * (k + 1); i++) parent[i] = i;
            for (int i = 0; i < k; i++) {
                if (keys[a][i]) used[keys[a][i]] = true;
                if (keys[b][i]) used[k + 1 + keys[b][i]] = true;
                if (keys[a][i] && keys[b][i]) {
                    int x = findRoot(parent, keys[a][i]), y = findRoot(parent, k + 1 + keys[b][i]);
                    if (x != y) parent[x] = y;
                }
            }
            int count = 0;
            for (int i = 0; i < 2 * (k + 1); i++) if (used[i] && findRoot(parent, i) == i) count++;
            mergedTable[static_cast<size_t>(a) * numKeys + b] = count;
        }
}

static int ports[16], numPorts;

// Pattern index and value of the vertex set S, given the components of the graph minus S.
static inline void keyValue(const u32 *comp, int c, u32 S, int &key, int &value) {
    int lab[16], blockOf[32], blocks = 0;
    for (int i = 0; i < c; i++) blockOf[i] = 0;
    for (int i = 0; i < numPorts; i++) {
        if ((S >> ports[i]) & 1) { lab[i] = 0; continue; }
        int j = 0;
        while (!((comp[j] >> ports[i]) & 1)) j++;
        if (!blockOf[j]) blockOf[j] = ++blocks;
        lab[i] = blockOf[j];
    }
    key = codeToIndex[codeOf(lab)];
    value = (c - blocks) - pc(S);
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: check_atom_sides R [list|first]\n"); return 2; }
    r = atoi(argv[1]);
    if (r < 1 || r > 8) { fprintf(stderr, "R must be between 1 and 8\n"); return 2; }
    bool first = argc > 2 && !strcmp(argv[2], "first");
    bool list = argc > 2 && !strcmp(argv[2], "list");
    long long sides = 0, atoms = 0, passing = 0, edgesTotal = 0, edgesPassing = 0;
    std::string line;
    std::vector<int> best, bestXY, bound, realized, realizedXY, allowedEmpty;
    std::vector<char> edgePasses;
    u32 comp[32], h[32];
    while (std::getline(std::cin, line)) {
        if (!readGraph6(line)) continue;
        sides++;
        int def[32];
        numPorts = 0;
        bool degreeOk = true;
        for (int v = 0; v < n; v++) {
            def[v] = r - pc(adj[v]);
            if (def[v] < 0) degreeOk = false;
            for (int j = 0; j < def[v] && numPorts < 16; j++) ports[numPorts++] = v;
        }
        if (!degreeOk || numPorts <= 0 || numPorts >= r) continue;
        bool atom = true;
        for (u32 X = 1; X < full && atom; X++) {
            int b = 0;
            for (u32 t = X; t; t &= t - 1) { int v = lo(t); b += pc(adj[v] & ~X) + def[v]; }
            if (b < r) atom = false;
        }
        if (!atom) continue;
        atoms++;
        if (numPorts != K) buildKeys(numPorts);

        // best[P]: largest value of a nonempty vertex set with pattern P.
        best.assign(numKeys, NEG);
        for (u32 S = 1;; S++) {
            int c = components(adj, full & ~S, comp), key, value;
            keyValue(comp, c, S, key, value);
            if (value > best[key]) best[key] = value;
            if (S == full) break;
        }
        realized.clear();
        for (int a = 0; a < numKeys; a++) if (best[a] > NEG) realized.push_back(a);
        // bound[K] = F(K). The empty set has value 0 and the pattern with one block.
        bound.assign(numKeys, 0);
        for (int b = 0; b < numKeys; b++) {
            int top = mergedTable[static_cast<size_t>(keyAllOne) * numKeys + b];
            for (int a : realized) top = std::max(top, best[a] + mergedTable[static_cast<size_t>(a) * numKeys + b]);
            bound[b] = top;
        }
        // Patterns K without deleted ports with val(Z) + join(pat(Z), K) <= 0 for all nonempty Z.
        allowedEmpty.clear();
        for (int b : emptyKeys) {
            int top = NEG;
            for (int a : realized) top = std::max(top, best[a] + mergedTable[static_cast<size_t>(a) * numKeys + b]);
            if (top <= 0) allowedEmpty.push_back(b);
        }

        int failing = 0, passed = 0;
        edgePasses.assign(m, 0);
        for (int e = 0; e < m; e++) {
            int x = eu[e], y = ev[e];
            for (int v = 0; v < n; v++) h[v] = adj[v];
            h[x] &= ~(1u << y); h[y] &= ~(1u << x);
            u32 avoid = (1u << x) | (1u << y);
            // bestXY[P]: largest value in A - xy of a set with pattern P that avoids x and y
            // and separates them. The empty set does not separate them in an atom side.
            bestXY.assign(numKeys, NEG);
            for (u32 S = 1;; S++) {
                if (!(S & avoid)) {
                    int c = components(h, full & ~S, comp);
                    int ix = 0;
                    while (!((comp[ix] >> x) & 1)) ix++;
                    if (!((comp[ix] >> y) & 1)) {
                        int key, value;
                        keyValue(comp, c, S, key, value);
                        if (value > bestXY[key]) bestXY[key] = value;
                    }
                }
                if (S == full) break;
            }
            realizedXY.clear();
            for (int a = 0; a < numKeys; a++) if (bestXY[a] > NEG) realizedXY.push_back(a);
            bool ok = false;
            for (int b = 0; b < numKeys && !ok; b++) {
                int top = NEG;
                for (int a : realizedXY) top = std::max(top, bestXY[a] + mergedTable[static_cast<size_t>(a) * numKeys + b]);
                if (top > bound[b]) ok = true;
            }
            for (size_t i = 0; i < allowedEmpty.size() && !ok; i++) {
                int b = allowedEmpty[i], top = NEG;
                for (int a : realizedXY) top = std::max(top, bestXY[a] + mergedTable[static_cast<size_t>(a) * numKeys + b]);
                if (top >= 1) ok = true;
            }
            edgePasses[e] = ok;
            if (ok) passed++; else failing++;
            if (!ok && first) break;
        }
        if (!first) { edgesTotal += m; edgesPassing += passed; }
        if (failing == 0) passing++;
        if (list) {
            printf("%s ports=%d edges=%d passing=%d", line.c_str(), numPorts, m, passed);
            // Edges are stored by increasing second end; print them by increasing (x, y).
            for (int x = 0; x < n; x++)
                for (int e = 0; e < m; e++)
                    if (eu[e] == x && edgePasses[e]) printf(" %d-%d", eu[e], ev[e]);
            printf("\n");
        } else if (failing == 0) {
            printf("PASS %s\n", line.c_str());
        }
    }
    printf("sides=%lld atoms=%lld all_edges_pass=%lld", sides, atoms, passing);
    if (!first) printf(" edges=%lld edges_passing=%lld", edgesTotal, edgesPassing);
    printf("\n");
    return 0;
}
