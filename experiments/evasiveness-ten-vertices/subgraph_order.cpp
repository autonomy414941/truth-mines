// Stage B: the covering pairs of the order "G is isomorphic to a subgraph of H" on a list of
// graphs with n <= 11 vertices.
//
// Input (classes.txt): "n count", then one edge mask per line; bit i is the i-th pair (a, b),
// a < b, in lexicographic order. Optional input (lattice.txt): lines "H G" of pairs that are
// already known, G below H; every pair is tested again when CHECK_LATTICE is set.
// Output: lines "H G" for every covering pair, G below H.
//
// Build: g++ -O2 -o subgraph_order subgraph_order.cpp
// Usage: subgraph_order classes.txt covers.txt [lattice.txt]
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

static int n;

struct Graph {
    uint16_t adj[11];
    int degree[11];
    int sorted_degree[11];
    int edges;
    int triangles;
    int around[11][11];  // around[v]: the degrees of the neighbours of v, decreasing
};

static Graph make_graph(unsigned long long mask) {
    Graph g{};
    int bit = 0;
    for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b, ++bit)
            if (mask >> bit & 1ULL) {
                g.adj[a] |= 1 << b;
                g.adj[b] |= 1 << a;
                ++g.edges;
            }
    for (int v = 0; v < n; ++v) g.degree[v] = __builtin_popcount(g.adj[v]);
    for (int v = 0; v < n; ++v) g.sorted_degree[v] = g.degree[v];
    std::sort(g.sorted_degree, g.sorted_degree + n, [](int a, int b) { return a > b; });
    for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b)
            if (g.adj[a] >> b & 1) g.triangles += __builtin_popcount(g.adj[a] & g.adj[b] & ~((2u << b) - 1));
    for (int v = 0; v < n; ++v) {
        int k = 0;
        for (int w = 0; w < n; ++w)
            if (g.adj[v] >> w & 1) g.around[v][k++] = g.degree[w];
        std::sort(g.around[v], g.around[v] + k, [](int a, int b) { return a > b; });
    }
    return g;
}

// Search for an injective map of the vertices of g with an edge into the vertices of h that
// sends edges to edges. domain[v]: the vertices of h that v may still go to.
static bool extend(const Graph& g, const Graph& h, unsigned todo, uint16_t* domain) {
    if (!todo) return true;
    // The vertex with the fewest places left; all places together must be enough.
    int v = -1, fewest = 99;
    unsigned all = 0;
    for (unsigned rest = todo; rest; rest &= rest - 1) {
        int u = __builtin_ctz(rest);
        int size = __builtin_popcount(domain[u]);
        if (size == 0) return false;
        all |= domain[u];
        if (size < fewest) { fewest = size; v = u; }
    }
    if (__builtin_popcount(all) < __builtin_popcount(todo)) return false;
    todo &= ~(1u << v);
    uint16_t saved[11];
    for (unsigned places = domain[v]; places; places &= places - 1) {
        int w = __builtin_ctz(places);
        bool alive = true;
        for (unsigned rest = todo; rest; rest &= rest - 1) {
            int u = __builtin_ctz(rest);
            saved[u] = domain[u];
            domain[u] &= ~(1u << w);
            if (g.adj[v] >> u & 1) domain[u] &= h.adj[w];
            if (!domain[u]) alive = false;
        }
        if (alive && extend(g, h, todo, domain)) return true;
        for (unsigned rest = todo; rest; rest &= rest - 1) {
            int u = __builtin_ctz(rest);
            domain[u] = saved[u];
        }
    }
    return false;
}

static bool embeds_plain(const Graph& g, const Graph& h) {
    if (g.edges > h.edges || g.triangles > h.triangles) return false;
    for (int i = 0; i < n; ++i)
        if (g.sorted_degree[i] > h.sorted_degree[i]) return false;
    uint16_t domain[11];
    unsigned todo = 0;
    for (int v = 0; v < n; ++v) {
        domain[v] = 0;
        if (g.degree[v] == 0) continue;
        todo |= 1u << v;
        for (int w = 0; w < n; ++w) {
            if (h.degree[w] < g.degree[v]) continue;
            bool fits = true;
            for (int i = 0; i < g.degree[v]; ++i)
                if (g.around[v][i] > h.around[w][i]) { fits = false; break; }
            if (fits) domain[v] |= 1u << w;
        }
        if (!domain[v]) return false;
    }
    return extend(g, h, todo, domain);
}

struct Entry {
    Graph graph, complement;
    int edges;
};

// g is a subgraph of h exactly when the complement of h is a subgraph of the complement of
// g; the test runs on the pair with fewer edges.
static bool embeds(const Entry& g, const Entry& h) {
    if (g.edges > h.edges) return false;
    if (g.edges + h.edges <= n * (n - 1) / 2) return embeds_plain(g.graph, h.graph);
    return embeds_plain(h.complement, g.complement);
}

int main(int argc, char** argv) {
    if (argc != 3 && argc != 4) return 2;
    FILE* in = fopen(argv[1], "r");
    int count;
    if (!in || fscanf(in, "%d %d", &n, &count) != 2) return 2;
    std::vector<Entry> graphs;
    const unsigned long long full = (1ULL << (n * (n - 1) / 2)) - 1;
    for (int i = 0; i < count; ++i) {
        unsigned long long mask;
        if (fscanf(in, "%llu", &mask) != 1) return 2;
        Entry entry{make_graph(mask), make_graph(full & ~mask), 0};
        entry.edges = entry.graph.edges;
        graphs.push_back(entry);
    }
    fclose(in);
    std::vector<int> by_edges(count);
    for (int i = 0; i < count; ++i) by_edges[i] = i;
    std::stable_sort(by_edges.begin(), by_edges.end(),
                     [&](int a, int b) { return graphs[a].edges < graphs[b].edges; });
    std::vector<int> rank(count);
    for (int i = 0; i < count; ++i) rank[by_edges[i]] = i;
    // known[r]: the ranks of the graphs that the lattice file puts directly below rank r.
    std::vector<std::vector<int>> known(count);
    long long given = 0;
    if (argc == 4) {
        FILE* lattice = fopen(argv[3], "r");
        if (!lattice) return 2;
        int big, small;
        while (fscanf(lattice, "%d %d", &big, &small) == 2) {
            if (graphs[small].edges >= graphs[big].edges) return 3;
            if (getenv("CHECK_LATTICE") && !embeds(graphs[small], graphs[big])) return 4;
            known[rank[big]].push_back(rank[small]);
            ++given;
        }
        fclose(lattice);
    }
    const int words = (count + 63) / 64;
    // below[r]: the ranks of the graphs strictly below the graph of rank r; above[r]: above it.
    std::vector<uint64_t> below((size_t)count * words, 0), above((size_t)count * words, 0);
    std::vector<uint64_t> refused(words), inner(words);
    FILE* out = fopen(argv[2], "w");
    long long tests = 0, pairs = 0, covers = 0;
    for (int r = 0; r < count; ++r) {
        const Entry& h = graphs[by_edges[r]];
        uint64_t* row = &below[(size_t)r * words];
        // Go up from the graphs with the fewest edges. When g is not below h, nothing above g
        // is below h, so those graphs are not tested.
        std::fill(refused.begin(), refused.end(), 0);
        // What is below a graph that is known to be below h is below h.
        for (int s : known[r]) {
            const uint64_t* sub = &below[(size_t)s * words];
            for (int w = 0; w < words; ++w) row[w] |= sub[w];
            row[s >> 6] |= 1ULL << (s & 63);
        }
        for (int s = 0; s < r; ++s) {
            const Entry& g = graphs[by_edges[s]];
            if (g.edges == h.edges) break;
            if (row[s >> 6] >> (s & 63) & 1) {
                above[(size_t)s * words + (r >> 6)] |= 1ULL << (r & 63);
                ++pairs;
                continue;
            }
            if (refused[s >> 6] >> (s & 63) & 1) continue;
            ++tests;
            if (embeds(g, h)) {
                row[s >> 6] |= 1ULL << (s & 63);
                above[(size_t)s * words + (r >> 6)] |= 1ULL << (r & 63);
                ++pairs;
            } else {
                const uint64_t* up = &above[(size_t)s * words];
                for (int w = 0; w < words; ++w) refused[w] |= up[w];
            }
        }
        // h covers g when g is below h and below nothing else that is below h.
        std::fill(inner.begin(), inner.end(), 0);
        for (int s = 0; s < r; ++s)
            if (row[s >> 6] >> (s & 63) & 1) {
                const uint64_t* sub = &below[(size_t)s * words];
                for (int w = 0; w < words; ++w) inner[w] |= sub[w];
            }
        for (int s = 0; s < r; ++s)
            if ((row[s >> 6] >> (s & 63) & 1) && !(inner[s >> 6] >> (s & 63) & 1)) {
                fprintf(out, "%d %d\n", by_edges[r], by_edges[s]);
                ++covers;
            }
    }
    fclose(out);
    fprintf(stderr, "graphs %d given %lld tests %lld pairs %lld covers %lld\n", count, given, tests,
            pairs, covers);
    return 0;
}
