// Exhaustive replay of the five obstructions in EightTritGrid.GridTests.
// The file read by main contains comparison counts only. No search decision,
// representative, graph edge or pruning rule is supplied by the certificate.

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <thread>
#include <vector>

namespace {
using std::array;
using std::vector;
using U = std::uint64_t;
using Shape = array<int, 4>;
using Perm = array<int, 9>;
template<int N> using Mask = array<U, N>;

void require(bool ok, const char* message) {
    if (!ok) {
        std::cerr << "Verification failed: " << message << '\n';
        std::exit(1);
    }
}

int bits(unsigned x) { return std::popcount(x); }
int width(int size) { return (size + 63) / 64; }

constexpr int Q = 6561; // 3^8
constexpr int L = (Q + 63) / 64;
using TritMask = Mask<L>;

array<int, 8> digits[Q];
int packed[Q], zero[Q], equal[Q];
TritMask near[5][Q], fresh[256], sorted[256];

int tritDistance(int u, int v) {
    unsigned z = packed[u] ^ packed[v];
    return bits((z | (z >> 1)) & 0x5555U);
}

void initialize() {
    for (int u = 0; u < Q; ++u) {
        for (int i = 7, w = u; i >= 0; --i, w /= 3) digits[u][i] = w % 3;
        int two = 0, descent = 0;
        for (int i = 0; i < 8; ++i) {
            int a = digits[u][i];
            packed[u] = 4 * packed[u] + a;
            if (a == 0) zero[u] |= 1 << i;
            if (a == 2) two |= 1 << i;
            if (i && a == digits[u][i-1]) equal[u] |= 1 << i;
            if (i && a < digits[u][i-1]) descent |= 1 << i;
        }
        for (int m = 0; m < 256; ++m) {
            if (!(m & two)) fresh[m][u/64] |= U{1} << (u%64);
            if (!(m & descent)) sorted[m][u/64] |= U{1} << (u%64);
        }
    }
    for (int u = 0; u < Q; ++u) for (int v = 0; v < Q; ++v) {
        int d = tritDistance(u, v);
        for (int c = 0; c <= 4; ++c)
            if (d + c >= 7) near[c][u][v/64] |= U{1} << (v%64);
    }
}

struct Row {
    int x, u; // the binary label and the index of the ternary word
    int distance(Row v) const { return bits(x ^ v.x) + tritDistance(u, v.u); }
};
using Rows = vector<Row>;

// All eight isometries of a two-bit square.
int move(int x, int g) {
    if (g & 4) x = 2 * (x % 2) + x / 2;
    return x ^ (g & 3);
}
bool maximal(Shape s) {
    for (int g = 0; g < 8; ++g) {
        Shape t{};
        for (int x = 0; x < 4; ++x) t[x] = s[move(x, g)];
        if (s < t) return false;
    }
    return true;
}

// The anchor A is the section with both distinguished bits zero. Permute
// rows into binary label order. Work with restricted growth strings for
// the trit columns, sorted lexicographically.
struct Anchors {
    int n;
    Rows a;
    vector<Perm> perms;
    vector<int> rename;
    U raw = 0;
    vector<Rows> reps;

    bool canonical() const {
        array<int, 8> current{};
        for (Row v : a) for (int j = 0; j < 8; ++j)
            current[j] = 3 * current[j] + digits[v.u][j];
        for (const auto& p : perms) {
            array<int, 8> other{};
            for (int i = n-1; i >= 0; --i) for (int j = 0; j < 8; ++j)
                other[j] = 3 * other[j] + digits[a[p[i]].u][j];
            for (int& v : other) {
                v = rename[v];
                if (v < current[0]) return false;
            }
            std::sort(other.begin(), other.end());
            if (other < current) return false;
        }
        return true;
    }

    // z records all-zero column prefixes. e records adjacent equal prefixes.
    void extend(int i, int z, int e) {
        if (i == n) {
            ++raw;
            if (canonical()) reps.push_back(a);
            return;
        }
        TritMask possible = fresh[z];
        for (int k = 0; k < L; ++k) possible[k] &= sorted[e][k];
        for (int t = 0; t < i; ++t) {
            const auto& allowable = near[bits(a[i].x ^ a[t].x)][a[t].u];
            for (int k = 0; k < L; ++k) possible[k] &= allowable[k];
        }
        for (int k = 0; k < L; ++k) for (U m = possible[k]; m; m &= m-1) {
            int u = 64*k + std::countr_zero(m);
            a[i].u = u;
            extend(i+1, z & zero[u], e & equal[u]);
        }
    }

    explicit Anchors(Shape s) {
        for (int x = 0; x < 4; ++x) for (int i = 0; i < s[x]; ++i) a.push_back({x,0});
        n = static_cast<int>(a.size());
        require(7 <= n && n <= 9, "anchor size");
        Perm p{};
        std::iota(p.begin(), p.end(), 0);
        // Retain every row permutation induced by a binary isometry,
        // including arbitrary permutations within a repeated label.
        do {
            for (int g = 0; g < 8; ++g) {
                int i = 0;
                while (i < n && a[p[i]].x == move(a[i].x, g)) ++i;
                if (i == n) {
                    perms.push_back(p);
                    break;
                }
            }
        } while (std::next_permutation(p.begin(), p.begin()+n));
        // Read a column from least significant trit first, rename in order
        // of appearance, and store the result with first trit most significant.
        int count = 1;
        for (int i = 0; i < n; ++i) count *= 3;
        rename.resize(count);
        for (int v = 0; v < count; ++v) {
            int next = 0, names[3] = {-1,-1,-1};
            for (int i = 0, w = v; i < n; ++i, w /= 3) {
                int& label = names[w % 3];
                if (label < 0) label = next++;
                rename[v] = 3 * rename[v] + label;
            }
        }
        extend(1, zero[0], equal[0]);
    }
};

// Candidate rows at cross-distance at least 7-cost from each given row.
// If labels=8, the rows have three remaining bits, otherwise two.
Rows candidates(const Rows& given, int cost, int labels = 4) {
    Rows out;
    for (int x = 0; x < labels; ++x) {
        TritMask allowed{};
        bool first = true;
        for (Row v : given) {
            int c = cost + bits(x ^ v.x);
            require(c <= 4, "distance mask index");
            const auto& m = near[c][v.u];
            if (first) allowed = m;
            else for (int k = 0; k < L; ++k) allowed[k] &= m[k];
            first = false;
        }
        require(!first, "empty list of constraints");
        for (int k = 0; k < L; ++k) for (U m = allowed[k]; m; m &= m-1)
            out.push_back({x, 64*k + std::countr_zero(m)});
    }
    return out;
}

// Enumerate cliques in decreasing order of vertex index. Adjacency
// masks only need to contain earlier vertices.
using Choice = array<int, 7>;
template<int N> struct Graph {
    using Set = Mask<N>;
    vector<Set> lower;
    Set all{};
    int w;

    explicit Graph(const Rows& vertices) : lower(vertices.size()), w(width(vertices.size())) {
        require(w <= N, "graph capacity");
        for (int i = 0; i < int(vertices.size()); ++i) {
            all[i/64] |= U{1} << (i%64);
            for (int j = 0; j < i; ++j)
                if (vertices[i].distance(vertices[j]) >= 7) lower[i][j/64] |= U{1} << (j%64);
        }
    }

    // Only the first min(7, requested size) entries are needed by callers
    // that consume actual vertex indices. A mere existence test can be larger.
    template<class F>
    void visit(Set& m, int len, int size, int need, Choice& c, F& done) const {
        for (int k = len-1; k >= 0; --k) while (m[k]) {
            if (size < need) return;
            int i = 64*k + 63 - std::countl_zero(m[k]);
            m[k] ^= U{1} << (i%64);
            --size;
            if (need <= 7) c[need-1] = i;
            if (need == 1) {
                done(c);
                continue;
            }
            Set next;
            int count = 0;
            for (int j = 0; j <= k; ++j)
                count += std::popcount(next[j] = m[j] & lower[i][j]);
            if (count >= need-1) visit(next, k+1, count, need-1, c, done);
        }
    }
    template<class F> void enumerate(Set m, int need, F done) const {
        int size = 0;
        for (int k = 0; k < w; ++k) size += std::popcount(m[k]);
        Choice c{};
        visit(m, w, size, need, c, done);
    }
};

void excludeClique(const Rows& pool, int need) {
    if (int(pool.size()) < need) return;
    Graph<32> graph(pool);
    graph.enumerate(graph.all, need, [](const Choice&) {
        require(false, "a forbidden clique exists");
    });
}

struct Census {
    U sides = 0; // 15-row sides for n=8,9
    U adjacent = 0; // choices of B
    U pairs = 0; // compatible B,C pairs
    U last = 0; // candidate rows in D, summed over pairs
    void add(Census c) {
        sides += c.sides;
        adjacent += c.adjacent;
        pairs += c.pairs;
        last += c.last;
    }
};

// D is opposite A and adjacent to B and C. Set an additional bit on A
// only, so one common distance-six test imposes all three constraints.
void opposite(const Rows& a, const Rows& pool, const Choice& b, int nb,
              const Choice& c, int nc, int nd, Census& stats) {
    ++stats.pairs;
    Rows given;
    given.reserve(a.size() + nb + nc);
    for (Row v : a) given.push_back({v.x + 4, v.u});
    for (int i = 0; i < nb; ++i) given.push_back(pool[b[i]]);
    for (int i = 0; i < nc; ++i) given.push_back(pool[c[i]]);
    auto last = candidates(given, 1);
    stats.last += last.size();
    excludeClique(last, nd);
}

// An anchor of eight or nine rows is used in three different tests.
Census large(const Rows& a, const Rows& pool) {
    Census stats;
    int n = int(a.size());
    using G = Graph<10>;
    G g(pool);
    if (n == 9) g.enumerate(g.all, 7, [](const Choice&) {
        require(false, "nine rows extend by seven");
    });
    // In a 15-row three-bit side the larger part of a bit split has
    // eight or nine rows. Restore that bit, then test the opposite side.
    g.enumerate(g.all, 15-n, [&](const Choice& b) {
        ++stats.sides;
        Rows side = a;
        for (int i = 0; i < 15-n; ++i) {
            Row v = pool[b[i]];
            side.push_back({v.x + 4, v.u});
        }
        excludeClique(candidates(side, 1, 8), 10);
    });

    vector<G::Set> compatible(pool.size());
    for (int i = 0; i < int(pool.size()); ++i)
        for (int j = 0; j < int(pool.size()); ++j)
            if (pool[i].distance(pool[j]) >= 5) compatible[i][j/64] |= U{1} << (j%64);
    // In the grid tests B and C sit at distance two from one another.
    g.enumerate(g.all, 14-n, [&](const Choice& b) {
        ++stats.adjacent;
        auto good = g.all;
        for (int i = 0; i < 14-n; ++i) for (int k = 0; k < g.w; ++k)
            good[k] &= compatible[b[i]][k];
        g.enumerate(good, 13-n, [&](const Choice& c) {
            opposite(a, pool, b, 14-n, c, 13-n, n-1, stats);
        });
    });
    return stats;
}

// A seven-row B must have specified multiplicities in the four binary
// cells. Each cell has its own mask to speed up the quota checks.
struct BalancedCliques {
    using Set = Mask<24>;
    using Table = array<Set, 4>;
    Shape size{}, offset{}, len{}, order{}, need{};
    array<vector<Table>, 4> adj;
    vector<Choice> choices;
    Choice b{};

    explicit BalancedCliques(const Rows& pool) {
        for (Row v : pool) ++size[v.x];
        for (int x = 0; x < 4; ++x) {
            if (x) offset[x] = offset[x-1] + size[x-1];
            len[x] = width(size[x]);
            require(len[x] <= 24, "binary cell capacity");
            adj[x].resize(size[x]);
            for (int i = 0; i < size[x]; ++i)
                require(pool[offset[x]+i].x == x, "binary cell order");
        }
        for (int x = 0; x < 4; ++x) for (int y = 0; y < 4; ++y)
            for (int i = 0; i < size[x]; ++i) {
                Row v = pool[offset[x]+i];
                // Within one cell use strictly increasing indices.
                for (int j = x == y ? i+1 : 0; j < size[y]; ++j)
                    if (v.distance(pool[offset[y]+j]) >= 7)
                        adj[x][i][y][j/64] |= U{1} << (j%64);
            }
    }

    void extend(const Table& live, int layer, int index) {
        if (index == 7) {
            choices.push_back(b);
            return;
        }
        while (layer < 4 && !need[order[layer]]) ++layer;
        require(layer < 4, "inconsistent quotas");
        int x = order[layer];
        --need[x];
        for (int k = 0; k < len[x]; ++k) for (U m = live[x][k]; m; m &= m-1) {
            int i = 64*k + std::countr_zero(m);
            b[index] = offset[x]+i;
            Table next;
            bool possible = true;
            for (int j = layer; j < 4; ++j) {
                int y = order[j];
                if (!need[y]) continue;
                int count = 0;
                for (int h = 0; h < len[y]; ++h)
                    count += std::popcount(next[y][h] = live[y][h] & adj[x][i][y][h]);
                if (count < need[y]) {
                    possible = false;
                    break;
                }
            }
            if (possible) extend(next, layer, index+1);
        }
        ++need[x];
    }

    void enumerate(Shape target) {
        need = target;
        Table root{};
        for (int x = 0; x < 4; ++x) {
            order[x] = x;
            for (int j = 0; j < size[x]; ++j) root[x][j/64] |= U{1} << (j%64);
        }
        // Try large quotas first, breaking ties in favour of nearby cells.
        // This only permutes the four cells.
        for (int i = 0; i < 4; ++i) {
            auto cost = [&](int x) {
                int d = 0;
                for (int j = 0; j < i; ++j) d += need[order[j]] * bits(x ^ order[j]);
                return 200*d + size[x] - 500*need[x];
            };
            for (int j = i+1; j < 4; ++j)
                if (cost(order[j]) < cost(order[i])) std::swap(order[i], order[j]);
        }
        extend(root, 0, 0);
    }
};

Census small(Shape s, const Rows& a, const Rows& pool) {
    Census stats;
    BalancedCliques all(pool);
    // Both bits of A union B must be balanced. C has the same constraints.
    for (int x = 0; x <= 3; ++x) for (int y = 0; y <= 3; ++y)
        for (int z = 0; z <= 3; ++z) {
            int t = 7-x-y-z;
            if (t < 0 || t > 3) continue;
            if (s[0]+s[1]+x+y == 7 && s[0]+s[2]+x+z == 7)
                all.enumerate({x,y,z,t});
        }
    const auto& list = all.choices;
    stats.adjacent = list.size();
    // B and C can be interchanged. B=C is impossible since their cross
    // distance must be at least five. Cache failed tests of individual
    // candidate rows against the current B.
    vector<int> failed(pool.size(), -1);
    for (int i = 0; i < int(list.size()); ++i) {
        const auto& b = list[i];
        for (int j = 0; j < i; ++j) {
            const auto& c = list[j];
            bool ok = true;
            for (int v : c) if (failed[v] == i) {
                ok = false;
                break;
            }
            if (!ok) continue;
            for (int v : c) {
                for (int u : b) if (pool[u].distance(pool[v]) < 5) {
                    failed[v] = i;
                    ok = false;
                    break;
                }
                if (!ok) break;
            }
            if (ok) opposite(a, pool, b, 7, c, 7, 6, stats);
        }
    }
    return stats;
}

Census check(Shape s, const vector<Rows>& reps) {
    // All workers read immutable anchors and write disjoint local counts.
    std::atomic<std::size_t> cursor{0};
    array<Census, 4> counts{};
    array<std::thread, 4> workers;
    for (int w = 0; w < 4; ++w) workers[w] = std::thread([&,w] {
        while (true) {
            auto k = cursor.fetch_add(1);
            if (k >= reps.size()) break;
            const Rows& a = reps[k];
            auto pool = candidates(a, 1);
            counts[w].add(a.size() == 7 ? small(s, a, pool) : large(a, pool));
        }
    });
    Census total;
    for (int w = 0; w < 4; ++w) {
        workers[w].join();
        total.add(counts[w]);
    }
    return total;
}
} // namespace

int main(int argc, char** argv) {
    require(argc == 2, "expected a census file");
    std::ifstream in(argv[1]);
    require(bool(in), "cannot open census");
    initialize();
    for (int n : {9,8,7}) {
        // Four rows in one binary cell would require an unordered
        // distance sum of at least 42 in the trits, whose maximum is 40.
        for (int x = 0; x <= 3; ++x) for (int y = 0; y <= 3; ++y)
            for (int z = 0; z <= 3; ++z) {
                int t = n-x-y-z;
                Shape s{x,y,z,t};
                if (t < 0 || t > 3 || !maximal(s)) continue;
                int label = 1000*x+100*y+10*z+t;
                int id;
                U raw, reps;
                Census expected;
                require(bool(in >> id >> raw >> reps >> expected.sides >> expected.adjacent
                    >> expected.pairs >> expected.last) && id == label, "census ordering");
                Anchors anchors(s);
                require(anchors.raw == raw && anchors.reps.size() == reps, "anchor census mismatch");
                Census c = check(s, anchors.reps);
                std::cout << id << ' ' << raw << ' ' << reps << ' ' << c.sides << ' '
                    << c.adjacent << ' ' << c.pairs << ' ' << c.last << std::endl;
                require(c.sides == expected.sides && c.adjacent == expected.adjacent &&
                    c.pairs == expected.pairs && c.last == expected.last, "extension census mismatch");
            }
    }
    std::string extra;
    require(!(in >> extra) && in.eof(), "trailing census entries or read error");
    std::cout << "All five distance-seven obstructions verified.\n";
}
