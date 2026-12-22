// Independent integer check of a stream of bisection proofs. The verifier
// chooses the instances, derives the rows and reconstructs every vertex.
#include "catalogue.hpp"

using namespace five;

namespace {
using I64 = std::int64_t;
using U64 = std::uint64_t;
static_assert(sizeof(int) == 4 && sizeof(unsigned) == 4);
static_assert(max_vertices == (1 << 14));

int byte() {
    static unsigned char buffer[65536];
    static std::size_t next = 0, end = 0;
    if (next == end) {
        next = 0;
        end = std::fread(buffer, 1, sizeof buffer, stdin);
        if (!end) return EOF;
    }
    return buffer[next++];
}

int read_byte() {
    int b = byte();
    require(b != EOF, "truncated certificate");
    return b;
}

int word() {
    int lo = read_byte();
    return lo + 256*read_byte();
}

struct Vertex {
    Tuple q, freq;
    bool bound;
    int score[5][max_rows];
    I64 diagonal[max_rows];
};

struct Verifier {
    const Catalogue& cat;
    Vertex table[max_vertices];
    int n = 0, used = 0, splits = 0;
    Tuple support;
    U64 cache[65536]{};
    U64 systems = 0, instances = 0, rows = 0, separate = 0, leaves = 0, vertices = 0;

    explicit Verifier(const Catalogue& c) : cat(c) {}

    void read_table() {
        n = word();
        require(5 <= n && n <= max_vertices, "vertex count");
        for (int v = 0; v < n; ++v) {
            Vertex& p = table[v];
            p.bound = false;
            int total = 0;
            for (int& q : p.q) {
                unsigned lo = word();
                unsigned value = lo + 65536u*unsigned(word());
                require(value <= 200000, "lottery coordinate");
                q = int(value);
                total += q;
            }
            require(0 < total && total <= 200000, "lottery weight");
        }
        used = splits = 0;
        vertices += n;
    }

    // Every call uses a unit vector times scale or the exact midpoint
    // of two bound vertices. An index can only ever mean one point.
    void bind(int id, const Tuple& freq, const Tests& tests) {
        require(id < n, "vertex reference");
        Vertex& p = table[id];
        if (p.bound) {
            require(p.freq == freq, "inconsistent vertex reference");
            return;
        }
        p.bound = true;
        p.freq = freq;
        ++used;
        for (int r = 0; r < tests.count; ++r) {
            const Row& x = *tests.test[r];
            I64 u = 0;
            for (int t = 0; t < 5; ++t) {
                int v = support[t];
                int score = 0;
                for (int c = 0; c < 5; ++c)
                    score += p.q[c] * (2500*x.low[v][c] - 1329*x.drop[v]);
                p.score[t][r] = score;
                u += I64(freq[t])*score;
            }
            require(u <= 0, "positive diagonal");
            p.diagonal[r] = u;
        }
    }

    // Cache only successful checks. The complete key includes both
    // indices and a unique system number, even after a hash collision.
    void pair(int i, int j, int m) {
        if (i > j) std::swap(i, j);
        U64 key = (systems << 28) | (U64(i) << 14) | U64(j);
        U64& previous = cache[(unsigned(i)*2654435761u + unsigned(j)*40503u) >> 16];
        if (previous == key) return;
        const Vertex& p = table[i];
        const Vertex& q = table[j];
        for (int r = 0; r < m; ++r) {
            I64 b = 0;
            for (int t = 0; t < 5; ++t) {
                b += I64(p.freq[t]) * q.score[t][r];
                b += I64(q.freq[t]) * p.score[t][r];
            }
            require(b <= 0 || __int128(4)*b*b <= __int128(p.diagonal[r])*q.diagonal[r],
                    "cross term failed");
        }
        previous = key;
    }

    void tree(Tuple cell, const Tests& tests, int depth) {
        int token = read_byte();
        if (token == 0) {
            for (int i = 0; i < 5; ++i)
                for (int j = i+1; j < 5; ++j)
                    pair(cell[i], cell[j], tests.count);
            ++leaves;
            return;
        }
        require(depth < 80 && ++splits <= max_splits, "tree size");
        int i = (token-1)/5, j = (token-1)%5;
        require(i < j && i < 5, "invalid split");
        int id = word();
        Tuple mid;
        for (int t = 0; t < 5; ++t) {
            int v = table[cell[i]].freq[t] + table[cell[j]].freq[t];
            require(v % 2 == 0, "inexact midpoint");
            mid[t] = v/2;
        }
        bind(id, mid, tests);
        Tuple left = cell;
        left[i] = id;
        tree(left, tests, depth+1);
        cell[j] = id;
        tree(cell, tests, depth+1);
    }

    void system(const Tests& tests) {
        ++systems;
        require(systems < (U64(1) << 36), "system number overflow");
        read_table();
        for (int i = 0; i < 5; ++i) {
            Tuple unit{};
            unit[i] = scale;
            bind(i, unit, tests);
        }
        tree({0,1,2,3,4}, tests, 0);
        require(used == n, "unused vertex");
    }

    void check(Tuple s) {
        for (int v : s) require(read_byte() == v, "wrong ranking support");
        support = s;
        Tests all(cat, s, -1);
        rows += all.count;
        int how = read_byte();
        require(how == 0 || how == 1, "invalid system selector");
        if (how == 0) {
            system(all);
        } else {
            ++separate;
            for (int omitted = 0; omitted < 5; ++omitted)
                system(Tests(cat, s, omitted));
        }
        ++instances;
        if (instances % 50000 == 0) {
            std::printf("Checked %llu supports\n", (unsigned long long)instances);
            std::fflush(stdout);
        }
    }

    void run() {
        cat.enumerate([&](Tuple s) { check(s); });
        require(byte() == EOF && std::feof(stdin) && !std::ferror(stdin), "trailing data or I/O error");
        require(instances == 980508 && rows == 28038973, "unexpected instance totals");
        std::printf("980508 supports, 28038973 tests, %llu supports using five omissions\n"
                    "%llu systems, %llu vertices, %llu leaves\n",
                    (unsigned long long)separate, (unsigned long long)systems,
                    (unsigned long long)vertices, (unsigned long long)leaves);
        std::puts("Verified five-candidate mixed systems at 1329/2500");
    }
};
}  // namespace

int main() {
    static Catalogue cat;
    static Verifier verifier(cat);
    verifier.run();
}
