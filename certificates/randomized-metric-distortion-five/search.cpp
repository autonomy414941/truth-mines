// Untrusted proposal generator. See verify.cpp for the acceptance test.
// The verifier sees only lotteries and instructions to bisect an edge.
#include "catalogue.hpp"

#include <cmath>

using namespace five;
namespace {
using Wide = std::int64_t;

void byte(int value) {
    require(std::putchar(value & 255) != EOF, "certificate write");
}

void word(int value) {
    byte(value);
    byte(value >> 8);
}

struct Point {
    Tuple freq, q;
    int payoff[5][max_rows];
    Wide slack[max_rows];
};

struct Edge {
    unsigned epoch = 0;
    int a, b;
    Wide priority;
};

struct Search {
    const Catalogue& cat;
    Tuple support;
    int m;
    int low[max_rows][5][5], drop[max_rows][5];
    Point points[max_vertices];
    int count, splits;
    unsigned epoch = 0, seen[max_vertices]{};
    int index[max_vertices];
    Edge edges[32768];
    vector<unsigned char> tree;
    bool retry;

    explicit Search(const Catalogue& c) : cat(c) {}

    // Solve max sum p subject to (average suffix minima) p <=
    // average drop, p >= 0. Start with the slack basis. Only the
    // direction of the solution is used. Work with primitive weights
    // so the pivot tolerances do not depend on the global scale.
    bool propose(Point& pt) {
        double table[max_rows+1][6];
        int row[max_rows], col[5];
        int g = 0;
        for (int u : pt.freq) g = std::gcd(g, u);
        for (int j = 0; j < 5; ++j) {
            table[m][j] = -1;
            col[j] = j;
        }
        table[m][5] = 0;
        for (int r = 0; r < m; ++r) {
            row[r] = 5+r;
            for (int j = 0; j <= 5; ++j) {
                int w = 0;
                for (int t = 0; t < 5; ++t)
                    w += pt.freq[t] * (j == 5 ? drop[r][t] : low[r][t][j]);
                table[r][j] = w/g;
            }
        }
        array<double, 5> p{};
        for (int step = 0;; ++step) {
            if (step > 75) return false;
            int i = -1, j = -1;
            double best = -1e-8;
            for (int k = 0; k < 5; ++k)
                if (table[m][k] < best) {
                    best = table[m][k];
                    j = k;
                }
            if (j < 0) {
                for (int r = 0; r < m; ++r)
                    if (row[r] < 5) p[row[r]] = table[r][5];
                break;
            }
            double ratio = 1e30;
            for (int r = 0; r < m; ++r) {
                if (table[r][j] < 1e-8) continue;
                double v = table[r][5] / table[r][j];
                if (v < ratio - 1e-10 ||
                    (std::abs(v-ratio) <= 1e-10 && (i == -1 || table[r][j] > table[i][j]))) {
                    ratio = v;
                    i = r;
                }
            }
            if (i < 0) {
                if (col[j] >= 5) return false;
                p[col[j]] = 1;
                break;
            }
            double inverse = 1.0 / table[i][j];
            table[i][j] = 1;
            for (double& v : table[i]) v *= inverse;
            for (int r = 0; r <= m; ++r) {
                if (r == i || table[r][j] == 0) continue;
                double a = table[r][j];
                table[r][j] = 0;
                for (int k = 0; k <= 5; ++k) table[r][k] -= a * table[i][k];
            }
            std::swap(row[i], col[j]);
        }
        double total = std::accumulate(p.begin(), p.end(), 0.0);
        if (!(total > 1e-10)) return false;

        // Scaling before rounding matters for the interpolation between
        // vertices. Use the collision probability of the top choices.
        Tuple first{};
        for (int t = 0; t < 5; ++t) first[cat.order[support[t]][0]] += pt.freq[t];
        double concentration = 0;
        for (int w : first) {
            double f = double(w) / scale;
            concentration += f*f;
        }
        double target = 100000 * (retry ? concentration : std::max(0.5, concentration));
        int sum = 0;
        for (int j = 0; j < 5; ++j) {
            double v = p[j] * target / total;
            if (!(v >= -1 && v <= 100001)) return false;
            pt.q[j] = std::max(0, int(std::lround(v)));
            sum += pt.q[j];
        }
        if (sum == 0 || sum > 200000) return false;
        for (int r = 0; r < m; ++r) {
            Wide diag = 0;
            for (int t = 0; t < 5; ++t) {
                int a = 0;
                for (int j = 0; j < 5; ++j) a += pt.q[j] * low[r][t][j];
                pt.payoff[t][r] = 2500 * a - 1329 * drop[r][t] * sum;
                diag += Wide(pt.payoff[t][r]) * pt.freq[t];
            }
            if (diag > 0) return false;
            pt.slack[r] = -diag;
        }
        return true;
    }

    int point(const Tuple& u) {
        unsigned h = 91760219;
        for (int x : u) h = h*2397 + x;
        h ^= h >> 19;
        h *= 1140071489;
        h = (h ^ (h >> 16)) % max_vertices;
        while (seen[h] == epoch) {
            if (points[index[h]].freq == u) return index[h];
            h = (h+1) % max_vertices;
        }
        if (count >= max_vertices*3/4) return -1;
        points[count].freq = u;
        if (!propose(points[count])) return -1;
        seen[h] = epoch;
        index[h] = count;
        return count++;
    }

    // Bisect a longest edge that fails the sufficient pair test.
    Wide priority(const Point& p, const Point& q) const {
        for (int r = 0; r < m; ++r) {
            Wide b = 0;
            for (int t = 0; t < 5; ++t)
                b += Wide(p.payoff[t][r])*q.freq[t] + Wide(q.payoff[t][r])*p.freq[t];
            if (b > 0 && 4*__int128(b)*b > __int128(p.slack[r])*q.slack[r]) {
                Wide d = 0;
                for (int k = 0; k < 5; ++k) {
                    Wide delta = p.freq[k] - q.freq[k];
                    d += delta * delta;
                }
                return d;
            }
        }
        return 0;
    }

    Wide weight(int i, int j) {
        if (i > j) std::swap(i, j);
        unsigned h = (unsigned(i)*1213773077u + unsigned(j)*1756222321u) >> 17;
        Edge& e = edges[h];
        if (e.epoch != epoch || e.a != i || e.b != j)
            e = {epoch, i, j, priority(points[i], points[j])};
        return e.priority;
    }

    using Matrix = array<array<Wide, 5>, 5>;

    bool cover(const Tuple& cell, const Matrix& w, int depth) {
        int i = -1, j = -1;
        Wide worst = 0;
        for (int a = 0; a < 5; ++a) {
            for (int b = a+1; b < 5; ++b) {
                if (w[a][b] > worst) {
                    worst = w[a][b];
                    i = a;
                    j = b;
                }
            }
        }
        if (i < 0) {
            tree.push_back(0);
            return true;
        }
        if (++splits > max_splits || depth >= 80) return false;
        Tuple u;
        for (int k = 0; k < 5; ++k) {
            int v = points[cell[i]].freq[k] + points[cell[j]].freq[k];
            if (v % 2) return false;
            u[k] = v/2;
        }
        int z = point(u);
        if (z < 0) return false;
        tree.push_back(1 + 5*i + j);
        tree.push_back(z & 255);
        tree.push_back(z >> 8);
        array<Wide, 5> new_edge;
        for (int k = 0; k < 5; ++k) new_edge[k] = weight(cell[k], z);
        for (int k : {i, j}) {
            Tuple child = cell;
            Matrix next = w;
            child[k] = z;
            for (int l = 0; l < 5; ++l) next[k][l] = next[l][k] = (l == k ? 0 : new_edge[l]);
            if (!cover(child, next, depth+1)) return false;
        }
        return true;
    }

    bool solve(int omitted, bool again = false) {
        Tests tests(cat, support, omitted);
        m = tests.count;
        for (int r = 0; r < m; ++r) {
            const Row& x = *tests.test[r];
            for (int t = 0; t < 5; ++t) {
                drop[r][t] = x.drop[support[t]];
                for (int j = 0; j < 5; ++j) low[r][t][j] = x.low[support[t]][j];
            }
        }
        ++epoch;
        retry = again;
        count = splits = 0;
        tree.clear();
        Tuple cell;
        Matrix w{};
        for (int k = 0; k < 5; ++k) {
            Tuple u{};
            u[k] = scale;
            cell[k] = point(u);
            if (cell[k] < 0) return false;
            for (int l = 0; l < k; ++l) w[k][l] = w[l][k] = weight(cell[k], cell[l]);
        }
        return cover(cell, w, 0);
    }

    void emit() const {
        word(count);
        for (int i = 0; i < count; ++i) {
            for (int q : points[i].q) {
                word(q);
                word(q >> 16);
            }
        }
        require(std::fwrite(tree.data(), 1, tree.size(), stdout) == tree.size(), "tree write");
    }

    void process(Tuple s) {
        support = s;
        for (int t : s) byte(t);
        if (solve(-1)) {
            byte(0);
            emit();
        } else {
            byte(1);
            for (int i = 0; i < 5; ++i) {
                if (!solve(i) && !solve(i, true)) {
                    std::fprintf(stderr, "search failed at {%d,%d,%d,%d,%d} omitted %d\n",
                                 s[0], s[1], s[2], s[3], s[4], i);
                    std::exit(1);
                }
                emit();
            }
        }
    }
};
}  // namespace

int main() {
    static Catalogue cat;
    static Search search(cat);
    cat.enumerate([](Tuple s) { search.process(s); });
    require(std::fflush(stdout) == 0, "flush certificate");
}
