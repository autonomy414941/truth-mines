// The finite domain of the check. Neither the rankings nor the list of
// required tests comes from the stream. See README.md for the reduction.
#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
#include <vector>

namespace five {

using std::array;
using std::vector;
using Tuple = array<int, 5>;
constexpr int orders = 120;
constexpr int scale = 1 << 19;
constexpr int max_rows = 64;
constexpr int max_vertices = 16384;
constexpr int max_splits = 40000;

inline void require(bool test, const char* message) {
    if (!test) {
        std::fprintf(stderr, "%s\n", message);
        std::exit(1);
    }
}

inline Tuple difference(int i, int j) {
    Tuple e{};
    ++e[i];
    --e[j];
    return e;
}

inline Tuple subtract(Tuple a, const Tuple& b) {
    for (int k = 0; k < 5; ++k) a[k] -= b[k];
    return a;
}

// The signed minors of three equations in the four coordinates other
// than 'zero'. Each coefficient has absolute value at most two.
inline Tuple cofactors(int zero, const Tuple& a, const Tuple& b, const Tuple& c) {
    Tuple result{};
    int sign = 1;
    for (int l = 0; l < 5; ++l) {
        if (l == zero) continue;
        int other[3], n = 0;
        for (int s = 0; s < 5; ++s)
            if (s != zero && s != l) other[n++] = s;
        const auto [i, j, k] = other;
        result[l] = sign * (a[i] * (b[j]*c[k] - b[k]*c[j]) +
                            a[j] * (b[k]*c[i] - b[i]*c[k]) +
                            a[k] * (b[i]*c[j] - b[j]*c[i]));
        sign = -sign;
    }
    return result;
}

template<class F>
void triples(const vector<Tuple>& eq, F visit) {
    for (int i = 0; i < int(eq.size()); ++i)
        for (int j = 0; j < i; ++j)
            for (int k = 0; k < j; ++k) visit(i, j, k);
}

// Sort the unknown coordinates first. The zero form permits equal
// coordinates. Every positive maximal drop uses a form with i > j.
inline std::set<Tuple> candidates() {
    vector<Tuple> drops{Tuple{}}, eq;
    for (int i = 1; i < 5; ++i)
        for (int j = 0; j < i; ++j)
            drops.push_back(difference(i, j));
    for (int i = 0; i < int(drops.size()); ++i)
        for (int j = 0; j < i; ++j)
            eq.push_back(subtract(drops[i], drops[j]));
    std::set<Tuple> rays;
    triples(eq, [&](int i, int j, int k) {
        Tuple x = cofactors(0, eq[i], eq[j], eq[k]);
        if (x[1] == 0) return;
        int g = 0;
        for (int u : x) g = std::gcd(g, u);
        if (x[1] < 0) g = -g;
        for (int& u : x) u /= g;
        if (std::is_sorted(x.begin(), x.end())) rays.insert(x);
    });
    return rays;
}

using Rankings = array<Tuple, orders>;
struct Row {
    Tuple x;
    int zero;
    bool single;
    array<Tuple, orders> low;
    array<int, orders> drop;
    array<unsigned, orders> mask{};
    vector<unsigned char> full;

    // Include all coordinate ties permanently. Modulo them, tied
    // drops may use the first representative of each value.
    Row(Tuple values, const Rankings& order) : x(values) {
        zero = int(std::find(x.begin(), x.end(), 0) - x.begin());
        single = *std::max_element(x.begin(), x.end()) == 1;
        vector<Tuple> eq;
        Tuple rep;
        for (int i = 0; i < 5; ++i) {
            rep[i] = int(std::find(x.begin(), x.end(), x[i]) - x.begin());
            if (rep[i] != i) eq.push_back(difference(i, rep[i]));
        }
        unsigned permanent = (1u << eq.size()) - 1;
        for (int v = 0; v < orders; ++v) {
            const Tuple& p = order[v];
            int best = x[p[4]];
            drop[v] = 0;
            for (int j = 4; j >= 0; --j) {
                int i = p[j];
                low[v][i] = best = std::min(best, x[i]);
                drop[v] = std::max(drop[v], x[i] - best);
            }
            if (drop[v] == 0) continue;
            std::set<Tuple> maxima;
            for (int j = 0; j < 5; ++j) {
                for (int k = j + 1; k < 5; ++k) {
                    int a = p[j], b = p[k];
                    if (x[a] - x[b] == drop[v])
                        maxima.insert(difference(rep[a], rep[b]));
                }
            }
            require(!maxima.empty(), "missing maximal drop");
            for (const Tuple& d : maxima) {
                if (d == *maxima.begin()) continue;
                Tuple tie = subtract(d, *maxima.begin());
                auto at = std::find(eq.begin(), eq.end(), tie);
                int bit = int(at - eq.begin());
                if (at == eq.end()) eq.push_back(tie);
                require(bit < 16, "tie mask overflow");
                mask[v] |= 1u << bit;
            }
        }
        // A nonzero cofactor is equivalent to rank three. The tested
        // vector itself is a nonzero solution, so this is full rank
        // modulo rescaling. Close the set of spanning masks upwards.
        full.resize(1u << eq.size());
        triples(eq, [&](int i, int j, int k) {
            if (cofactors(zero, eq[i], eq[j], eq[k]) != Tuple{})
                full[((1u << i) | (1u << j) | (1u << k)) & ~permanent] = 1;
        });
        for (unsigned m = 1; m < full.size(); ++m)
            for (unsigned bit = 1; bit <= m; bit <<= 1)
                if (m & bit) full[m] |= full[m ^ bit];
    }

    bool needed(const Tuple& s) const {
        return full[mask[s[0]] | mask[s[1]] | mask[s[2]] | mask[s[3]] | mask[s[4]]];
    }
};

struct Catalogue {
    Rankings order, position;
    int relative[orders][orders];
    vector<Row> rows;

    int index(const Tuple& p) const {
        auto it = std::lower_bound(order.begin(), order.end(), p);
        require(it != order.end() && *it == p, "unknown ranking");
        return int(it - order.begin());
    }

    Catalogue() {
        Tuple p{0, 1, 2, 3, 4};
        int n = 0;
        do {
            order[n] = p;
            for (int j = 0; j < 5; ++j) position[n][p[j]] = j;
            ++n;
        } while (std::next_permutation(p.begin(), p.end()));
        require(n == orders, "ranking count");
        for (int a = 0; a < orders; ++a) {
            for (int b = 0; b < orders; ++b) {
                for (int j = 0; j < 5; ++j) p[j] = position[a][order[b][j]];
                relative[a][b] = index(p);
            }
        }
        for (Tuple x : candidates()) {
            // Even the union of all ballots cannot force this shape.
            if (!Row(x, order).full.back()) continue;
            require(x.back() <= 4, "payoff bound");
            do {
                rows.emplace_back(x, order);
            } while (std::next_permutation(x.begin(), x.end()));
        }
        require(rows.size() == 295, "unexpected row count");
        // This example needs both equal-level and maximal-drop ties.
        Tuple s{index({1,0,2,3,4}), index({4,3,2,0,1}), index({2,0,3,4,1}),
                index({4,0,1,2,3}), index({4,0,1,2,3})};
        require(std::any_of(rows.begin(), rows.end(), [&](const Row& row) {
            return row.x == Tuple{0,1,1,2,2} && row.needed(s);
        }), "equal-level regression");
    }

    bool canonical(const Tuple& s) const {
        // Order 0 is the identity. Every pair must also occur reversed.
        for (int i = 0; i < 5; ++i) {
            for (int j = i + 1; j < 5; ++j) {
                bool reversed = false;
                for (int v : s)
                    if (position[v][j] < position[v][i]) reversed = true;
                if (!reversed) return false;
            }
        }
        // The only relabelings keeping 0 in the support come from
        // making one of the five rankings the identity.
        for (int i = 1; i < 5; ++i) {
            Tuple t;
            for (int j = 0; j < 5; ++j) t[j] = relative[s[i]][s[j]];
            std::sort(t.begin(), t.end());
            if (t < s) return false;
        }
        return true;
    }

    template<class F>
    void enumerate(F visit) const {
        Tuple s{};
        for (s[1] = 1; s[1] < orders - 3; ++s[1])
            for (s[2] = s[1]+1; s[2] < orders - 2; ++s[2])
                for (s[3] = s[2]+1; s[3] < orders - 1; ++s[3])
                    for (s[4] = s[3]+1; s[4] < orders; ++s[4])
                        if (canonical(s)) visit(s);
    }
};

struct Tests {
    int count = 0;
    array<const Row*, max_rows> test;
    Tests(const Catalogue& cat, const Tuple& s, int omitted) {
        for (const Row& row : cat.rows) {
            if (row.single && row.zero == omitted) continue;
            if (!row.needed(s)) continue;
            require(count < max_rows, "test count overflow");
            test[count++] = &row;
        }
    }
};

}  // namespace five
