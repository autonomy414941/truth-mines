// Shared routines for the two finite exclusions in support-links.md.
// Each row is a nonempty 13-bit mask. Compile with signed overflow traps.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

namespace links {

using namespace std;
using Int = long long;
using Rows = vector<int>;
constexpr int universe = (1 << 13) - 1;
inline int size_of(int mask) { return popcount(unsigned(mask)); }

inline void require(bool test, const char* message) {
    if (!test) throw runtime_error(message);
}

// For a new heavy, or whenever all pair intersections must have size >= 3.
inline bool compatible(const Rows& rows, int s) {
    for (int t : rows) {
        if (s == t || size_of(s & t) < 3) return false;
        for (int u : rows)
            if (t < u && !(s & t & u)) return false;
    }
    return true;
}

// Fix the ordered rows, allowing permutations within each class of identical
// columns. In a class the selected positions may form an initial segment.
inline Rows extensions(const Rows& rows, int degree) {
    array<int, 13> columns{};
    for (int s : rows)
        for (int j = 0; j < 13; ++j)
            columns[j] = 2 * columns[j] + ((s >> j) & 1);
    array<int, 13> previous{};
    for (int j = 0; j < 13; ++j)
        for (int i = 0; i < j; ++i)
            if (columns[i] == columns[j]) previous[j] = 1 << i;

    Rows result;
    for (int s = 1; s <= universe; ++s) {
        if (size_of(s) != degree) continue;
        bool first = true;
        for (int m = s; m; m &= m - 1) {
            int p = previous[countr_zero(unsigned(m))];
            if (p && !(s & p)) { first = false; break; }
        }
        if (first && compatible(rows, s)) result.push_back(s);
    }
    return result;
}

// Key equality exhibits a row permutation and a permutation of all 13
// columns. Row intersection signatures just reduce the number of orders.
inline string key(const Rows& rows) {
    int n = rows.size();
    require(n <= 7, "column encoding out of range");
    vector<pair<array<int, 7>, int>> ranked;
    for (int s : rows) {
        array<int, 7> signature{};
        for (int i = 0; i < n; ++i) signature[i] = size_of(s & rows[i]);
        sort(signature.begin(), signature.end());
        ranked.emplace_back(signature, s);
    }
    sort(ranked.begin(), ranked.end());
    Rows order(n);
    iota(order.begin(), order.end(), 0);
    string best;
    auto visit = [&](auto& self, int i) -> void {
        if (i == n) {
            string columns(13, 0);
            for (int j = 0; j < 13; ++j)
                for (int k = 0; k < n; ++k)
                    if ((ranked[order[k]].second >> j) & 1) columns[j] |= 1 << k;
            sort(columns.begin(), columns.end());
            if (best.empty() || columns < best) best = columns;
            return;
        }
        int j = i + 1;
        while (j < n && ranked[i].first == ranked[j].first) ++j;
        do self(self, j);
        while (next_permutation(order.begin() + i, order.begin() + j));
    };
    visit(visit, 0);
    return best;
}

// Untrusted proposals for max sum(x) with x >= 0 and Ax <= b, b >= 0.
// The final row and column of the dictionary store costs and constants.
// Prices must independently pass the checks in the calling programs.
// Basic weights only suggest a row to split on.
struct Proposal {
    Int scale;
    vector<Int> prices, weights;
};

template<class Coefficient, class Bound>
Proposal propose(int m, int n, Coefficient coefficient, Bound bound) {
    Rows free(n), basic(m);
    iota(free.begin(), free.end(), 0);
    iota(basic.begin(), basic.end(), n);
    vector<Int> table((m + 1) * (n + 1));
    auto a = [&](int i, int j) -> Int& { return table[i * (n + 1) + j]; };
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) a(i,j) = coefficient(i,j);
        a(i,n) = bound(i);
    }
    for (int j = 0; j < n; ++j) a(m,j) = -1;
    Int d = 1;
    while (true) {
        int c = -1;
        for (int j = 0; j < n; ++j)
            if (a(m,j) < 0 && (c < 0 || free[j] < free[c])) c = j;
        if (c < 0) {
            Proposal p{d, vector<Int>(m), vector<Int>(n)};
            for (int j = 0; j < n; ++j)
                if (free[j] >= n) p.prices[free[j] - n] = a(m,j);
            for (int i = 0; i < m; ++i)
                if (basic[i] < n) p.weights[basic[i]] = a(i,n);
            return p;
        }
        int r = -1;
        for (int i = 0; i < m; ++i) {
            if (a(i,c) <= 0) continue;
            if (r < 0 || pair(a(i,n) * a(r,c), basic[i]) < pair(a(r,n) * a(i,c), basic[r]))
                r = i;
        }
        require(r >= 0, "unbounded dictionary");
        Int pivot = a(r,c);
        for (int i = 0; i <= m; ++i) {
            Int f = a(i,c);
            if (i == r || (!f && pivot == d)) continue;
            for (int j = 0; j <= n; ++j)
                a(i,j) = (pivot * a(i,j) - f * a(r,j)) / d;
            a(i,c) = -f;
        }
        a(r,c) = d;
        d = pivot;
        swap(basic[r], free[c]);
    }
}

inline void check_signs(const Proposal& p, int count) {
    require(p.scale > 0 && int(p.prices.size()) == count, "invalid price vector");
    for (Int y : p.prices) require(y >= 0, "negative price");
}

} // namespace links
