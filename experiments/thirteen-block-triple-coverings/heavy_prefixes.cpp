// At most seven heavy rows. See support-links.md for the proof.
#include "support_links.hpp"

namespace links {

struct Inequality {
    int mask, floor, rhs;
    int coefficient(int s) const { return size_of(mask & s) - floor; }
};

using System = vector<Inequality>;

// All coefficients are nonnegative for compatible rows. Subtract the
// mandatory unit from each heavy, leaving variables w_s - 1 > 0.
System inequalities(const Rows& heavy) {
    System a;
    for (int j = 0; j < 13; ++j) a.push_back({1 << j, 0, 11});
    a.push_back({universe, 6, 17});
    for (int s : heavy) {
        a.push_back({s, 3, 11 * size_of(s) - 63});
        for (int t : heavy)
            if (t < s && size_of(s & t) == 3) a.push_back({s & t, 1, 12});
    }
    for (auto& row : a)
        for (int s : heavy) row.rhs -= row.coefficient(s);
    return a;
}

// Interpret prices independently of the optimizer. The coefficient on s
// is a sum of label prices less one common deduction.
struct Bound {
    array<Int, 13> labels{};
    Int deduction = 0;
    Int total;
    Int scale;

    Bound(const System& a, const Rows& heavy, const Proposal& p) {
        scale = p.scale;
        total = scale * int(heavy.size());
        for (int i = 0; i < int(a.size()); ++i) {
            Int y = p.prices[i];
            if (!y) continue;
            total += y * a[i].rhs;
            deduction += y * a[i].floor;
            for (int j = 0; j < 13; ++j)
                if ((a[i].mask >> j) & 1) labels[j] += y;
        }
        for (int s : heavy) require(price(s) >= scale, "underpriced heavy");
    }

    Int price(int s) const {
        Int result = -deduction;
        for (; s; s &= s - 1) result += labels[countr_zero(unsigned(s))];
        return result;
    }
};

// A two-label intersection inside a light six-set would have to split
// every heavy row (one of the two labels present). In the absence of such
// a pair we can charge all mixed excess to the deficit of the light row.
int thirds(int t, const Rows& heavy) {
    if (size_of(t) != 6) return 3;
    int cap = 3;
    for (int s : heavy) cap -= size_of(t & s) - 3;
    if (cap == 3) return 3;
    for (int x = t; x; x &= x - 1) {
        for (int y = x & (x - 1); y; y &= y - 1) {
            int pair = (x & -x) | (y & -y);
            if (all_of(heavy.begin(), heavy.end(), [pair](int s) {
                return size_of(pair & s) == 1;
            })) return 3;
        }
    }
    return max(0, cap);
}

struct Light {
    int mask, cap;
    int charge() const { return 6 / cap; } // twice the reciprocal weight cap
};

int profiles = 0, splits = 0;

// Prove total mass < 21 for this pool, or split on presence of a light.
// included tracks the rows already assumed present on this branch.
void exclude(const Rows& heavy, const System& a, const vector<Light>& pool,
             const Rows& included) {
    int h = heavy.size(), m = a.size();
    vector<Light> active;
    while (true) {
        int n = active.size();
        // One count constraint and n individual caps, for proposals only.
        auto p = propose(m + 1 + n, h + n, [&](int i, int j) {
            if (i < m)
                return a[i].coefficient(j < h ? heavy[j] : active[j - h].mask);
            if (i == m) return j < h ? 0 : active[j - h].charge();
            return i - m - 1 == j - h ? 3 : 0;
        }, [&](int i) {
            if (i < m) return a[i].rhs;
            if (i == m) return 2 * (13 - h);
            return active[i - m - 1].cap;
        });

        check_signs(p, m + 1 + n);
        Bound b(a, heavy, p);
        Int count_price = p.prices[m];
        Int upper = 3 * (b.total + count_price * 2 * (13 - h));
        Int largest = 0;
        Light next{};
        // Check every possible light, including all omitted variables.
        // Price gaps are paid directly at the individual upper bound.
        for (Light t : pool) {
            Int gap = b.scale - b.price(t.mask) - count_price * t.charge();
            if (gap <= 0) continue;
            upper += t.cap * gap;
            if (gap > largest && none_of(active.begin(), active.end(),
                    [t](Light u) { return u.mask == t.mask; })) {
                largest = gap;
                next = t;
            }
        }
        if (upper < 63 * b.scale) return;
        if (largest) {
            active.push_back(next);
            continue;
        }

        // Try the six-set with the largest (cap, suggested weight, mask)
        // among positive basic lights. Both branches must be certified.
        tuple<int, Int, int> best{};
        for (int i = 0; i < n; ++i) {
            int s = active[i].mask;
            if (size_of(s) == 6 && p.weights[h + i] > 0 &&
                find(included.begin(), included.end(), s) == included.end())
                best = max(best, tuple(active[i].cap, p.weights[h + i], s));
        }
        int s = get<2>(best);
        require(s != 0, "could not exclude light pool");
        ++splits;
        Rows known = heavy;
        known.insert(known.end(), included.begin(), included.end());
        vector<Light> yes, no;
        for (Light t : pool) {
            if (t.mask != s) no.push_back(t);
            int pair = t.mask & s;
            if (size_of(pair) >= 2 && all_of(known.begin(), known.end(),
                    [pair](int u) { return pair & u; })) yes.push_back(t);
        }
        Rows more = included;
        more.push_back(s);
        exclude(heavy, a, yes, more);
        exclude(heavy, a, no, included);
        return;
    }
}

array<unordered_set<string>, 8> seen;
array<int, 8> prefixes{};

void visit(const Rows& heavy, int excess, bool exceptional) {
    int h = heavy.size();
    if (!seen[h].insert(key(heavy)).second) return;
    auto a = inequalities(heavy);
    // Each original RHS is positive. Equality after the shift is impossible
    // because some coefficient is then positive and all heavies exceed one.
    for (auto row : a) if (row.rhs <= 0) return;
    int m = a.size();
    auto p = propose(m, h, [&](int i, int j) { return a[i].coefficient(heavy[j]); },
                     [&](int i) { return a[i].rhs; });
    check_signs(p, m);
    Bound b(a, heavy, p);
    if (!excess) {
        // Take the regular rows in decreasing order of weight. Every
        // prefix has average at least 15/7, or 13/6 with an exception.
        if (exceptional ? 6 * b.total < 13 * h * b.scale
                        : 7 * b.total < 15 * h * b.scale) return;
        ++prefixes[h];
    }
    if (exceptional == (excess > 0) && b.total >= (8 + h) * b.scale) {
        ++profiles;
        vector<Light> pool;
        for (int t = 1; t <= universe; ++t) {
            if (size_of(t) < 6 || !compatible(heavy, t)) continue;
            int cap = thirds(t, heavy);
            if (cap) pool.push_back({t, cap});
        }
        exclude(heavy, a, pool, {});
    }
    if (h == 7) return;
    for (int d = size_of(heavy.back()); d <= 13; ++d) {
        if (!exceptional && d > 7) break;
        if (exceptional && h == 6 && d == 7) continue;
        int next_excess = excess + d - 7;
        if (d >= 8) {
            if (h + 1 + next_excess >= 9) continue;
            if (b.total < (2 * (h + 1) - 1 + excess + d - 8) * b.scale) continue;
        }
        for (int t : extensions(heavy, d)) {
            Rows more = heavy;
            more.push_back(t);
            visit(more, next_excess, exceptional);
        }
    }
}

void controls() {
    // Independent pair scan on all compatible six-sets of a sample family.
    Rows heavy{127, 911, 3505, 3794, 5988};
    array<int, 4> counts{};
    for (int t = 1; t <= universe; ++t) {
        if (size_of(t) != 6 || !compatible(heavy, t)) continue;
        int cap = 3;
        for (int s : heavy) cap -= size_of(t & s) - 3;
        for (int i = 0; i < 13; ++i)
            for (int j = 0; j < i; ++j) {
                if (!((t >> i) & (t >> j) & 1)) continue;
                bool split = true;
                for (int s : heavy) split &= ((s >> i) ^ (s >> j)) & 1;
                if (split) cap = 3;
            }
        require(thirds(t, heavy) == max(0, cap), "incorrect light cap");
        ++counts[max(0, cap)];
    }
    require(counts == array<int, 4>{125, 36, 33, 76}, "six-set pool changed");
    // The seven-set has weight at most 14/4 from its own inequality.
    auto a = inequalities({127});
    Proposal p{4, vector<Int>(a.size()), {}};
    p.prices.back() = 1;
    require(Bound(a, {127}, p).total == 14, "incorrect mandatory shift");
    p.scale = 5;
    bool rejected = false;
    try { Bound invalid(a, {127}, p); }
    catch (const runtime_error&) { rejected = true; }
    require(rejected, "accepted an underpriced heavy");
}

} // namespace links

int main(int argc, char** argv) {
    using namespace links;
    require(argc == 2 && (string(argv[1]) == "regular" || string(argv[1]) == "exceptional"),
            "specify regular or exceptional heavies");
    bool exceptional = string(argv[1]) == "exceptional";
    controls();
    visit({127}, 0, exceptional);
    for (int n = 1; n <= 7; ++n)
        cout << n << " regular: " << prefixes[n] << " surviving prefixes\n";
    cout << profiles << " heavy profiles excluded with " << splits << " light splits\n";
    auto expected = exceptional ? array{0, 1, 3, 13, 109, 544, 1454, 0}
                                : array{0, 1, 3, 13, 118, 692, 1862, 790};
    require(prefixes == expected && profiles == (exceptional ? 1927 : 920) &&
            splits == (exceptional ? 537 : 131), "enumeration totals changed");
}
