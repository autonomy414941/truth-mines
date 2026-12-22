// Integer verifier for the group-score distortion bound.
// See Verification.md for the identities checked in each pass.
// Build with -fsanitize=undefined -fno-sanitize-recover=all.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using i64 = std::int64_t;
using wide = __int128;
using namespace std;
constexpr int n = 60, refinement = 4, N = n * refinement;
constexpr i64 V = 10000000000LL, B = V * n, U = B * refinement;
struct Row {
    i64 a, w, t, x;
};
struct Mult {
    i64 d, c, t, delta;
};

std::array<Row, n + 1> data0;
std::array<Mult, N + 1> coef;
std::array<i64, N + 1> A, W, T, X, Tau, E, H, Q, J;
i64 L, D, m;
void require(bool ok, const char *why) {
    if (!ok)
        throw std::runtime_error(why);
}
i64 load(std::istream &in, i64 cap) {
    i64 v;
    require(bool(in >> v) && v >= -cap && v <= cap, "invalid integer");
    return v;
}
// Rank data on n intervals use denominator B. Refine them linearly to N
// intervals (denominator U) for the scalar and small-group inequalities.
// Q, J and the derived h use denominator 2*N*U. Multipliers use V.
void readScore(std::istream &in) {
    L = refinement * load(in, B);
    D = load(in, V);
    require(2 * L > U && 5 * L < 3 * U && D >= 0 && 50 * D <= 7 * V, "constants");
    require(wide(1000000000000LL) * L <= wide(562187113365LL) * U, "lambda too large");
    for (auto &b : data0) {
        b.a = load(in, B);
        b.w = load(in, B);
        b.t = load(in, B);
        b.x = load(in, 12 * B);
    }
    for (int i = 0; i <= N; i++) {
        const int j = std::min(n - 1, i / refinement), s = i - refinement * j;
        auto lift = [&](i64 Row::*p) {
            return (refinement - s) * (data0[j].*p) + s * (data0[j + 1].*p);
        };
        A[i] = lift(&Row::a);
        W[i] = lift(&Row::w);
        T[i] = lift(&Row::t);
        X[i] = lift(&Row::x);
        Tau[i] = i * V + W[i] - L;
        E[i] = i <= N / 2 ? A[i] - Tau[i] : 0;
        H[i] = std::max<i64>(0, A[i]);
        if (i) {
            Q[i] = Q[i - 1] + X[i - 1] + X[i];
            J[i] = J[i - 1] - A[i - 1] - A[i];
        }
    }
    require(Q[N] % (2 * N) == 0, "mean");
    m = Q[N] / (2 * N);
    require(A[0] == -L && W[0] == 0 && T[0] == 0 && A[N] == U && W[N] == L && E[N / 2] == 0 &&
                A[N / 2] < 0 && T[N] == L - m,
            "endpoints");
    require(5 * X[N] >= 52 * U, "outside charge");
    for (int i = 0; i <= N; i++) {
        require(A[i] >= Tau[i] && E[i] >= 0 && wide(V) * E[i] <= wide(D) * std::max<i64>(0, -A[i]),
                "activation");
        if (i) {
            i64 d = A[i] - A[i - 1], e = E[i] - E[i - 1];
            require(d >= 0 && W[i] >= W[i - 1] && T[i] >= T[i - 1] && X[i] >= X[i - 1],
                    "monotonicity");
            require(5 * (X[i] - X[i - 1]) <= 52 * d, "slope");
            require(50 * e >= -7 * d && 4 * e <= d, "adjustment slopes");
        }
        if (i <= N / 5)
            require(5 * (2 * N * (A[i] + L) - Q[i]) <= 52 * J[i], "prefix");
        i64 k = load(in, 4 * V), c = load(in, 2 * V), t = load(in, 5 * V), d = V + k + c;
        require(d > 0 && c >= 0 && t >= -d && t <= d && 50 * c + 7 * t >= 0 && 4 * c >= t,
                "multipliers");
        if (i > 0 && A[i] >= 0)
            require(t >= 0 && coef[i - 1].t >= 0, "sign");
        coef[i] = {d, c, t, d - t};
    }
    in >> std::ws;
    require(in.eof(), "trailing data");
}
// Symmetric quadratic polar values for arguments in the same interval.
// Q(i/N + u/N) has middle Bernstein coefficient Q[i] + X[i].
i64 qmix(int a, int b) {
    int i = std::min(a, b);
    return Q[i] + (a == b ? 0 : X[i]);
}
wide one(int b, int q) {
    Mult a = coef[b];
    return (wide(a.c) * A[q] - wide(a.t) * E[q] - wide(a.d) * Tau[q]) * V -
           wide(D) * a.delta * H[q];
}
wide two(int b, int q, int z) {
    Mult a = coef[b];
    return wide(a.c) * A[z] - wide(a.t) * E[z] - wide(a.d) * (q * V + W[q] - W[z]);
}
// Test pairs of grid points in a common cell, including repetitions.
// z = -1 denotes the two-variable estimate.
void scalar() {
    long long cnt = 0;
    for (int b = 0; b <= N; b++)
        for (int q = 0; q <= b; q++)
            for (int z = -1; z <= N; z = (z == -1 ? b : z + 1)) {
                int y = q + (z < 0 ? N : z) - b;
                for (int d = b; d <= std::min(N, b + 1); d++)
                    for (int l = std::max(0, q - 1); l <= std::min(q + 1, d); l++) {
                        int lo = z < 0 ? -1 : std::max(d, z - 1),
                            hi = z < 0 ? -1 : std::min(N, z + 1);
                        for (int g = lo; g <= hi; g++) {
                            int r = l + (g < 0 ? N : g) - d;
                            if (std::abs(y - r) > 1)
                                continue;
                            i64 a = N * (A[q] + A[l]) + qmix(y, r) - qmix(q, l);
                            wide v;
                            if (z < 0)
                                v = wide(a) * V * V + N * (one(b, l) + one(d, q));
                            else {
                                a += N * (2 * L - T[z] - T[g]) - qmix(z, g);
                                v = wide(a) * V + N * (two(b, l, g) + two(d, q, z));
                            }
                            require(v >= 0, "metric estimates failed");
                            ++cnt;
                        }
                    }
            }
    cout << cnt << " scalar coefficients\n";
}
struct Point {
    int s, q, z, y;
};
bool adjacent(const Point &a, const Point &b) {
    return std::abs(a.s - b.s) <= 1 && std::abs(a.q - b.q) <= 1 && std::abs(a.z - b.z) <= 1 &&
           std::abs(a.y - b.y) <= 1;
}
i64 jmix(int a, int b) {
    int i = std::min(a, b);
    return J[i] - (a == b ? 0 : A[i]);
}
// Polar values of packed group score and integral of A, respectively.
struct Mix {
    i64 F, I;
    Mix(const Point &a, const Point &b) {
        F = N * (A[a.q] + A[b.q] + 2 * L - T[a.z] - T[b.z]) - qmix(a.q, b.q) + qmix(a.y, b.y) -
            qmix(a.z, b.z);
        I = jmix(a.q, b.q) - jmix(a.y, b.y) + jmix(a.z, b.z) - J[N];
    }
    wide excess(int s) const { return wide(100 * s) * F - wide(100 * N + 891 * s) * I; }
};
i64 denom(int s) {
    return 100 * N + 891 * s;
}
using Fees = array<i64, N / 4 + 1>;
// Bound small groups using the symmetric cubic polar form. Order each
// triple lexicographically. mx[s][k] tracks the largest numerator over
// triples with minimum size s/N and k sizes equal to (s+1)/N.
Fees small() {
    long long cnt = 0, nn = 0;

    std::array<std::array<wide, 3>, N / 4 + 1> mx;
    for (auto &row : mx)
        for (auto &x : row)
            x = -(wide(1) << 100);
    for (int s = 0; s <= N / 4; s++)
        for (int q = 0; q <= N - s; q++)
            for (int z = N - s; z <= N; z++) {
                Point a{s, q, z, q + z + s - N};
                Point near[18];
                int count = 0;
                for (int s2 = s; s2 <= std::min(s + 1, N / 4); s2++)
                    for (int q2 = std::max(0, q - 1); q2 <= std::min(q + 1, N - s2); q2++)
                        for (int z2 = std::max(N - s2, z - 1); z2 <= std::min(N, z + 1); z2++) {
                            Point b{s2, q2, z2, q2 + z2 + s2 - N};
                            if (s2 == s && (q2 < q || (q2 == q && z2 < z)))
                                continue;
                            if (adjacent(a, b))
                                near[count++] = b;
                        }
                for (int i = 0; i < count; i++) {
                    auto b = near[i];
                    Mix ab(a, b);
                    for (int j = i; j < count; j++) {
                        auto c = near[j];
                        if (!adjacent(b, c))
                            continue;
                        int k = b.s + c.s - 2 * s;
                        wide v = ab.excess(c.s) + Mix(a, c).excess(b.s) + Mix(b, c).excess(a.s);
                        if (a.z == N && b.z == N && c.z == N) {
                            nn++;
                            require(v <= 0, "nonleader excess");
                        }
                        mx[s][k] = std::max(mx[s][k], v);
                        cnt++;
                    }
                }
            }
    cout << cnt << " small-group triples including " << nn << " nonleader triples\n";
    // Pick the least nondecreasing upper endpoint allowed by the triples
    // using only this and the previous node. Check the inequalities directly.
    Fees h{};
    for (int i = 0; i <= N / 4; i++) {
        wide value = (max<wide>(0, mx[i][0]) + 3 * denom(i) - 1) / (3 * denom(i));
        if (i)
            value = max<wide>(value, h[i - 1]);
        for (int j = 1; j <= 2 && i > 0; j++) {
            wide left = (3 - j) * ((2 - j) * denom(i - 1) + j * denom(i));
            wide right = j * ((3 - j) * denom(i - 1) + (j - 1) * denom(i));
            wide req = 2 * mx[i - 1][j] - left * h[i - 1];
            if (req > right * value)
                value = (req + right - 1) / right;
            require(right * value >= req, "mixed fee coefficient");
        }
        require(value >= 0 && value <= 2 * N * U && 3 * denom(i) * value >= mx[i][0],
                "fee coefficient");
        h[i] = static_cast<i64>(value);
    }
    require(h[0] == 0 && 52 * h.back() <= 5 * (2 * N) * (L - m), "fee for large-group complement");
    return h;
}
using Tri = array<int, 3>;
using Table = vector<wide>;
constexpr i64 Pscale = 100000000000LL;
constexpr wide none = -(wide(1) << 120);

wide absw(wide a) {
    return a > 0 ? a : -a;
}

// Majorize each concave piece by chord plus its maximal possible error.
// Obtain a concave array by majorizing the resulting endpoint heights.
Table cover(Table f, const Table &derivative) {
    int r = (int)f.size() - 1;
    Table y = f;
    for (int i = 1; i <= r; i++) {
        wide d = derivative[i - 1] - derivative[i];
        require(d >= 0, "wrong derivative order");
        y[i - 1] = max(y[i - 1], f[i - 1] + d);
        y[i] = max(y[i], f[i] + d);
    }
    vector<int> hull;
    for (int i = 0; i <= r; i++) {
        while (hull.size() >= 2) {
            int l = hull[hull.size() - 2], m = hull.back();
            if ((y[m] - y[l]) * (i - m) > (y[i] - y[m]) * (m - l))
                break;
            hull.pop_back();
        }
        hull.push_back(i);
    }
    // Interpolate the upper hull. The tiny concave integer correction
    // absorbs rounding. Only domination and discrete concavity are needed.
    Table a = y;
    for (size_t j = 1; j < hull.size(); j++) {
        int l = hull[j - 1], h = hull[j];
        for (int i = l + 1; i < h; i++)
            a[i] = (y[l] * (h - i) + y[h] * (i - l)) / (h - l);
    }
    for (int i = 0; i <= r; i++) {
        a[i] += i * (r - i) + 1;
        require(a[i] >= y[i], "lost upper bound");
    }
    for (int i = 1; i < r; i++)
        require(2 * a[i] >= a[i - 1] + a[i + 1], "cover not concave");
    return a;
}
// Function values use unit = 8 r^2 V. Derivatives use r V, so a drop d
// in derivative units is exactly the required lift in function units.
struct Mesh {
    int r;
    wide unit, lambda;
    Table a, t, q, j, rhat, uhat, vhat, covA, covR, covLo, covHi;
    Mesh(int size) : r(size) {
        unit = wide(8) * r * r * V;
        lambda = unit * L / U;
        Table x(r + 1), f(r + 1), z(r + 1), b(r + 1), c(r + 1), d(r + 1), e(r + 1), y(r + 1);
        for (auto p : {&a, &t, &q, &j, &covA, &covR, &covLo, &covHi})
            p->resize(r + 1);
        for (int i = 0; i <= r; i++) {
            int s = r / n, k = min(n - 1, i / s), m = i - k * s;
            auto lin = [&](i64 Row::*p) { return (s - m) * (data0[k].*p) + m * (data0[k + 1].*p); };
            a[i] = lin(&Row::a) * wide(8 * r);
            t[i] = lin(&Row::t) * wide(8 * r);
            x[i] = lin(&Row::x);
            b[i] = -lin(&Row::a);
            if (i) {
                q[i] = q[i - 1] + 4 * (x[i - 1] + x[i]);
                j[i] = j[i - 1] + 4 * (b[i - 1] + b[i]);
            }
            c[i] = 52 * j[i] + 5 * q[i];
            d[i] = 52 * b[i] + 5 * x[i];
            e[i] = -q[i];
            y[i] = -x[i];
            f[i] = a[i] - q[i];
            z[i] = t[i] + q[i];
        }
        // Upper interpolants of -Q, J, 52J+5Q. The cov arrays bound the
        // range of the coefficient of a weight over the vertices of a cell.
        rhat = cover(e, y);
        uhat = cover(j, b);
        vhat = cover(c, d);
        auto diff = [&](const Table &v, int i) {
            return max(absw(v[i] - v[max(0, i - 1)]), absw(v[i] - v[min(i + 1, r)]));
        };
        for (int i = 0; i <= r; i++) {
            covA[i] = diff(f, i);
            covR[i] = diff(rhat, i);
            // Use the first slope at the left endpoint and the last
            // slope at the right endpoint, including when q=y or z=y.
            covLo[i] = covA[i] + max<wide>(0, rhat[max(1, i)] - rhat[max(0, i - 1)]);
            covHi[i] = diff(z, i) + max<wide>(0, rhat[min(i, r - 1)] - rhat[min(i + 1, r)]);
        }
    }
};
// Three affine weights on the unit cube. Each has a constant and a
// nonnegative pair of endpoint contributions for each coordinate.
struct Cert {
    i64 K;
    i64 x[3][7], range[3];
    void readWeights(istream &in) {
        for (int i = 0; i < 3; i++) {
            range[i] = 0;
            for (int j = 0; j < 7; j++) {
                x[i][j] = load(in, Pscale / 10);
                require(x[i][j] >= 0, "negative endpoint");
                if (j)
                    range[i] += x[i][j];
            }
        }
        K = load(in, Pscale / 10);
        require(K >= 0 && 52 * K <= 5 * Pscale, "charge exceeds inverse slope");
        for (int i = 0; i < 3; i++)
            require(x[i][0] + range[i] <= K, "weight exceeds charge");
    }
    i64 get(int i, int mask) const {
        i64 w = x[i][0];
        for (int j = 0; j < 3; j++)
            w += x[i][1 + 2 * j + (mask >> j & 1)];
        return w;
    }
};
// All scores below are in units 1/(20 Pscale * unit)
struct Check {
    const Mesh &m;
    int r;
    Table cc, ch, lead_q, lead_r, ans;
    array<Table, 3> other;
    explicit Check(const Mesh &g) : m(g), r(m.r) {
        for (auto p : {&cc, &ch, &lead_q, &lead_r, &ans, &other[0], &other[1], &other[2]})
            p->resize(r + 1);
    }
    // cc = C_K, ch = majorant of C_K. For ch use a nonnegative
    // combination of the covers for J and 52J+5Q.
    void setup(i64 K) {
        for (int i = 0; i <= r; i++) {
            cc[i] = 20 * (Pscale * m.j[i] + K * m.q[i]);
            ch[i] = 4 * ((5 * Pscale - 52 * K) * m.uhat[i] + K * m.vhat[i]);
        }
    }
    // For each residual length find the leftmost maximizing bottom rank.
    // Decreasing differences in (q,length) make that maximizer nonincreasing.
    // All maxima here are on a rectangle, including its boundary.
    void maximize(int a, int b, int lo, int hi, int prior, i64 coef) {
        if (a > b)
            return;
        int u = (a + b) / 2, opt = lo;
        wide best = none;
        for (int q = lo; q <= hi; q++) {
            wide w = lead_q[q] + coef * m.rhat[q + u] + ch[max(q, prior) + u];
            if (w > best) {
                best = w;
                opt = q;
            }
        }
        require(best > none, "empty maximization");
        ans[u] = best + lead_r[u];
        maximize(a, u - 1, opt, hi, prior, coef);
        maximize(u + 1, b, lo, opt, prior, coef);
    }
    // Slow audit of the optimization in optimized(). Evaluate (12) literally
    // using the corrected interpolation. For each distinct prefix use
    // exhaustive scans through q and all legal top lengths.
    wide direct(const Tri &s, const Cert &c, int mask, wide extra) {
        const wide charge = c.K, scale = Pscale;
        auto at = [&](int i, bool lead, int k, int prior) {
            const int z = r - s[i] + k;
            const wide w = c.get(i, mask);
            wide result = none;
            for (int q = 0; q <= r - s[i]; ++q) {
                int y = q + k, x = std::max(q, prior), t = x + k;
                wide g = w * (m.a[q] + m.lambda - m.t[z] - m.q[z]) + scale * (m.j[r] - m.j[z]) +
                         (charge - w) * (m.q[q] + m.rhat[y]) - scale * m.j[x] - charge * m.q[x];
                wide lift = (5 * scale - 52 * charge) * m.uhat[t] + charge * m.vhat[t];
                wide fee = lead ? m.covLo[q] + m.covHi[z] : m.covA[q] + m.covR[y];
                result = std::max(result, 20 * g + 4 * lift + 5 * c.range[i] * fee);
            }
            return result;
        };
        // Reuse a scan when the exact data (group, prefix, length,
        // possible leader) are identical, no pruning of q.
        array<Table, 3> memo;
        array<array<Table, 4>, 3> leadMemo;
        for (int i = 0; i < 3; i++) {
            memo[i].assign(r + 1, none);
            for (auto &tab : leadMemo[i])
                tab.assign(s[i] + 1, none);
        }
        wide score = none;
        for (int j = -1; j < 3; j++) {
            for (int top = 0; top <= (j < 0 ? 0 : s[j]); top++) {
                Tri perm = {0, 1, 2};
                do {
                    wide total = (j < 0 ? extra : 0);
                    int prior = 0, seen = 0;
                    for (int i : perm) {
                        int k = s[i] - (j == i ? top : 0);
                        if (j == i) {
                            int pre = (seen & (1 << ((i + 1) % 3)) ? 1 : 0) +
                                      (seen & (1 << ((i + 2) % 3)) ? 2 : 0);
                            wide &res = leadMemo[i][pre][k];
                            if (res == none)
                                res = at(i, true, k, prior);
                            total += res;
                        } else {
                            wide &res = memo[i][prior];
                            if (res == none)
                                res = at(i, false, k, prior);
                            total += res;
                        }
                        seen |= 1 << i;
                        prior += k;
                    }
                    score = std::max(score, total - 20 * scale * m.j[r]);
                } while (next_permutation(perm.begin(), perm.end()));
            }
        }
        return score;
    }
    wide optimized(const Tri &s, const Cert &c, int mask, wide extra) {
        // For each nonleader compute the maximum for every possible prefix
        // length p <= r-s[i]. Split the q range at p, since x=max(p,q).
        i64 W[3];
        for (int i = 0; i < 3; i++) {
            i64 w = W[i] = c.get(i, mask), D = c.range[i], u = c.K - w;
            int t = s[i], b = r - t;
            wide pref = none, suffix = none;
            for (int q = 0; q <= b; q++) {
                wide a = 20 * (w * m.a[q] + u * (m.q[q] + m.rhat[q + t])) +
                         5 * D * (m.covA[q] + m.covR[q + t]);
                pref = max(pref, a);
                wide rem = ch[q + t] - cc[q];
                other[i][q] = pref + rem;
                ans[q] = a + rem;
            }
            for (int q = b; q >= 0; q--) {
                suffix = max(suffix, ans[q]);
                other[i][q] = max(other[i][q], suffix);
            }
        }
        // No distinguished leader. The extra charge bounds a small leader.
        Tri perm = {0, 1, 2};
        wide best = none;
        do {
            int a = perm[0], b = perm[1], last = perm[2];
            best = max(best, other[a][0] + other[b][s[a]] + other[last][s[a] + s[b]] + extra);
        } while (next_permutation(perm.begin(), perm.end()));
        // Otherwise i leads. Try the four subsets before i, both orders
        // where applicable, and every residual length k of i.
        for (int i = 0; i < 3; i++) {
            int t = s[i], b = r - t;
            i64 w = W[i], D = c.range[i], u = c.K - w;
            for (int k = 0; k <= t; k++) {
                int z = b + k;
                lead_r[k] = 20 * (w * (m.lambda - m.t[z] - m.q[z]) + Pscale * (m.j[r] - m.j[z])) +
                            5 * D * m.covHi[z];
            }
            int j = (i + 1) % 3, l = (i + 2) % 3;
            for (int before = 0; before < 4; before++) {
                int p = (before & 1 ? s[j] : 0) + (before & 2 ? s[l] : 0);
                for (int q = 0; q <= b; q++)
                    lead_q[q] = 20 * (w * m.a[q] + u * m.q[q]) + 5 * D * m.covLo[q] - cc[max(q, p)];
                maximize(0, t, 0, b, p, 20 * u);
                for (int k = 0; k <= t; k++) {
                    wide v;
                    switch (before) {
                    case 0:
                        v = max(other[j][k] + other[l][k + s[j]], other[l][k] + other[j][k + s[l]]);
                        break;
                    case 1:
                        v = other[j][0] + other[l][s[j] + k];
                        break;
                    case 2:
                        v = other[l][0] + other[j][s[l] + k];
                        break;
                    default:
                        v = max(other[j][0] + other[l][s[j]], other[l][0] + other[j][s[l]]);
                    }
                    best = max(best, v + ans[k]);
                }
            }
        }
        return best - 20 * Pscale * m.j[r];
    }
    void corner(const Tri &s, const Cert &c, int mask, wide extra, bool audit) {
        wide best = optimized(s, c, mask, extra);
        if (audit)
            require(best == direct(s, c, mask, extra), "direct and fast maxima disagree");
        require(best < 0, "partition bound failed");
    }
    void tiedRanks() {
        // With all weights and K zero the expression for a fixed prefix
        // is constant in q up to the prefix. Include degenerate sizes.
        Cert c{};
        setup(0);
        for (Tri s : {Tri{0, 0, r}, Tri{0, r / 2, r / 2}, Tri{r / 3, r / 3, r / 3}}) {
            require(optimized(s, c, 0, 0) == direct(s, c, 0, 0), "tied-rank maxima disagree");
        }
    }
};
void boxes(istream &in, const Fees &h, bool exhaustive) {
    int audited = 0;
    vector<Tri> tasks;
    constexpr int limit = 4 * n / 5;
    for (int i = 0; i < limit; i++)
        for (int j = i; j < limit; j++)
            for (int k = j; k < limit && i + j + k <= n; k++)
                tasks.push_back({i, j, k});
    for (int r = n; r <= 1920 && !tasks.empty(); r *= 2) {
        Mesh mesh(r);
        Check run(mesh);
        if (r == n)
            run.tiedRanks();
        bool audit = (r == n || exhaustive);
        vector<Tri> more;
        int cnt = 0;
        // h at a grid point (clamped to [0,1/4]), scaled by 4*unit.
        auto h4 = [&](int a) -> wide {
            a = clamp(a, 0, r / 4);
            int f = r / n;
            if (f <= 4)
                return wide(f * f) * h[a * (4 / f)];
            int z = f / 4, j = a / z, d = a % z;
            return wide(f * f) * ((z - d) * h[j] + d * h[min(j + 1, N / 4)]) / z;
        };
        for (Tri a : tasks) {
            in >> ws;
            bool split = in.peek() == '-';
            if (split) {
                string token;
                in >> token;
                require(token == "-" && r < 1920, "illegal split");
            }
            Cert c;
            wide fee[2] = {h4(a[0]), h4(a[0] + 1)};
            if (!split) {
                c.readWeights(in);
                run.setup(c.K);
                // A shifted chord majorizes h(s[0]) throughout the box.
                // Alternatively use h at the largest possible remaining mass.
                wide delta = 0;
                for (int i = 1; i < N / r; i++) {
                    if (a[0] * (N / r) + i > N / 4)
                        break;
                    wide bend = wide(h[a[0] * (N / r) + i]) * (r / n) * (r / n) * (N / r) -
                                (N / r - i) * fee[0] - i * fee[1];
                    if (bend > 0)
                        delta = max(delta, (bend + N / r - 1) / (N / r));
                }
                fee[0] += delta;
                fee[1] += delta;
                wide maxfee = h4(r - a[0] - a[1] - a[2]);
                if (maxfee < fee[1])
                    fee[0] = fee[1] = maxfee;
            }
            // For a split, enumerate all sorted child cubes. For a terminal
            // cube, check even the unsorted corners, subject only to total mass.
            for (int mask = 0; mask < 8; mask++) {
                Tri z;
                for (int i = 0; i < 3; i++)
                    z[i] = (split ? 2 : 1) * a[i] + (mask >> i & 1);
                if (z[0] + z[1] + z[2] > (split ? 2 : 1) * r)
                    continue;
                if (split) {
                    if (z[0] <= z[1] && z[1] <= z[2])
                        more.push_back(z);
                } else {
                    run.corner(z, c, mask, 5 * Pscale * fee[mask & 1], audit);
                    if (audit)
                        audited++;
                    cnt++;
                }
            }
        }
        cout << "grid " << r << " boxes " << tasks.size() << " vertices " << cnt << " next "
             << more.size() << "\n";
        tasks = move(more);
    }
    cout << audited << " corners cross-checked by direct scans\n";
    require(tasks.empty(), "incomplete");
    in >> ws;
    require(in.eof(), "unused input");
}

int main(int argc, char **argv) {
    try {
        bool exhaustive = argc == 4 && string(argv[3]) == "--exhaustive";
        require(argc == 3 || exhaustive,
                "expected score and weight files and optional --exhaustive");
        ifstream score(argv[1]), weights(argv[2]);
        require(score && weights, "cannot open inputs");
        readScore(score);
        scalar();
        Fees fees = small();
        boxes(weights, fees, exhaustive);
        cout << "Verified group score for distortion <= 2.12437422673\n";
    } catch (const exception &e) {
        cerr << e.what() << "\n";
        return 1;
    }
}
