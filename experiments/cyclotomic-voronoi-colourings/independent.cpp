// Independent clean-room verifier (C++17, exact integer arithmetic).
//
// Subcommands
//   shell    DATA_DIR  : goal 1 (order-m.json: lambda_1, 2V membership, norm
//                        inequalities, interval coverage, HNF hitting)
//   radii              : goal 2 (radius bins [3,22] for every HNF, every part)
//   attain   DATA_DIR  : goal 3 (attainment.json: Voronoi facets, vertices,
//                        excluded-distance gap via separating directions)
//   controls DATA_DIR  : lightweight positive/negative controls
//
// Conventions
//   Q(x) is the symmetric Toeplitz Gram matrix with first row t(x).
//   G = D*Q with D = 2*den(x), so G is an integer matrix.
//   Certificate points are integers P representing P/10000.
//   A row-style HNF basis is upper triangular:
//     b1=(d1,a12,a13,a14) b2=(0,d2,a23,a24) b3=(0,0,d3,a34) b4=(0,0,0,d4)
//   with 0 <= a_ij < d_j.  Its index is d1*d2*d3*d4.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <mutex>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

using namespace std;
typedef long long i64;
typedef __int128 i128;
typedef unsigned long long u64;

[[noreturn]] static void die(const string& msg) {
    fprintf(stderr, "fatal: %s\n", msg.c_str());
    exit(2);
}

// ---------------------------------------------------------------- int128 ----
static i128 cmul(i128 a, i128 b) {
    i128 r;
    if (__builtin_mul_overflow(a, b, &r)) die("int128 overflow (mul)");
    return r;
}
static i128 cadd(i128 a, i128 b) {
    i128 r;
    if (__builtin_add_overflow(a, b, &r)) die("int128 overflow (add)");
    return r;
}
static i128 csub(i128 a, i128 b) {
    i128 r;
    if (__builtin_sub_overflow(a, b, &r)) die("int128 overflow (sub)");
    return r;
}
static i128 iabs(i128 a) { return a < 0 ? -a : a; }
static i128 gcd128(i128 a, i128 b) {
    a = iabs(a);
    b = iabs(b);
    while (b) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}
static string s128(i128 v) {
    if (v == 0) return "0";
    bool neg = v < 0;
    string s;
    while (v != 0) {
        int d = (int)(v % 10);
        if (d < 0) d = -d;
        s.push_back(char('0' + d));
        v /= 10;
    }
    if (neg) s.push_back('-');
    reverse(s.begin(), s.end());
    return s;
}
static i64 fdiv(i64 a, i64 b) {  // floor(a/b), b > 0
    i64 q = a / b;
    if ((a % b != 0) && (a < 0)) --q;
    return q;
}
static i64 cdiv(i64 a, i64 b) { return -fdiv(-a, b); }

// Exact rational with int128 parts, denominator > 0, reduced.
struct QQ {
    i128 n = 0, d = 1;
};
static QQ qq(i128 n, i128 d) {
    if (d == 0) die("zero denominator");
    if (d < 0) {
        n = -n;
        d = -d;
    }
    i128 g = gcd128(n, d);
    if (g > 1) {
        n /= g;
        d /= g;
    }
    return {n, d};
}
static QQ qsub(QQ a, QQ b) { return qq(csub(cmul(a.n, b.d), cmul(b.n, a.d)), cmul(a.d, b.d)); }
static QQ qmul(QQ a, QQ b) {
    i128 g1 = gcd128(a.n, b.d), g2 = gcd128(b.n, a.d);
    if (g1 == 0) g1 = 1;
    if (g2 == 0) g2 = 1;
    return qq(cmul(a.n / g1, b.n / g2), cmul(a.d / g2, b.d / g1));
}
static int qcmp(QQ a, QQ b) {
    i128 l = cmul(a.n, b.d), r = cmul(b.n, a.d);
    return l < r ? -1 : (l > r ? 1 : 0);
}
static long double qld(QQ a) { return (long double)a.n / (long double)a.d; }
static string qstr(QQ a) { return a.d == 1 ? s128(a.n) : s128(a.n) + "/" + s128(a.d); }

// ------------------------------------------------------------------ JSON ----
struct JV {
    enum T { NUL, INT, STR, ARR, OBJ } t = NUL;
    i64 i = 0;
    string s;
    vector<JV> a;          // array items, or object values
    vector<string> keys;   // object keys, parallel to `a`
    const JV& at(size_t k) const {
        if (t != ARR || k >= a.size()) die("json: bad array access");
        return a[k];
    }
    const JV& get(const string& key) const {
        if (t != OBJ) die("json: not an object");
        for (size_t k = 0; k < keys.size(); ++k)
            if (keys[k] == key) return a[k];
        die("json: missing key " + key);
    }
    i64 num() const {
        if (t != INT) die("json: expected integer");
        return i;
    }
    const string& str() const {
        if (t != STR) die("json: expected string");
        return s;
    }
};
struct JParser {
    const string& s;
    size_t p = 0;
    explicit JParser(const string& src) : s(src) {}
    void ws() {
        while (p < s.size() && (s[p] == ' ' || s[p] == '\n' || s[p] == '\r' || s[p] == '\t')) ++p;
    }
    JV value() {
        ws();
        if (p >= s.size()) die("json: unexpected end");
        char c = s[p];
        JV v;
        if (c == '[') {
            v.t = JV::ARR;
            ++p;
            ws();
            if (s[p] == ']') {
                ++p;
                return v;
            }
            for (;;) {
                v.a.push_back(value());
                ws();
                if (s[p] == ',') {
                    ++p;
                    continue;
                }
                if (s[p] == ']') {
                    ++p;
                    return v;
                }
                die("json: bad array");
            }
        }
        if (c == '{') {
            v.t = JV::OBJ;
            ++p;
            ws();
            if (s[p] == '}') {
                ++p;
                return v;
            }
            for (;;) {
                ws();
                JV k = value();
                if (k.t != JV::STR) die("json: object key must be string");
                ws();
                if (s[p] != ':') die("json: expected ':'");
                ++p;
                v.keys.push_back(k.s);
                v.a.push_back(value());
                ws();
                if (s[p] == ',') {
                    ++p;
                    continue;
                }
                if (s[p] == '}') {
                    ++p;
                    return v;
                }
                die("json: bad object");
            }
        }
        if (c == '"') {
            v.t = JV::STR;
            ++p;
            while (p < s.size() && s[p] != '"') {
                if (s[p] == '\\') die("json: escapes not supported");
                v.s.push_back(s[p++]);
            }
            if (p >= s.size()) die("json: unterminated string");
            ++p;
            return v;
        }
        if (c == '-' || (c >= '0' && c <= '9')) {
            v.t = JV::INT;
            bool neg = false;
            if (c == '-') {
                neg = true;
                ++p;
            }
            if (p >= s.size() || !(s[p] >= '0' && s[p] <= '9')) die("json: bad number");
            i64 x = 0;
            while (p < s.size() && s[p] >= '0' && s[p] <= '9') {
                if (x > (i64)1e15) die("json: integer too large");
                x = x * 10 + (s[p++] - '0');
            }
            if (p < s.size() && (s[p] == '.' || s[p] == 'e' || s[p] == 'E'))
                die("json: non-integer number not allowed");
            v.i = neg ? -x : x;
            return v;
        }
        die(string("json: unexpected character ") + c);
    }
};
static JV load_json(const string& path) {
    ifstream f(path);
    if (!f) die("cannot open " + path);
    stringstream ss;
    ss << f.rdbuf();
    string src = ss.str();
    JParser jp(src);
    JV v = jp.value();
    jp.ws();
    if (jp.p != src.size()) die("json: trailing data in " + path);
    return v;
}

// -------------------------------------------------------------- rational x ----
struct Rat {
    i64 n = 0, d = 1;
};
static Rat mkrat(i64 n, i64 d) {
    if (d == 0) die("zero denominator");
    if (d < 0) {
        n = -n;
        d = -d;
    }
    i64 g = std::gcd(n < 0 ? -n : n, d);
    if (g == 0) g = 1;
    return {n / g, d / g};
}
static Rat parse_rat(const string& s) {
    size_t k = s.find('/');
    try {
        if (k == string::npos) return mkrat(stoll(s), 1);
        return mkrat(stoll(s.substr(0, k)), stoll(s.substr(k + 1)));
    } catch (...) {
        die("bad rational '" + s + "'");
    }
}
static bool rlt(Rat a, Rat b) { return (i128)a.n * b.d < (i128)b.n * a.d; }
static bool req(Rat a, Rat b) { return a.n == b.n && a.d == b.d; }
static string rstr(Rat a) { return a.d == 1 ? to_string(a.n) : to_string(a.n) + "/" + to_string(a.d); }

// ------------------------------------------------------------------ Gram ----
struct Gram {
    int m = 0;
    Rat x;
    i64 D = 1;  // G = D * Q
    i64 G[4][4];
};
// First row t(x) of Q(x), as integers in units of 1/D with D = 2*den(x).
static Gram make_gram(int m, Rat x) {
    Gram g;
    g.m = m;
    g.x = x;
    g.D = 2 * x.d;
    const i64 X = 2 * x.n;  // x * D
    const i64 H = x.d;      // (1/2) * D
    i64 t[4];
    t[0] = g.D;
    t[1] = X;
    if (m == 5) {  // [1, x, -1/2-x, -1/2-x]
        t[2] = -H - X;
        t[3] = -H - X;
    } else if (m == 8) {  // [1, x, 0, -x]
        t[2] = 0;
        t[3] = -X;
    } else if (m == 12) {  // [1, x, 1/2, 0]
        t[2] = H;
        t[3] = 0;
    } else {
        die("unknown m");
    }
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) g.G[i][j] = t[i > j ? i - j : j - i];
    return g;
}
template <class A>
static i128 gquad(const Gram& g, const A& v) {
    i128 s = 0;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) s = cadd(s, cmul(cmul((i128)v[i], g.G[i][j]), (i128)v[j]));
    return s;
}
template <class A, class B>
static i128 gbil(const Gram& g, const A& a, const B& b) {
    i128 s = 0;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) s = cadd(s, cmul(cmul((i128)a[i], g.G[i][j]), (i128)b[j]));
    return s;
}
static i128 det3(const i128 a[3][3]) {
    return a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) -
           a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0]) +
           a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]);
}
static i128 det4(const i128 a[4][4]) {
    i128 s = 0;
    for (int c = 0; c < 4; ++c) {
        i128 m[3][3];
        for (int i = 1; i < 4; ++i)
            for (int j = 0, k = 0; j < 4; ++j)
                if (j != c) m[i - 1][k++] = a[i][j];
        i128 t = cmul(a[0][c], det3(m));
        s = (c % 2 == 0) ? cadd(s, t) : csub(s, t);
    }
    return s;
}
static i128 gram_det(const Gram& g) {
    i128 a[4][4];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) a[i][j] = g.G[i][j];
    return det4(a);
}
// det of G with row i and column i removed (= adj(G)_ii).
static i128 gram_adj_diag(const Gram& g, int i) {
    i128 m[3][3];
    for (int r = 0, rr = 0; r < 4; ++r) {
        if (r == i) continue;
        for (int c = 0, cc = 0; c < 4; ++c) {
            if (c == i) continue;
            m[rr][cc++] = g.G[r][c];
        }
        ++rr;
    }
    return det3(m);
}
// Sylvester: all leading principal minors positive.
static bool pos_def(const Gram& g) {
    for (int k = 1; k <= 4; ++k) {
        i128 a[4][4];
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) a[i][j] = (i < k && j < k) ? g.G[i][j] : (i == j ? 1 : 0);
        if (det4(a) <= 0) return false;
    }
    return true;
}
// Largest b >= 0 with b*b*den <= num (num >= 0, den > 0).
static i64 sq_bound(i128 num, i128 den) {
    if (num < 0) return -1;
    i128 q = num / den;
    i64 b = (i64)sqrtl((long double)q);
    while (b > 0 && cmul(cmul(b, b), den) > num) --b;
    while (cmul(cmul(b + 1, b + 1), den) <= num) ++b;
    return b;
}
// Box containing every s with Q[s] <= tn/td, via Cauchy-Schwarz with the
// inverse Gram matrix: s_i^2 <= Q[s] * (Q^-1)_ii, (Q^-1)_ii = D*adj(G)_ii/det(G).
static void box_for_norm(const Gram& g, i128 tn, i128 td, i64 b[4]) {
    i128 det = gram_det(g);
    if (det <= 0) die("Gram not positive definite");
    for (int i = 0; i < 4; ++i) b[i] = sq_bound(cmul(cmul(tn, g.D), gram_adj_diag(g, i)), cmul(td, det));
}
template <class F>
static void for_box(const i64 b[4], F&& f) {
    i64 s[4];
    for (s[0] = -b[0]; s[0] <= b[0]; ++s[0])
        for (s[1] = -b[1]; s[1] <= b[1]; ++s[1])
            for (s[2] = -b[2]; s[2] <= b[2]; ++s[2])
                for (s[3] = -b[3]; s[3] <= b[3]; ++s[3]) f((const i64*)s);
}
static bool is_zero(const i64* s) { return s[0] == 0 && s[1] == 0 && s[2] == 0 && s[3] == 0; }

// lambda_1(Q) == 1: positive definite and no nonzero s with G[s] < D.
static bool lambda1_is_one(const Gram& g, string* why) {
    if (!pos_def(g)) {
        if (why) *why = "not positive definite";
        return false;
    }
    i64 b[4];
    box_for_norm(g, 1, 1, b);
    bool ok = true;
    for_box(b, [&](const i64* s) {
        if (!ok || is_zero(s)) return;
        if (gquad(g, s) < g.D) {
            ok = false;
            if (why) *why = "short vector (" + to_string(s[0]) + "," + to_string(s[1]) + "," + to_string(s[2]) + "," + to_string(s[3]) + ")";
        }
    });
    return ok;
}

static const i64 SCALE = 10000;

// p = P/S lies in 2V  <=>  <p,s>_Q <= Q[s] for every lattice vector s.
// Only s with Q[s] < Q[p] can violate it (Cauchy-Schwarz), so the box for
// Q[s] <= Q[p] is exhaustive.  In integers: P^T G s <= S * G[s].
static bool in_2V(const Gram& g, const i64 P[4], i64 S, string* why) {
    i128 GP = gquad(g, P);  // = D * S^2 * Q[p]
    if (GP == 0) return true;
    i64 b[4];
    box_for_norm(g, GP, cmul(cmul(g.D, S), S), b);
    bool ok = true;
    for_box(b, [&](const i64* s) {
        if (!ok || is_zero(s)) return;
        if (gbil(g, P, s) > cmul(S, gquad(g, s))) {
            ok = false;
            if (why) *why = "violated by s=(" + to_string(s[0]) + "," + to_string(s[1]) + "," + to_string(s[2]) + "," + to_string(s[3]) + ")";
        }
    });
    return ok;
}

// ------------------------------------------------------------------- HNF ----
struct HNF {
    i64 d1, d2, d3, d4, a12, a13, a14, a23, a24, a34;
    i64 index() const { return d1 * d2 * d3 * d4; }
    void rows(i64 B[4][4]) const {
        i64 r[4][4] = {{d1, a12, a13, a14}, {0, d2, a23, a24}, {0, 0, d3, a34}, {0, 0, 0, d4}};
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) B[i][j] = r[i][j];
    }
    string str() const {
        char buf[256];
        snprintf(buf, sizeof buf, "[[%lld,%lld,%lld,%lld],[0,%lld,%lld,%lld],[0,0,%lld,%lld],[0,0,0,%lld]]", d1, a12, a13, a14, d2, a23,
                 a24, d3, a34, d4);
        return buf;
    }
};
// Every full-rank sublattice of Z^4 of index n, exactly once (row HNF).
template <class F>
static bool for_each_hnf(i64 n, F&& f) {
    for (i64 d1 = 1; d1 <= n; ++d1) {
        if (n % d1) continue;
        for (i64 d2 = 1; d2 <= n / d1; ++d2) {
            if ((n / d1) % d2) continue;
            for (i64 d3 = 1; d3 <= n / d1 / d2; ++d3) {
                if ((n / d1 / d2) % d3) continue;
                i64 d4 = n / d1 / d2 / d3;
                HNF h{d1, d2, d3, d4, 0, 0, 0, 0, 0, 0};
                for (h.a12 = 0; h.a12 < d2; ++h.a12)
                    for (h.a13 = 0; h.a13 < d3; ++h.a13)
                        for (h.a23 = 0; h.a23 < d3; ++h.a23)
                            for (h.a14 = 0; h.a14 < d4; ++h.a14)
                                for (h.a24 = 0; h.a24 < d4; ++h.a24)
                                    for (h.a34 = 0; h.a34 < d4; ++h.a34)
                                        if (!f(h)) return false;
            }
        }
    }
    return true;
}
// Number of index-n sublattices of Z^k by the divisor recursion
// a_k(n) = sum_{d | n} d^(k-1) a_{k-1}(n/d), a_1(n) = 1.  Independent of the loops above.
static i64 sublattice_count(int k, i64 n) {
    if (k == 1) return 1;
    i64 s = 0;
    for (i64 d = 1; d <= n; ++d)
        if (n % d == 0) {
            i64 p = 1;
            for (int e = 0; e < k - 1; ++e) p *= d;
            s += p * sublattice_count(k - 1, n / d);
        }
    return s;
}

// Mask table over the box [-R,R]^4.
struct Table {
    i64 R = 0, W = 1;
    vector<u64> m;
    void init(i64 r) {
        R = r;
        W = 2 * r + 1;
        m.assign((size_t)(W * W * W * W), 0);
    }
    size_t idx(i64 a, i64 b, i64 c, i64 d) const { return (size_t)((((a + R) * W + (b + R)) * W + (c + R)) * W + (d + R)); }
    u64& at(const i64* w) { return m[idx(w[0], w[1], w[2], w[3])]; }
    u64 get(const i64* w) const { return m[idx(w[0], w[1], w[2], w[3])]; }
};

// OR of masks over the nonzero vectors of L' inside the box, one of each +-w
// pair, generated directly from the triangular basis (w = c1 b1 + ... + c4 b4,
// first nonzero coefficient positive).  Stops early once `need` is covered.
static u64 or_fast(const HNF& h, const Table& T, u64 need, bool early) {
    const i64 R = T.R, W = T.W;
    u64 acc = 0;
    for (i64 c1 = 0; c1 * h.d1 <= R; ++c1) {
        const i64 w1 = c1 * h.d1, b2 = c1 * h.a12;
        i64 lo2 = cdiv(-R - b2, h.d2), hi2 = fdiv(R - b2, h.d2);
        if (c1 == 0 && lo2 < 0) lo2 = 0;
        for (i64 c2 = lo2; c2 <= hi2; ++c2) {
            const i64 w2 = b2 + c2 * h.d2, b3 = c1 * h.a13 + c2 * h.a23;
            i64 lo3 = cdiv(-R - b3, h.d3), hi3 = fdiv(R - b3, h.d3);
            if (c1 == 0 && c2 == 0 && lo3 < 0) lo3 = 0;
            for (i64 c3 = lo3; c3 <= hi3; ++c3) {
                const i64 w3 = b3 + c3 * h.d3, b4 = c1 * h.a14 + c2 * h.a24 + c3 * h.a34;
                i64 lo4 = cdiv(-R - b4, h.d4), hi4 = fdiv(R - b4, h.d4);
                if (c1 == 0 && c2 == 0 && c3 == 0 && lo4 < 1) lo4 = 1;
                const u64* row = &T.m[(size_t)((((w1 + R) * W + (w2 + R)) * W + (w3 + R)) * W + R)];
                for (i64 c4 = lo4; c4 <= hi4; ++c4) acc |= row[b4 + c4 * h.d4];
                if (early && (acc & need) == need) return acc;
            }
        }
    }
    return acc;
}

// Independent membership test: w in L'  <=>  w * adj(B) == 0 (mod det B).
struct Member {
    i64 adj[4][4];
    i64 det;
};
static Member make_member(const i64 B[4][4]) {
    Member M;
    i128 a[4][4];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) a[i][j] = B[i][j];
    i128 det = det4(a);
    if (det == 0) die("singular basis");
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            i128 m[3][3];
            for (int r = 0, rr = 0; r < 4; ++r) {
                if (r == i) continue;
                for (int c = 0, cc = 0; c < 4; ++c) {
                    if (c == j) continue;
                    m[rr][cc++] = a[r][c];
                }
                ++rr;
            }
            i128 cof = ((i + j) % 2 ? -1 : 1) * det3(m);
            M.adj[j][i] = (i64)cof;  // adjugate = transposed cofactor matrix
        }
    if (det < 0) {
        det = -det;
        for (auto& r : M.adj)
            for (auto& v : r) v = -v;
    }
    M.det = (i64)det;
    for (int i = 0; i < 4; ++i)  // B * adj == det * I
        for (int k = 0; k < 4; ++k) {
            i128 s = 0;
            for (int j = 0; j < 4; ++j) s += (i128)B[i][j] * M.adj[j][k];
            if (s != (i == k ? M.det : 0)) die("adjugate check failed");
        }
    return M;
}
template <class A>
static bool is_member(const Member& M, const A& w) {
    for (int k = 0; k < 4; ++k) {
        i128 s = 0;
        for (int i = 0; i < 4; ++i) s += (i128)w[i] * M.adj[i][k];
        if (s % M.det) return false;
    }
    return true;
}
static u64 or_slow(const HNF& h, const Table& T) {
    i64 B[4][4];
    h.rows(B);
    Member M = make_member(B);
    u64 acc = 0;
    i64 b[4] = {T.R, T.R, T.R, T.R};
    for_box(b, [&](const i64* w) {
        if (!is_zero(w) && is_member(M, w)) acc |= T.get(w);
    });
    return acc;
}

// ------------------------------------------------------- radii (goal 2) ----
static const int NBINS = 38;
static const u64 FULL = (1ULL << NBINS) - 1;
enum class Rule { Full, Near4, Empty };

struct Family {
    int m;
    Rat a, b;  // domain
    i64 K;     // largest index covered
};
static const Family FAMILIES[3] = {{5, {-1, 4}, {0, 1}, 53}, {8, {0, 1}, {1, 2}, 48}, {12, {0, 1}, {1, 2}, 48}};
static const Family& family(int m) {
    for (auto& f : FAMILIES)
        if (f.m == m) return f;
    die("unknown m");
}
// Endpoint k (0..8) of the 8 equal closed parts of the domain.
static Rat part_point(const Family& f, int k) {
    // a + k*(b-a)/8
    i64 num = f.a.n * f.b.d * 8 + k * (f.b.n * f.a.d - f.a.n * f.b.d);
    return mkrat(num, f.a.d * f.b.d * 8);
}

// Bin i is [L,U] = [3+i/2, 3+(i+1)/2].  With G = D*Q:
//   Q[w] < 4                  <=>  G[w] < 4D
//   (U-1)^2 < j^2 Q[w] < (L+1)^2  <=>  D(5+i)^2 < 4 j^2 G[w] < D(8+i)^2
// Each condition must hold at both endpoints, with one j for both.
static u64 bin_mask(i64 g0, i64 D0, i64 g1, i64 D1, Rule rule) {
    if (rule == Rule::Empty) return 0;
    if (g0 < 4 * D0 && g1 < 4 * D1) return FULL;
    if (rule == Rule::Near4) return 0;
    u64 mask = 0;
    for (int i = 0; i < NBINS; ++i) {
        const i64 lo = (5 + i) * (5 + i), hi = (8 + i) * (8 + i);
        for (i64 j = 1;; ++j) {
            const i64 a0 = 4 * j * j * g0, a1 = 4 * j * j * g1;
            if (a0 >= D0 * hi || a1 >= D1 * hi) break;  // larger j only grow
            if (a0 > D0 * lo && a1 > D1 * lo) {
                mask |= 1ULL << i;
                break;
            }
        }
    }
    return mask;
}
static Table build_bits(const Gram& g0, const Gram& g1, i64 R, Rule rule) {
    Table T;
    T.init(R);
    i64 b[4] = {R, R, R, R};
    for_box(b, [&](const i64* w) {
        if (is_zero(w)) return;
        T.at(w) = bin_mask((i64)gquad(g0, w), g0.D, (i64)gquad(g1, w), g1.D, rule);
    });
    return T;
}
static string missing_bins(u64 acc) {
    string s;
    for (int i = 0; i < NBINS; ++i)
        if (!((acc >> i) & 1)) {
            char buf[64];
            snprintf(buf, sizeof buf, "%s[%g,%g]", s.empty() ? "" : " ", 3 + i / 2.0, 3.5 + i / 2.0);
            s += buf;
        }
    return s;
}

struct Sweep {
    u64 hnfs = 0, fails = 0;
    vector<pair<HNF, u64>> examples;  // first failures with their OR mask
};
static Sweep sweep(const Table& T, u64 need, i64 nlo, i64 nhi, size_t keep) {
    Sweep S;
    for (i64 n = nlo; n <= nhi; ++n)
        for_each_hnf(n, [&](const HNF& h) {
            ++S.hnfs;
            u64 acc = or_fast(h, T, need, true);
            if ((acc & need) != need) {
                ++S.fails;
                if (S.examples.size() < keep) S.examples.push_back({h, acc});
            }
            return true;
        });
    return S;
}

struct RadiiOpts {
    vector<int> ms{5, 8, 12};
    int part = -1;  // -1 = all 8
    i64 nlo = 0, nhi = 0;  // 0 = upper half (K/2, K]
    bool all_indices = false;
    i64 box = 6;
    Rule rule = Rule::Full;
    int threads = 1;
    string dump;
};

static int cmd_radii(const RadiiOpts& o) {
    struct Job {
        int m, part;
        string out;
        bool ok = false;
        u64 hnfs = 0, fails = 0;
    };
    vector<Job> jobs;
    for (int m : o.ms)
        for (int k = 0; k < 8; ++k)
            if (o.part < 0 || o.part == k) jobs.push_back({m, k, "", false, 0, 0});
    FILE* dump = nullptr;
    if (!o.dump.empty()) {
        dump = fopen(o.dump.c_str(), "w");
        if (!dump) die("cannot write " + o.dump);
    }
    mutex dump_mu, log_mu;
    atomic<size_t> next_job{0};
    auto worker = [&]() {
        for (;;) {
            size_t ji = next_job++;
            if (ji >= jobs.size()) return;
            Job& J = jobs[ji];
            auto t0 = chrono::steady_clock::now();
            const Family& F = family(J.m);
            Rat x0 = part_point(F, J.part), x1 = part_point(F, J.part + 1);
            Gram g0 = make_gram(J.m, x0), g1 = make_gram(J.m, x1);
            string w0, w1;
            bool l0 = lambda1_is_one(g0, &w0), l1 = lambda1_is_one(g1, &w1);
            Table T = build_bits(g0, g1, o.box, o.rule);
            if (dump) {
                lock_guard<mutex> lk(dump_mu);
                i64 b[4] = {o.box, o.box, o.box, o.box};
                for_box(b, [&](const i64* w) {
                    if (!is_zero(w))
                        fprintf(dump, "%d %d %s %s %lld %lld %lld %lld %llx\n", J.m, J.part, rstr(x0).c_str(), rstr(x1).c_str(), w[0], w[1],
                                w[2], w[3], T.get(w));
                });
            }
            i64 nlo = o.nlo, nhi = o.nhi;
            if (nhi == 0) {
                nhi = F.K;
                nlo = o.all_indices ? 1 : F.K / 2 + 1;
            }
            Sweep S = sweep(T, FULL, nlo, nhi, 5);
            double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            char buf[512];
            snprintf(buf, sizeof buf, "m=%d part=%d x=[%s,%s] lambda1=%s/%s index=%lld..%lld hnfs=%llu fails=%llu time=%.1fs\n", J.m, J.part,
                     rstr(x0).c_str(), rstr(x1).c_str(), l0 ? "1" : ("FAIL:" + w0).c_str(), l1 ? "1" : ("FAIL:" + w1).c_str(), nlo, nhi,
                     S.hnfs, S.fails, secs);
            J.out = buf;
            for (auto& e : S.examples) J.out += "  FAIL hnf=" + e.first.str() + " index=" + to_string(e.first.index()) + " missing:" + missing_bins(e.second) + "\n";
            J.ok = l0 && l1 && S.fails == 0;
            J.hnfs = S.hnfs;
            J.fails = S.fails;
            lock_guard<mutex> lk(log_mu);
            fprintf(stderr, "done %s", buf);
        }
    };
    vector<thread> th;
    for (int t = 0; t < max(1, o.threads); ++t) th.emplace_back(worker);
    for (auto& t : th) t.join();
    if (dump) fclose(dump);
    bool all = true;
    map<int, u64> per_m;
    for (auto& J : jobs) {
        fputs(J.out.c_str(), stdout);
        all = all && J.ok;
        per_m[J.m] += J.hnfs;
    }
    for (auto& kv : per_m) printf("m=%d total HNF checks=%llu\n", kv.first, kv.second);
    if (o.nhi == 0 && o.box == 6 && o.rule == Rule::Full) {
        for (int m : o.ms) {
            const Family& F = family(m);
            i64 expect = 0;
            for (i64 n = o.all_indices ? 1 : F.K / 2 + 1; n <= F.K; ++n) expect += sublattice_count(4, n);
            u64 parts = (o.part < 0) ? 8 : 1;
            bool c = per_m[m] == (u64)expect * parts;
            printf("m=%d HNF count per part=%lld (divisor formula) %s\n", m, expect, c ? "matches" : "MISMATCH");
            all = all && c;
        }
    }
    printf("RADII RESULT: %s\n", all ? "PASS" : "FAIL");
    return all ? 0 : 1;
}

// ------------------------------------------------------- shell (goal 1) ----
struct Row {
    i64 v[4], y[4];
};
struct Entry {
    Rat lo, hi;
    i64 z[4];
    vector<Row> rows;
};
static vector<Entry> load_order(const string& path) {
    JV J = load_json(path);
    if (J.t != JV::ARR) die("order file must be an array");
    vector<Entry> out;
    for (auto& e : J.a) {
        if (e.t != JV::ARR || e.a.size() != 4) die("entry must be [lo,hi,z,rows]");
        Entry E;
        E.lo = parse_rat(e.at(0).str());
        E.hi = parse_rat(e.at(1).str());
        const JV& z = e.at(2);
        if (z.a.size() != 4) die("z must have 4 entries");
        for (int i = 0; i < 4; ++i) E.z[i] = z.at(i).num();
        for (auto& r : e.at(3).a) {
            if (r.a.size() != 8) die("row must have 8 entries");
            Row R;
            for (int i = 0; i < 4; ++i) {
                R.v[i] = r.at(i).num();
                R.y[i] = r.at(4 + i).num();
            }
            E.rows.push_back(R);
        }
        out.push_back(E);
    }
    return out;
}

struct ShellOpts {
    i64 kmax = 0;  // 0 = use family K
    bool all_indices = false;
    bool quiet = false;
};
struct ShellReport {
    bool lambda_ok = true, z_ok = true, y_ok = true, norm_ok = true, v_ok = true, hit_ok = true;
    u64 hnfs = 0, misses = 0;
    vector<string> notes;
    bool ok() const { return lambda_ok && z_ok && y_ok && norm_ok && v_ok && hit_ok; }
};
static ShellReport check_entry(int m, const Entry& E, const ShellOpts& o) {
    ShellReport R;
    const Family& F = family(m);
    Gram g[2] = {make_gram(m, E.lo), make_gram(m, E.hi)};
    for (auto& gg : g) {
        string why;
        if (!lambda1_is_one(gg, &why)) {
            R.lambda_ok = false;
            R.notes.push_back("lambda1 at x=" + rstr(gg.x) + ": " + why);
        }
    }
    if (!R.lambda_ok) return R;
    i128 gz[2];
    for (int e = 0; e < 2; ++e) {
        string why;
        if (!in_2V(g[e], E.z, SCALE, &why)) {
            R.z_ok = false;
            R.notes.push_back("z not in 2V at x=" + rstr(g[e].x) + " " + why);
        }
        gz[e] = gquad(g[e], E.z);
    }
    i64 rmax = 1;
    for (size_t k = 0; k < E.rows.size(); ++k) {
        const Row& r = E.rows[k];
        if (is_zero(r.v)) {
            R.v_ok = false;
            R.notes.push_back("row " + to_string(k) + ": v = 0");
        }
        for (int i = 0; i < 4; ++i) rmax = max(rmax, r.v[i] < 0 ? -r.v[i] : r.v[i]);
        i64 diff[4];
        for (int i = 0; i < 4; ++i) diff[i] = SCALE * r.v[i] - r.y[i];
        for (int e = 0; e < 2; ++e) {
            string why;
            if (!in_2V(g[e], r.y, SCALE, &why)) {
                R.y_ok = false;
                if (R.notes.size() < 20) R.notes.push_back("row " + to_string(k) + ": y not in 2V at x=" + rstr(g[e].x) + " " + why);
            }
            if (!(gquad(g[e], diff) < gz[e])) {  // ||v-y||^2 < ||z||^2
                R.norm_ok = false;
                if (R.notes.size() < 20) R.notes.push_back("row " + to_string(k) + ": ||v-y||^2 >= ||z||^2 at x=" + rstr(g[e].x));
            }
        }
    }
    // Every sublattice of index <= K contains some listed v.
    Table T;
    T.init(rmax);
    for (auto& r : E.rows)
        if (!is_zero(r.v)) {
            T.at(r.v) = 1;
            i64 nv[4] = {-r.v[0], -r.v[1], -r.v[2], -r.v[3]};
            T.at(nv) = 1;
        }
    i64 K = o.kmax ? o.kmax : F.K;
    i64 nlo = o.all_indices ? 1 : K / 2 + 1;
    Sweep S = sweep(T, 1, nlo, K, 5);
    R.hnfs = S.hnfs;
    R.misses = S.fails;
    if (S.fails) {
        R.hit_ok = false;
        for (auto& ex : S.examples) R.notes.push_back("no v in HNF " + ex.first.str() + " index " + to_string(ex.first.index()));
    }
    return R;
}
static int cmd_shell(const string& dir, const ShellOpts& o) {
    bool all = true;
    for (auto& F : FAMILIES) {
        vector<Entry> E = load_order(dir + "/order-" + to_string(F.m) + ".json");
        // Intervals must tile the domain in order.
        bool cover = !E.empty() && req(E.front().lo, F.a) && req(E.back().hi, F.b);
        for (size_t k = 0; k < E.size(); ++k) {
            cover = cover && rlt(E[k].lo, E[k].hi);
            if (k + 1 < E.size()) cover = cover && req(E[k].hi, E[k + 1].lo);
        }
        printf("m=%d entries=%zu domain=[%s,%s] coverage=%s\n", F.m, E.size(), rstr(F.a).c_str(), rstr(F.b).c_str(), cover ? "ok" : "FAIL");
        all = all && cover;
        for (size_t k = 0; k < E.size(); ++k) {
            ShellReport R = check_entry(F.m, E[k], o);
            i64 K = o.kmax ? o.kmax : F.K;
            printf("  [%s,%s] rows=%zu lambda1=%s z_in_2V=%s y_in_2V=%s norm_ineq=%s v_nonzero=%s hit(index %lld..%lld, %llu HNFs)=%s\n",
                   rstr(E[k].lo).c_str(), rstr(E[k].hi).c_str(), E[k].rows.size(), R.lambda_ok ? "ok" : "FAIL", R.z_ok ? "ok" : "FAIL",
                   R.y_ok ? "ok" : "FAIL", R.norm_ok ? "ok" : "FAIL", R.v_ok ? "ok" : "FAIL", o.all_indices ? 1LL : K / 2 + 1, K, R.hnfs,
                   R.hit_ok ? "ok" : ("FAIL(" + to_string(R.misses) + " missed)").c_str());
            for (auto& n : R.notes) printf("    %s\n", n.c_str());
            all = all && R.ok();
        }
    }
    if (o.kmax) printf("NOTE: hit check limited to K=%lld (control run, not the claimed K)\n", o.kmax);
    printf("SHELL RESULT: %s\n", all ? "PASS" : "FAIL");
    return all ? 0 : 1;
}

// --------------------------------------------------- attainment (goal 3) ----
typedef array<i64, 4> V4;
// Voronoi-relevant vectors: s is relevant iff +-s are the only shortest
// vectors of the coset s + 2Z^4.
static vector<V4> relevant_vectors(const Gram& g) {
    vector<V4> out;
    for (int c = 1; c < 16; ++c) {
        i64 cv[4] = {c & 1, (c >> 1) & 1, (c >> 2) & 1, (c >> 3) & 1};
        i128 bound = gquad(g, cv);
        i64 b[4];
        box_for_norm(g, bound, g.D, b);
        i128 best = -1;
        vector<V4> mins;
        for_box(b, [&](const i64* s) {
            for (int i = 0; i < 4; ++i)
                if (((s[i] % 2) + 2) % 2 != cv[i]) return;
            i128 q = gquad(g, s);
            if (q > bound) return;
            if (best < 0 || q < best) {
                best = q;
                mins.clear();
            }
            if (q == best) mins.push_back({s[0], s[1], s[2], s[3]});
        });
        if (mins.size() == 2) out.insert(out.end(), mins.begin(), mins.end());
    }
    sort(out.begin(), out.end());
    return out;
}
struct Vtx {
    i128 N[4];
    i128 den;  // vertex = N/den, den > 0, gcd-reduced
    bool operator<(const Vtx& o) const {
        for (int i = 0; i < 4; ++i)
            if (N[i] != o.N[i]) return N[i] < o.N[i];
        return den < o.den;
    }
};
// Vertices of 2V = {q : <q,f>_Q <= Q[f] for all facet vectors f}.
static vector<Vtx> vertices_2V(const Gram& g, const vector<V4>& F) {
    size_t n = F.size();
    vector<array<i128, 4>> A(n);
    vector<i128> b(n);
    for (size_t k = 0; k < n; ++k) {
        for (int j = 0; j < 4; ++j) {
            i128 s = 0;
            for (int i = 0; i < 4; ++i) s += (i128)F[k][i] * g.G[i][j];
            A[k][j] = s;  // (G f)_j, so <q,f>_Q = (A_k . q)/D
        }
        b[k] = gquad(g, F[k]);
    }
    set<Vtx> vs;
    for (size_t p = 0; p < n; ++p)
        for (size_t q = p + 1; q < n; ++q)
            for (size_t r = q + 1; r < n; ++r)
                for (size_t s = r + 1; s < n; ++s) {
                    size_t id[4] = {p, q, r, s};
                    i128 M[4][4];
                    for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j) M[i][j] = A[id[i]][j];
                    i128 det = det4(M);
                    if (det == 0) continue;
                    Vtx v;
                    for (int c = 0; c < 4; ++c) {  // Cramer
                        i128 Mc[4][4];
                        for (int i = 0; i < 4; ++i)
                            for (int j = 0; j < 4; ++j) Mc[i][j] = (j == c) ? b[id[i]] : M[i][j];
                        v.N[c] = det4(Mc);
                    }
                    v.den = det;
                    if (v.den < 0) {
                        v.den = -v.den;
                        for (auto& x : v.N) x = -x;
                    }
                    i128 gg = v.den;
                    for (auto x : v.N) gg = gcd128(gg, x);
                    for (auto& x : v.N) x /= gg;
                    v.den /= gg;
                    bool inside = true;
                    for (size_t k = 0; k < n && inside; ++k) {
                        i128 lhs = 0;
                        for (int j = 0; j < 4; ++j) lhs = cadd(lhs, cmul(A[k][j], v.N[j]));
                        if (lhs > cmul(b[k], v.den)) inside = false;
                    }
                    if (inside) vs.insert(v);
                }
    return vector<Vtx>(vs.begin(), vs.end());
}
// Exact rationals in Q-units.
static QQ q_norm_vtx(const Gram& g, const Vtx& v) {  // Q[v]
    return qq(gquad(g, v.N), cmul(cmul(g.D, v.den), v.den));
}
static QQ q_bil_vec_vtx(const Gram& g, const V4& u, const Vtx& v) {  // <u,v>_Q
    return qq(gbil(g, u, v.N), cmul(g.D, v.den));
}

struct AttainReport {
    bool ok = false;
    bool gap = false;  // every short w certified and the gap is nonempty
    vector<string> lines;
};
static AttainReport check_attain(int m, Rat x, const i64 B[4][4], const vector<V4>& facets, const map<V4, V4>& sep, bool use_sep) {
    AttainReport R;
    auto say = [&](const string& s) { R.lines.push_back(s); };
    Gram g = make_gram(m, x);
    string why;
    bool lam = lambda1_is_one(g, &why);
    say("lambda1=" + string(lam ? "1" : "FAIL " + why));
    // HNF shape and index.
    bool hnf = true;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            if (i > j && B[i][j] != 0) hnf = false;
            if (i == j && B[i][j] <= 0) hnf = false;
            if (i < j && (B[i][j] < 0 || B[i][j] >= B[j][j])) hnf = false;
        }
    i64 index = B[0][0] * B[1][1] * B[2][2] * B[3][3];
    say("basis HNF form=" + string(hnf ? "ok" : "FAIL") + " index=" + to_string(index) + " (K=" + to_string(family(m).K) + ")");
    vector<V4> rel = relevant_vectors(g);
    vector<V4> fs = facets;
    sort(fs.begin(), fs.end());
    bool feq = (fs == rel);
    say("Voronoi-relevant vectors computed=" + to_string(rel.size()) + " listed facets=" + to_string(fs.size()) + " equal=" + (feq ? "yes" : "NO"));
    vector<Vtx> vt = vertices_2V(g, rel);
    // diam(V) = max_{a in vert 2V} ||a|| (V symmetric); cross-check by pairs.
    QQ diam2 = qq(0, 1), pair2 = qq(0, 1);
    for (auto& a : vt)
        if (qcmp(q_norm_vtx(g, a), diam2) > 0) diam2 = q_norm_vtx(g, a);
    for (auto& a : vt)
        for (auto& c : vt) {
            Vtx d;
            d.den = cmul(a.den, c.den);
            for (int i = 0; i < 4; ++i) d.N[i] = csub(cmul(a.N[i], c.den), cmul(c.N[i], a.den));
            QQ q = q_norm_vtx(g, d);
            q = qmul(q, qq(1, 4));
            if (qcmp(q, pair2) > 0) pair2 = q;
        }
    say("vertices of 2V=" + to_string(vt.size()) + " diam(V)^2=" + qstr(diam2) + " (~" + to_string((double)sqrtl(qld(diam2))) +
        ") pairwise check " + (qcmp(diam2, pair2) == 0 ? "ok" : "MISMATCH"));
    Member M = make_member(B);
    for (auto& kv : sep)
        if (!is_member(M, kv.first)) say("separator vector not in L': (" + to_string(kv.first[0]) + "," + to_string(kv.first[1]) + "," + to_string(kv.first[2]) + "," + to_string(kv.first[3]) + ")");
    auto h2V = [&](const V4& u) {  // support function of 2V
        QQ best = q_bil_vec_vtx(g, u, vt[0]);
        for (auto& a : vt) {
            QQ t = q_bil_vec_vtx(g, u, a);
            if (qcmp(t, best) > 0) best = t;
        }
        return best;
    };
    // Lower bound on min_{q in w+2V} ||q|| from direction u:
    //   (<u,w> - h_2V(u)) / ||u||.  Returns its square when positive.
    auto lb2 = [&](const V4& u, const V4& w, bool* pos) {
        QQ t = qsub(qq(gbil(g, u, w), g.D), h2V(u));
        *pos = t.n > 0;
        return qmul(qmul(t, t), qq(g.D, gquad(g, u)));
    };
    // Test the explicit omitted distance r = 1001 diam(V)/1000.
    // For longer periods, ||w|| - diam(V) > r gives the strict bound.
    const QQ target2 = qmul(qq(1002001, 1000000), diam2);
    const QQ cutoff2 = qmul(qq(4004001, 1000000), diam2);
    i64 b[4];
    box_for_norm(g, cutoff2.n, cutoff2.d, b);
    QQ gap2;
    bool have_gap = false, all_cert = true;
    int n_w = 0, n_sep_used = 0, n_bad = 0;
    for_box(b, [&](const i64* s) {
        if (is_zero(s) || !is_member(M, s)) return;
        V4 w{s[0], s[1], s[2], s[3]};
        if (qcmp(qq(gquad(g, w), g.D), cutoff2) > 0) return;
        ++n_w;
        vector<pair<V4, bool>> cands{{w, false}};
        if (use_sep) {
            auto it = sep.find(w);
            if (it != sep.end()) cands.push_back({it->second, true});
            V4 nw{-w[0], -w[1], -w[2], -w[3]};
            it = sep.find(nw);
            if (it != sep.end()) cands.push_back({V4{-it->second[0], -it->second[1], -it->second[2], -it->second[3]}, true});
        }
        bool cert = false, by_sep = false;
        QQ best;
        for (auto& c : cands) {
            bool pos;
            QQ l = lb2(c.first, w, &pos);
            if (pos && qcmp(l, target2) > 0) {
                if (!cert || qcmp(l, best) > 0) {
                    best = l;
                    by_sep = c.second;
                }
                cert = true;
            }
        }
        if (!cert) {
            all_cert = false;
            if (++n_bad <= 5) say("UNCERTIFIED w=(" + to_string(w[0]) + "," + to_string(w[1]) + "," + to_string(w[2]) + "," + to_string(w[3]) + ")");
            return;
        }
        if (by_sep) ++n_sep_used;
        if (!have_gap || qcmp(best, gap2) < 0) gap2 = best;
        have_gap = true;
    });
    say("lattice vectors w in L' within the enlarged cutoff: " + to_string(n_w) + ", certified: " + to_string(n_w - n_bad) +
        " (separator direction needed/best for " + to_string(n_sep_used) + ")");
    if (all_cert && have_gap)
        say("certified omitted squared distance " + qstr(target2) +
            " (short-period separation lower bound squared " + qstr(gap2) + ")");
    R.gap = all_cert && have_gap;
    R.ok = lam && hnf && feq && R.gap && qcmp(diam2, pair2) == 0;
    return R;
}
struct AttainCase {
    int m;
    Rat x;
    i64 B[4][4];
    vector<V4> facets;
    map<V4, V4> sep;
};
static vector<AttainCase> load_attain(const string& path) {
    JV J = load_json(path);
    vector<AttainCase> out;
    if (J.t != JV::OBJ) die("attainment file must be an object");
    for (size_t k = 0; k < J.keys.size(); ++k) {
        AttainCase C;
        C.m = stoi(J.keys[k]);
        family(C.m);
        const JV& o = J.a[k];
        C.x = parse_rat(o.get("parameter").str());
        const JV& B = o.get("basis");
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) C.B[i][j] = B.at(i).at(j).num();
        for (auto& f : o.get("facets").a) C.facets.push_back({f.at(0).num(), f.at(1).num(), f.at(2).num(), f.at(3).num()});
        for (auto& s : o.get("separators").a) {
            if (s.a.size() != 8) die("separator must have 8 entries");
            C.sep[{s.at(0).num(), s.at(1).num(), s.at(2).num(), s.at(3).num()}] = {s.at(4).num(), s.at(5).num(), s.at(6).num(), s.at(7).num()};
        }
        out.push_back(C);
    }
    return out;
}
static int cmd_attain(const string& dir) {
    bool all = true;
    for (auto& C : load_attain(dir + "/attainment.json")) {
        printf("m=%d x=%s\n", C.m, rstr(C.x).c_str());
        AttainReport R = check_attain(C.m, C.x, C.B, C.facets, C.sep, true);
        for (auto& l : R.lines) printf("  %s\n", l.c_str());
        AttainReport R0 = check_attain(C.m, C.x, C.B, C.facets, C.sep, false);
        printf("  (without the listed separators, direction u=w alone %s)\n", R0.gap ? "also certifies the gap" : "does not certify the gap");
        printf("  => %s\n", R.ok ? "attained (gap certified)" : "FAIL");
        all = all && R.ok;
    }
    printf("ATTAIN RESULT: %s\n", all ? "PASS" : "FAIL");
    return all ? 0 : 1;
}

// -------------------------------------------------------------- controls ----
static int cmd_controls(const string& dir) {
    int bad = 0;
    auto report = [&](const string& name, bool expected_ok, const string& detail) {
        printf("%-4s %s%s%s\n", expected_ok ? "ok" : "BAD", name.c_str(), detail.empty() ? "" : " : ", detail.c_str());
        if (!expected_ok) ++bad;
    };
    // C1. HNF enumeration counts vs divisor recursion and known values
    //     (OEIS A001001: sublattices of index n in Z^4).
    {
        const i64 known[] = {1, 15, 40, 155, 156, 600, 400, 1395, 1210, 2340};
        bool ok = true;
        for (i64 n = 1; n <= 53; ++n) {
            i64 c = 0;
            for_each_hnf(n, [&](const HNF&) {
                ++c;
                return true;
            });
            if (c != sublattice_count(4, n)) ok = false;
            if (n <= 10 && c != known[n - 1]) ok = false;
        }
        report("C1 HNF counts n=1..53 match divisor recursion and A001001(1..10)", ok, "");
    }
    // C2. For n<=8: each enumerated HNF is a subgroup of index n, all distinct.
    {
        bool ok = true;
        for (i64 n = 1; n <= 8 && ok; ++n) {
            set<vector<bool>> seen;
            i64 cnt = 0;
            for_each_hnf(n, [&](const HNF& h) {
                i64 B[4][4];
                h.rows(B);
                Member M = make_member(B);
                vector<bool> sig((size_t)(n * n * n * n));
                i64 size = 0;
                for (i64 a = 0; a < n; ++a)
                    for (i64 b = 0; b < n; ++b)
                        for (i64 c = 0; c < n; ++c)
                            for (i64 d = 0; d < n; ++d) {
                                i64 w[4] = {a, b, c, d};
                                if (is_member(M, w)) {
                                    sig[(size_t)(((a * n + b) * n + c) * n + d)] = true;
                                    ++size;
                                }
                            }
                if (size != n * n * n) ok = false;          // index n (contains nZ^4)
                for (int r = 0; r < 4; ++r)                    // basis rows are members
                    if (!is_member(M, B[r])) ok = false;
                if (!seen.insert(sig).second) ok = false;      // distinct lattices
                ++cnt;
                return true;
            });
            if ((i64)seen.size() != cnt) ok = false;
        }
        report("C2 HNFs n<=8 are distinct index-n sublattices", ok, "");
    }
    // C3. Fast enumeration vs adjugate-membership OR (full masks, no early exit).
    {
        bool ok = true;
        u64 tested = 0;
        mt19937_64 rng(12345);
        for (int m : {5, 12}) {
            const Family& F = family(m);
            int part = (m == 5) ? 0 : 5;
            Table T = build_bits(make_gram(m, part_point(F, part)), make_gram(m, part_point(F, part + 1)), 6, Rule::Full);
            for (i64 n = 1; n <= 8; ++n)
                for_each_hnf(n, [&](const HNF& h) {
                    ++tested;
                    if (or_fast(h, T, FULL, false) != or_slow(h, T)) ok = false;
                    return true;
                });
            for (int k = 0; k < 300; ++k) {  // random HNFs with index in the upper half
                HNF h;
                do {
                    h.d1 = 1 + rng() % 4;
                    h.d2 = 1 + rng() % 6;
                    h.d3 = 1 + rng() % 8;
                    h.d4 = 1 + rng() % 30;
                } while (h.index() <= F.K / 2 || h.index() > F.K);
                h.a12 = rng() % h.d2;
                h.a13 = rng() % h.d3;
                h.a23 = rng() % h.d3;
                h.a14 = rng() % h.d4;
                h.a24 = rng() % h.d4;
                h.a34 = rng() % h.d4;
                ++tested;
                if (or_fast(h, T, FULL, false) != or_slow(h, T)) ok = false;
            }
        }
        report("C3 lattice-point enumeration == adjugate membership", ok, to_string(tested) + " HNFs compared");
    }
    // C4. Exact bin masks vs a long-double evaluation away from ties.
    {
        u64 cmp = 0, ties = 0, mism = 0;
        for (auto& F : FAMILIES)
            for (int part : {0, 7}) {
                Rat r0 = part_point(F, part), r1 = part_point(F, part + 1);
                Gram g0 = make_gram(F.m, r0), g1 = make_gram(F.m, r1);
                long double x[2] = {(long double)r0.n / r0.d, (long double)r1.n / r1.d};
                i64 b[4] = {6, 6, 6, 6};
                for_box(b, [&](const i64* w) {
                    if (is_zero(w)) return;
                    long double q[2];
                    for (int e = 0; e < 2; ++e) {
                        long double X = x[e], t[4] = {1, X, 0, 0};
                        if (F.m == 5) t[2] = t[3] = -0.5L - X;
                        if (F.m == 8) t[3] = -X;
                        if (F.m == 12) t[2] = 0.5L;
                        long double s = 0;
                        for (int i = 0; i < 4; ++i)
                            for (int j = 0; j < 4; ++j) s += w[i] * t[abs(i - j)] * w[j];
                        q[e] = s;
                    }
                    const long double eps = 1e-12L;
                    bool tie = false;
                    u64 mask = 0;
                    if (fabsl(q[0] - 4) < eps || fabsl(q[1] - 4) < eps) tie = true;
                    if (q[0] < 4 && q[1] < 4) mask = FULL;
                    else
                        for (int i = 0; i < NBINS; ++i) {
                            long double L = 3 + i / 2.0L, U = L + 0.5L;
                            for (int j = 1; j <= 50; ++j) {
                                bool c = true;
                                for (int e = 0; e < 2; ++e) {
                                    long double v = (long double)j * j * q[e];
                                    if (fabsl(v - (U - 1) * (U - 1)) < eps || fabsl(v - (L + 1) * (L + 1)) < eps) tie = true;
                                    c = c && (U - 1) * (U - 1) < v && v < (L + 1) * (L + 1);
                                }
                                if (c) {
                                    mask |= 1ULL << i;
                                    break;
                                }
                            }
                        }
                    u64 exact = bin_mask((i64)gquad(g0, w), g0.D, (i64)gquad(g1, w), g1.D, Rule::Full);
                    if (tie) {
                        ++ties;
                        return;
                    }
                    ++cmp;
                    if (mask != exact) ++mism;
                });
            }
        report("C4 exact bin masks == long-double masks (non-tie vectors)", mism == 0,
               to_string(cmp) + " compared, " + to_string(ties) + " exact ties skipped, " + to_string(mism) + " mismatches");
    }
    // C5. Positive: index 1 (Z^4 itself) covers all bins.
    {
        const Family& F = family(5);
        Table T = build_bits(make_gram(5, part_point(F, 0)), make_gram(5, part_point(F, 1)), 6, Rule::Full);
        Sweep S = sweep(T, FULL, 1, 1, 1);
        report("C5 positive: Z^4 passes", S.hnfs == 1 && S.fails == 0, "");
    }
    // C6. Negative: no vectors at all -> every HNF fails.
    {
        const Family& F = family(5);
        Table T = build_bits(make_gram(5, part_point(F, 0)), make_gram(5, part_point(F, 1)), 6, Rule::Empty);
        Sweep S = sweep(T, FULL, 27, 27, 1);
        report("C6 negative: empty vector set fails every HNF", S.hnfs > 0 && S.fails == S.hnfs,
               to_string(S.fails) + "/" + to_string(S.hnfs) + " failed");
    }
    // C7/C8. Negative: restricted grids yield real failing HNFs, confirmed
    // by the independent membership path; the full grid covers them.
    auto restricted = [&](const string& name, int m, int part, i64 n, i64 box, Rule rule) {
        const Family& F = family(m);
        Gram g0 = make_gram(m, part_point(F, part)), g1 = make_gram(m, part_point(F, part + 1));
        Table Tr = build_bits(g0, g1, box, rule);
        Table Tf = build_bits(g0, g1, 6, Rule::Full);
        Sweep S = sweep(Tr, FULL, n, n, 1);
        if (S.examples.empty()) {
            report(name, false, "no failure found at index " + to_string(n));
            return;
        }
        const HNF& h = S.examples[0].first;
        u64 slow = or_slow(h, Tr);
        bool real = (slow & FULL) != FULL && slow == or_fast(h, Tr, FULL, false);
        bool full_ok = (or_slow(h, Tf) & FULL) == FULL;
        report(name, real && full_ok,
               to_string(S.fails) + "/" + to_string(S.hnfs) + " fail; e.g. " + h.str() + " missing" + missing_bins(slow) +
                   (full_ok ? "; full grid covers it" : "; full grid also fails"));
    };
    restricted("C7 negative: near4-only rule (no j-multiples), m=5 part 0, index 27", 5, 0, 27, 6, Rule::Near4);
    restricted("C8 negative: box [-1,1]^4, m=8 part 3, index 25", 8, 3, 25, 1, Rule::Full);
    // C9. Goal-1 negatives on in-memory copies of the certificate (files untouched).
    if (!dir.empty()) {
        vector<Entry> E5 = load_order(dir + "/order-5.json");
        ShellOpts so;
        so.kmax = 10;
        Entry base = E5.at(0);
        ShellReport R0 = check_entry(5, base, so);
        report("C9a real order-5 entry 0 passes (hit check limited to K=10)", R0.ok(), "");
        Entry e1 = base;
        for (auto& c : e1.z) c = c * 16 / 10;
        report("C9b z scaled by 1.6 leaves 2V", !check_entry(5, e1, so).z_ok, "");
        Entry e2 = base;
        for (auto& r : e2.rows)
            for (auto& c : r.y) c = -c;
        report("C9c y -> -y breaks ||v-y|| < ||z||", !check_entry(5, e2, so).norm_ok, "");
        Entry e3 = base;
        for (auto& c : e3.rows[0].v) c = 0;
        report("C9d v = 0 detected", !check_entry(5, e3, so).v_ok, "");
        Entry e4 = base;
        e4.rows.clear();
        ShellReport R4 = check_entry(5, e4, so);
        report("C9e empty v list misses every HNF", !R4.hit_ok && R4.misses == R4.hnfs, to_string(R4.misses) + "/" + to_string(R4.hnfs));
        Entry e5 = base;
        for (auto& r : e5.rows)
            for (auto& c : r.y) c = c * 3;
        report("C9f y scaled by 3 leaves 2V", !check_entry(5, e5, so).y_ok, "");
        // C10. Goal-3 negative: lowering the attained basis to index <= K
        // must not yield a certified gap.
        for (auto& C : load_attain(dir + "/attainment.json")) {
            i64 B[4][4];
            memcpy(B, C.B, sizeof B);
            B[3][3] -= 1;  // index drops to d1*d2*d3*(d4-1) <= K
            for (int i = 0; i < 3; ++i) B[i][3] %= B[3][3];
            i64 idx = B[0][0] * B[1][1] * B[2][2] * B[3][3];
            AttainReport R = check_attain(C.m, C.x, B, C.facets, C.sep, true);
            string first_bad;
            for (auto& l : R.lines)
                if (l.rfind("UNCERTIFIED", 0) == 0 && first_bad.empty()) first_bad = l;
            report("C10 m=" + to_string(C.m) + " index-" + to_string(idx) + " basis has no certified gap", !R.gap && idx <= family(C.m).K,
                   first_bad);
        }
    } else {
        printf("skip C9/C10 (no data dir)\n");
    }
    printf("CONTROLS RESULT: %s\n", bad ? "FAIL" : "PASS");
    return bad ? 1 : 0;
}

// ------------------------------------------------------------------ main ----
static void usage() {
    fprintf(stderr,
            "usage:\n"
            "  verify shell    DATA_DIR [--kmax N] [--all-indices]\n"
            "  verify radii    [--m 5|8|12] [--part 0..7] [--index LO HI] [--all-indices]\n"
            "                  [--box R] [--rule full|near4|empty] [--threads T] [--dump-bits FILE]\n"
            "  verify attain   DATA_DIR\n"
            "  verify controls [DATA_DIR]\n");
    exit(2);
}
int main(int argc, char** argv) {
    if (argc < 2) usage();
    string cmd = argv[1];
    vector<string> a(argv + 2, argv + argc);
    if (cmd == "shell") {
        if (a.empty()) usage();
        ShellOpts o;
        for (size_t i = 1; i < a.size(); ++i) {
            if (a[i] == "--kmax" && i + 1 < a.size()) o.kmax = stoll(a[++i]);
            else if (a[i] == "--all-indices") o.all_indices = true;
            else usage();
        }
        return cmd_shell(a[0], o);
    }
    if (cmd == "radii") {
        RadiiOpts o;
        for (size_t i = 0; i < a.size(); ++i) {
            if (a[i] == "--m" && i + 1 < a.size()) o.ms = {stoi(a[++i])};
            else if (a[i] == "--part" && i + 1 < a.size()) o.part = stoi(a[++i]);
            else if (a[i] == "--index" && i + 2 < a.size()) {
                o.nlo = stoll(a[++i]);
                o.nhi = stoll(a[++i]);
            } else if (a[i] == "--all-indices") o.all_indices = true;
            else if (a[i] == "--box" && i + 1 < a.size()) o.box = stoll(a[++i]);
            else if (a[i] == "--threads" && i + 1 < a.size()) o.threads = stoi(a[++i]);
            else if (a[i] == "--dump-bits" && i + 1 < a.size()) o.dump = a[++i];
            else if (a[i] == "--rule" && i + 1 < a.size()) {
                string r = a[++i];
                o.rule = r == "full" ? Rule::Full : r == "near4" ? Rule::Near4 : r == "empty" ? Rule::Empty : (usage(), Rule::Full);
            } else usage();
        }
        for (int m : o.ms) family(m);
        if (o.part < -1 || o.part > 7 || o.box < 1 || o.box > 12) usage();
        if (o.nhi != 0 && (o.nlo < 1 || o.nhi < o.nlo)) usage();
        return cmd_radii(o);
    }
    if (cmd == "attain") {
        if (a.size() != 1) usage();
        return cmd_attain(a[0]);
    }
    if (cmd == "controls") return cmd_controls(a.empty() ? "" : a[0]);
    usage();
}
