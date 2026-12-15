// Rigorous C++20 IEEE-754 directed-rounding (FE_UPWARD) 2nd-order Taylor (Jet2) interval verifier
// for the 9-slab Barta certificate discharging the 1955/1956 Planar Payne-Polya-Weinberger
// Eigenvalue Sum Conjecture:
//     (lambda_2(Omega) + lambda_3(Omega)) / lambda_1(Omega) <= 2 * j_{1,1}^2 / j_{0,1}^2.
//
// Compile with:
//     g++ -std=c++20 -O3 -frounding-math -ffp-contract=off -Wall -Wextra -Werror verify.cpp -o verify
//
// Startup Bessel constants and synthetic-division quotient polynomials (Q_den, Q_num, R_w, Q_{N_B})
// are enclosed in 113-bit IEEE-754 binary128 (__float128) directed-rounding interval arithmetic and
// projected outward with verified containment to IEEE-754 binary64 intervals for the 2D branch-and-bound.
// Zero external dependencies; never uses assert(); fails closed with exit code 1 on any uncertified box.

#include <algorithm>
#include <cfenv>
#include <cctype>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {

[[noreturn]] void fail(const std::string& msg) {
    std::cerr << "VERIFICATION FAILED: " << msg << "\n";
    std::exit(1);
}

inline double barrier(double x) noexcept {
#if defined(__x86_64__) || defined(_M_X64)
    asm volatile("" : "+x"(x));
    return x;
#elif defined(__aarch64__)
    asm volatile("" : "+w"(x));
    return x;
#else
    volatile double v = x;
    return v;
#endif
}

inline __float128 barrier128(__float128 x) noexcept {
    volatile __float128 v = x;
    return v;
}

inline double up_add(double a, double b) noexcept { return barrier(barrier(a) + barrier(b)); }
inline double down_add(double a, double b) noexcept { return -barrier(barrier(-a) + barrier(-b)); }
inline double up_sub(double a, double b) noexcept { return barrier(barrier(a) - barrier(b)); }
inline double down_sub(double a, double b) noexcept { return -barrier(barrier(-a) + barrier(b)); }
inline double up_mul(double a, double b) noexcept { return barrier(barrier(a) * barrier(b)); }
inline double down_mul(double a, double b) noexcept { return -barrier(barrier(-a) * barrier(b)); }
inline double up_div(double a, double b) noexcept { return barrier(barrier(a) / barrier(b)); }
inline double down_div(double a, double b) noexcept { return -barrier(barrier(-a) / barrier(b)); }

inline __float128 up_add128(__float128 a, __float128 b) noexcept { return barrier128(barrier128(a) + barrier128(b)); }
inline __float128 down_add128(__float128 a, __float128 b) noexcept { return -barrier128(barrier128(-a) + barrier128(-b)); }
inline __float128 up_sub128(__float128 a, __float128 b) noexcept { return barrier128(barrier128(a) - barrier128(b)); }
inline __float128 down_sub128(__float128 a, __float128 b) noexcept { return -barrier128(barrier128(-a) + barrier128(b)); }
inline __float128 up_mul128(__float128 a, __float128 b) noexcept { return barrier128(barrier128(a) * barrier128(b)); }
inline __float128 down_mul128(__float128 a, __float128 b) noexcept { return -barrier128(barrier128(-a) * barrier128(b)); }
inline __float128 up_div128(__float128 a, __float128 b) noexcept { return barrier128(barrier128(a) / barrier128(b)); }
inline __float128 down_div128(__float128 a, __float128 b) noexcept { return -barrier128(barrier128(-a) / barrier128(b)); }

struct Interval {
    double lo;
    double hi;

    constexpr Interval() noexcept : lo(0.0), hi(0.0) {}
    constexpr explicit Interval(double v) noexcept : lo(v), hi(v) {}
    Interval(double l, double h) : lo(l), hi(h) {
        if (!(lo <= hi) || std::isnan(lo) || std::isnan(hi)) {
            fail("invalid or NaN Interval constructed");
        }
    }

    static Interval point(double v) {
        if (!std::isfinite(v)) fail("non-finite point Interval");
        return Interval(v, v);
    }

    static Interval from_i64(int64_t n) {
        double hi_v = static_cast<double>(barrier(1.0)) * static_cast<double>(n);
        int64_t back = static_cast<int64_t>(hi_v);
        if (back == n) return Interval(hi_v, hi_v);
        if (back > n) return Interval(std::nextafter(hi_v, -std::numeric_limits<double>::infinity()), hi_v);
        return Interval(hi_v, std::nextafter(hi_v, std::numeric_limits<double>::infinity()));
    }

    static Interval from_rat(int64_t num, int64_t den) {
        if (den <= 0) fail("non-positive rational denominator");
        return from_i64(num) / from_i64(den);
    }

    double mid() const noexcept {
        double m = 0.5 * (lo + hi);
        if (m < lo) return lo;
        if (m > hi) return hi;
        return m;
    }

    bool gt_zero() const noexcept { return lo > 0.0; }
    bool lt_zero() const noexcept { return hi < 0.0; }
    bool contains_zero() const noexcept { return lo <= 0.0 && 0.0 <= hi; }

    Interval intersect(const Interval& o) const {
        double nl = std::max(lo, o.lo);
        double nh = std::min(hi, o.hi);
        if (!(nl <= nh)) {
            fail("empty intersection between interval enclosures");
        }
        return Interval(nl, nh);
    }

    Interval abs_iv() const {
        if (lo >= 0.0) return *this;
        if (hi <= 0.0) return Interval(-hi, -lo);
        return Interval(0.0, std::max(-lo, hi));
    }

    Interval sqr() const {
        if (lo >= 0.0) return Interval(down_mul(lo, lo), up_mul(hi, hi));
        if (hi <= 0.0) return Interval(down_mul(hi, hi), up_mul(lo, lo));
        double m = std::max(-lo, hi);
        return Interval(0.0, up_mul(m, m));
    }

    Interval operator-() const noexcept { return Interval(-hi, -lo); }
    Interval operator+(const Interval& o) const { return Interval(down_add(lo, o.lo), up_add(hi, o.hi)); }
    Interval operator-(const Interval& o) const { return Interval(down_sub(lo, o.hi), up_sub(hi, o.lo)); }
    Interval operator*(const Interval& o) const {
        double l1 = down_mul(lo, o.lo), l2 = down_mul(lo, o.hi), l3 = down_mul(hi, o.lo), l4 = down_mul(hi, o.hi);
        double h1 = up_mul(lo, o.lo), h2 = up_mul(lo, o.hi), h3 = up_mul(hi, o.lo), h4 = up_mul(hi, o.hi);
        return Interval(std::min(std::min(l1, l2), std::min(l3, l4)), std::max(std::max(h1, h2), std::max(h3, h4)));
    }
    static inline bool allow_bisect_on_zero_div = false;
    struct NeedsBisect {};

    Interval operator/(const Interval& o) const {
        if (o.lo <= 0.0 && 0.0 <= o.hi) {
            if (allow_bisect_on_zero_div) throw NeedsBisect{};
            fail("Interval division by zero-containing denominator");
        }
        return (*this) * Interval(down_div(1.0, o.hi), up_div(1.0, o.lo));
    }
    Interval& operator+=(const Interval& o) { *this = *this + o; return *this; }
    Interval& operator-=(const Interval& o) { *this = *this - o; return *this; }
};

inline Interval operator+(double a, const Interval& b) { return Interval::point(a) + b; }
inline Interval operator+(const Interval& a, double b) { return a + Interval::point(b); }
inline Interval operator-(double a, const Interval& b) { return Interval::point(a) - b; }
inline Interval operator-(const Interval& a, double b) { return a - Interval::point(b); }
inline Interval operator*(double a, const Interval& b) { return Interval::point(a) * b; }
inline Interval operator*(const Interval& a, double b) { return a * Interval::point(b); }
inline Interval operator/(double a, const Interval& b) { return Interval::point(a) / b; }
inline Interval operator/(const Interval& a, double b) { return a / Interval::point(b); }

struct Interval128 {
    __float128 lo;
    __float128 hi;

    constexpr Interval128() noexcept : lo(0), hi(0) {}
    constexpr explicit Interval128(__float128 v) noexcept : lo(v), hi(v) {}
    Interval128(__float128 l, __float128 h) : lo(l), hi(h) {
        if (!(lo <= hi)) fail("invalid Interval128");
    }

    static Interval128 from_i64(int64_t n) {
        __float128 v = static_cast<__float128>(n);  // Exact for all 64-bit integers (113 > 64)!
        return Interval128(v, v);
    }

    static Interval128 from_dec_str_div_1e30(const std::string& digits) {
        __float128 num_lo = 0, num_hi = 0;
        for (char c : digits) {
            if (!std::isdigit(static_cast<unsigned char>(c))) fail("non-digit in decimal constant");
            __float128 d = static_cast<__float128>(c - '0');
            num_lo = down_add128(down_mul128(num_lo, 10), d);
            num_hi = up_add128(up_mul128(num_hi, 10), d);
        }
        __float128 p10 = 1;
        for (int k = 0; k < 30; ++k) p10 *= static_cast<__float128>(10);  // 10^30 = 2^30 * 5^30; 5^30 < 2^70 is exact in 113-bit binary128!
        return Interval128(down_div128(num_lo, p10), up_div128(num_hi, p10));
    }

    bool gt_zero() const noexcept { return lo > 0; }
    bool lt_zero() const noexcept { return hi < 0; }
    bool contains_zero() const noexcept { return lo <= 0 && 0 <= hi; }

    Interval to_iv64() const {
        double l = -static_cast<double>(barrier128(-lo));
        double h = static_cast<double>(barrier128(hi));
        if (static_cast<__float128>(l) > lo) l = std::nextafter(l, -std::numeric_limits<double>::infinity());
        if (static_cast<__float128>(h) < hi) h = std::nextafter(h, std::numeric_limits<double>::infinity());
        if (!(static_cast<__float128>(l) <= lo && hi <= static_cast<__float128>(h))) {
            fail("Interval128 -> Interval64 outward projection containment check failed");
        }
        return Interval(l, h);
    }

    Interval128 sqr() const {
        if (lo >= 0) return Interval128(down_mul128(lo, lo), up_mul128(hi, hi));
        if (hi <= 0) return Interval128(down_mul128(hi, hi), up_mul128(lo, lo));
        __float128 m = (-lo > hi) ? -lo : hi;
        return Interval128(0, up_mul128(m, m));
    }

    Interval128 operator-() const noexcept { return Interval128(-hi, -lo); }
    Interval128 operator+(const Interval128& o) const { return Interval128(down_add128(lo, o.lo), up_add128(hi, o.hi)); }
    Interval128 operator-(const Interval128& o) const { return Interval128(down_sub128(lo, o.hi), up_sub128(hi, o.lo)); }
    Interval128 operator*(const Interval128& o) const {
        __float128 l1 = down_mul128(lo, o.lo), l2 = down_mul128(lo, o.hi), l3 = down_mul128(hi, o.lo), l4 = down_mul128(hi, o.hi);
        __float128 h1 = up_mul128(lo, o.lo), h2 = up_mul128(lo, o.hi), h3 = up_mul128(hi, o.lo), h4 = up_mul128(hi, o.hi);
        return Interval128(std::min(std::min(l1, l2), std::min(l3, l4)), std::max(std::max(h1, h2), std::max(h3, h4)));
    }
    Interval128 operator/(const Interval128& o) const {
        if (o.lo <= 0 && 0 <= o.hi) fail("Interval128 division by zero");
        return (*this) * Interval128(down_div128(1, o.hi), up_div128(1, o.lo));
    }
    Interval128& operator+=(const Interval128& o) { *this = *this + o; return *this; }
    Interval128& operator-=(const Interval128& o) { *this = *this - o; return *this; }
};

void verify_directed_rounding_active() {
    if (std::fegetround() != FE_UPWARD) fail("hardware rounding mode is not FE_UPWARD");
    double tiny = 1e-300;
    if (!(up_add(1.0, tiny) > 1.0)) fail("FE_UPWARD binary64 upward test failed");
    if (!(down_sub(1.0, tiny) < 1.0)) fail("FE_UPWARD binary64 downward test failed");
    Interval third = Interval::from_rat(1, 3);
    if (!(third.lo < third.hi && up_mul(third.hi, 3.0) >= 1.0 && down_mul(third.lo, 3.0) <= 1.0)) {
        fail("FE_UPWARD binary64 1/3 enclosure test failed");
    }
    __float128 q1 = static_cast<__float128>(1.0), qt = static_cast<__float128>(1e-300);
    if (!(up_add128(q1, qt) > q1 && down_sub128(q1, qt) < q1)) {
        fail("FE_UPWARD binary128 upward/downward test failed");
    }
}

struct Rat {
    int64_t n;
    int64_t d;
    Rat(int64_t num = 0, int64_t den = 1) : n(num), d(den) {
        if (d <= 0) fail("non-positive Rat denominator");
        int64_t a = n < 0 ? -n : n, b = d;
        while (b != 0) { int64_t t = a % b; a = b; b = t; }
        if (a > 1) { n /= a; d /= a; }
    }
    bool operator==(const Rat& o) const noexcept { return n == o.n && d == o.d; }
    bool operator!=(const Rat& o) const noexcept { return !(*this == o); }
    bool operator<(const Rat& o) const noexcept { return static_cast<__int128>(n) * o.d < static_cast<__int128>(o.n) * d; }
    bool operator>=(const Rat& o) const noexcept { return !(*this < o); }
    bool operator>(const Rat& o) const noexcept { return o < *this; }
    Rat operator+(const Rat& o) const {
        return Rat(static_cast<int64_t>(static_cast<__int128>(n) * o.d + static_cast<__int128>(o.n) * d),
                   static_cast<int64_t>(static_cast<__int128>(d) * o.d));
    }
    Rat operator-(const Rat& o) const {
        return Rat(static_cast<int64_t>(static_cast<__int128>(n) * o.d - static_cast<__int128>(o.n) * d),
                   static_cast<int64_t>(static_cast<__int128>(d) * o.d));
    }
    Rat half() const { return Rat(n, d * 2); }
    Interval to_iv() const { return Interval::from_rat(n, d); }
    Interval128 to_iv128() const { return Interval128::from_i64(n) / Interval128::from_i64(d); }
};

struct Dual2 {
    Interval v, d1, d2;
    Dual2() = default;
    explicit Dual2(const Interval& val) : v(val), d1(0.0), d2(0.0) {}
    Dual2(const Interval& val, const Interval& p1, const Interval& p2) : v(val), d1(p1), d2(p2) {}

    Dual2 sqr() const {
        Interval two_v = 2.0 * v;
        return Dual2(v.sqr(), two_v * d1, two_v * d2);
    }
    Dual2 operator-() const { return Dual2(-v, -d1, -d2); }
    Dual2 operator+(const Dual2& o) const { return Dual2(v + o.v, d1 + o.d1, d2 + o.d2); }
    Dual2 operator+(const Interval& c) const { return Dual2(v + c, d1, d2); }
    Dual2 operator-(const Dual2& o) const { return Dual2(v - o.v, d1 - o.d1, d2 - o.d2); }
    Dual2 operator-(const Interval& c) const { return Dual2(v - c, d1, d2); }
    Dual2 operator*(const Dual2& o) const {
        return Dual2(v * o.v, v * o.d1 + d1 * o.v, v * o.d2 + d2 * o.v);
    }
    Dual2 operator*(const Interval& c) const { return Dual2(v * c, d1 * c, d2 * c); }
    Dual2 inv() const {
        Interval g = 1.0 / v;
        Interval ng2 = -(g.sqr());
        return Dual2(g, ng2 * d1, ng2 * d2);
    }
    Dual2 operator/(const Dual2& o) const { return (*this) * o.inv(); }
    Dual2 operator/(const Interval& c) const { return (*this) * (1.0 / c); }
};

inline Dual2 operator+(const Interval& c, const Dual2& x) { return Dual2(c + x.v, x.d1, x.d2); }
inline Dual2 operator-(const Interval& c, const Dual2& x) { return Dual2(c - x.v, -x.d1, -x.d2); }
inline Dual2 operator*(const Interval& c, const Dual2& x) { return Dual2(c * x.v, c * x.d1, c * x.d2); }
inline Dual2 operator*(double c, const Dual2& x) { return Interval::point(c) * x; }
inline Dual2 operator/(const Interval& c, const Dual2& x) { return c * x.inv(); }

struct Jet2 {
    Interval v, d1, d2, d11, d12, d22;
    Jet2() = default;
    explicit Jet2(const Interval& val) : v(val), d1(0.0), d2(0.0), d11(0.0), d12(0.0), d22(0.0) {}
    Jet2(const Interval& val, const Interval& p1, const Interval& p2,
         const Interval& p11 = Interval(0.0), const Interval& p12 = Interval(0.0), const Interval& p22 = Interval(0.0))
        : v(val), d1(p1), d2(p2), d11(p11), d12(p12), d22(p22) {}

    Jet2 sqr() const {
        Interval two_v = 2.0 * v;
        return Jet2(
            v.sqr(),
            two_v * d1,
            two_v * d2,
            2.0 * (d1.sqr() + v * d11),
            2.0 * (d1 * d2 + v * d12),
            2.0 * (d2.sqr() + v * d22)
        );
    }
    Jet2 inv() const {
        Interval g = 1.0 / v;
        Interval g2 = g.sqr();
        Interval two_g = 2.0 * g;
        return Jet2(
            g,
            (-g2) * d1,
            (-g2) * d2,
            g2 * (two_g * d1.sqr() - d11),
            g2 * (two_g * (d1 * d2) - d12),
            g2 * (two_g * d2.sqr() - d22)
        );
    }
    Jet2 operator-() const { return Jet2(-v, -d1, -d2, -d11, -d12, -d22); }
    Jet2 operator+(const Jet2& o) const { return Jet2(v + o.v, d1 + o.d1, d2 + o.d2, d11 + o.d11, d12 + o.d12, d22 + o.d22); }
    Jet2 operator+(const Interval& c) const { return Jet2(v + c, d1, d2, d11, d12, d22); }
    Jet2 operator-(const Jet2& o) const { return Jet2(v - o.v, d1 - o.d1, d2 - o.d2, d11 - o.d11, d12 - o.d12, d22 - o.d22); }
    Jet2 operator-(const Interval& c) const { return Jet2(v - c, d1, d2, d11, d12, d22); }
    Jet2 operator*(const Jet2& o) const {
        return Jet2(
            v * o.v,
            d1 * o.v + v * o.d1,
            d2 * o.v + v * o.d2,
            d11 * o.v + 2.0 * (d1 * o.d1) + v * o.d11,
            d12 * o.v + d1 * o.d2 + d2 * o.d1 + v * o.d12,
            d22 * o.v + 2.0 * (d2 * o.d2) + v * o.d22
        );
    }
    Jet2 operator*(const Interval& c) const { return Jet2(v * c, d1 * c, d2 * c, d11 * c, d12 * c, d22 * c); }
    Jet2 operator/(const Jet2& o) const { return (*this) * o.inv(); }
    Jet2 operator/(const Interval& c) const { return (*this) * (1.0 / c); }
};

inline Jet2 operator+(const Interval& c, const Jet2& x) { return x + c; }
inline Jet2 operator-(const Interval& c, const Jet2& x) { return (-x) + c; }
inline Jet2 operator*(const Interval& c, const Jet2& x) { return x * c; }
inline Jet2 operator*(double c, const Jet2& x) { return x * Interval::point(c); }
inline Jet2 operator/(const Interval& c, const Jet2& x) { return c * x.inv(); }

inline Interval sqr_val(const Interval& x) { return x.sqr(); }
inline Dual2 sqr_val(const Dual2& x) { return x.sqr(); }
inline Jet2 sqr_val(const Jet2& x) { return x.sqr(); }

using Poly128 = std::vector<Interval128>;
using Poly = std::vector<Interval>;

Poly128 poly128_mul(const Poly128& a, const Poly128& b) {
    if (a.empty() || b.empty()) return {Interval128(0)};
    Poly128 out(a.size() + b.size() - 1, Interval128(0));
    for (size_t i = 0; i < a.size(); ++i)
        for (size_t j = 0; j < b.size(); ++j) out[i + j] += a[i] * b[j];
    return out;
}

Poly128 poly128_add(const Poly128& a, const Poly128& b, const Interval128& sb = Interval128(1)) {
    Poly128 out(std::max(a.size(), b.size()), Interval128(0));
    for (size_t i = 0; i < a.size(); ++i) out[i] += a[i];
    for (size_t i = 0; i < b.size(); ++i) out[i] += sb * b[i];
    return out;
}

Poly128 poly128_scale(const Poly128& a, const Interval128& s) {
    Poly128 out(a.size());
    for (size_t i = 0; i < a.size(); ++i) out[i] = s * a[i];
    return out;
}

Poly128 poly128_deriv(const Poly128& a) {
    if (a.size() <= 1) return {Interval128(0)};
    Poly128 out(a.size() - 1);
    for (size_t k = 1; k < a.size(); ++k) out[k - 1] = Interval128::from_i64(static_cast<int64_t>(k)) * a[k];
    return out;
}

Poly to_poly64(const Poly128& p) {
    Poly out;
    out.reserve(p.size());
    for (const auto& c : p) out.push_back(c.to_iv64());
    return out;
}

Poly poly_deriv(const Poly& a) {
    if (a.size() <= 1) return {Interval(0.0)};
    Poly out(a.size() - 1);
    for (size_t k = 1; k < a.size(); ++k) out[k - 1] = Interval::from_i64(static_cast<int64_t>(k)) * a[k];
    return out;
}

Interval poly_eval_1d(const Poly& cs, const Interval& t) {
    Interval acc(0.0);
    for (size_t i = cs.size(); i-- > 0;) acc = acc * t + cs[i];
    return acc;
}

Dual2 poly_eval_mid_dual_t(const Poly& cs, const Poly& d1cs, const Interval& tm) {
    return Dual2(poly_eval_1d(cs, tm), poly_eval_1d(d1cs, tm), Interval(0.0));
}

Jet2 poly_eval_jet_t(const Poly& cs, const Poly& d1cs, const Poly& d2cs, const Interval& t_iv) {
    Interval tm = Interval::point(t_iv.mid());
    Interval dt = t_iv - tm;
    Interval d2v = poly_eval_1d(d2cs, t_iv);
    Interval d1v = poly_eval_1d(d1cs, tm) + d2v * dt;
    Interval vv = poly_eval_1d(cs, tm) + d1v * dt;
    return Jet2(vv, d1v, Interval(0.0), d2v, Interval(0.0), Interval(0.0));
}

inline __float128 mag_hi128(const Interval128& c) noexcept {
    return (-c.lo > c.hi) ? -c.lo : c.hi;
}

__float128 up_pow128(int R, int exp) {
    if (R < 1 || exp < 0) fail("invalid up_pow128 arguments");
    __float128 acc = 1, base = static_cast<__float128>(R);
    for (int k = 0; k < exp; ++k) acc = up_mul128(acc, base);
    return acc;
}

__float128 down_pow128(int R, int exp) {
    if (R < 1 || exp < 0) fail("invalid down_pow128 arguments");
    __float128 acc = 1, base = static_cast<__float128>(R);
    for (int k = 0; k < exp; ++k) acc = down_mul128(acc, base);
    return acc;
}

struct EvalSeries64 {
    std::vector<Poly> deriv_polys;
    std::vector<Interval> deriv_rems;

    Interval eval_deriv(size_t m, const Interval& t) const {
        if (m >= deriv_polys.size()) fail("EvalSeries64 derivative order out of range");
        if (t.lo < 0.0 || t.hi > 1.0) fail("EvalSeries64 domain t out of [0, 1]");
        return poly_eval_1d(deriv_polys[m], t) + deriv_rems[m];
    }

    Dual2 eval_mid_dual_t(size_t m, const Interval& tm) const {
        return Dual2(eval_deriv(m, tm), eval_deriv(m + 1, tm), Interval(0.0));
    }

    Jet2 eval_jet_t(size_t m, const Interval& t_iv) const {
        Interval tm = Interval::point(t_iv.mid());
        Interval dt = t_iv - tm;
        Interval d2v = eval_deriv(m + 2, t_iv);
        Interval d1v = eval_deriv(m + 1, tm) + d2v * dt;
        Interval vv  = eval_deriv(m, tm) + d1v * dt;
        return Jet2(vv, d1v, Interval(0.0), d2v, Interval(0.0), Interval(0.0));
    }
};

/*
 * Weighted-l1 Banach-algebra enclosure of an entire power series:
 *   f(t) = sum_{k=0}^{N-1} p_k t^k + sum_{k=N}^inf e_k t^k
 * with p_k in coeffs[k] (0 <= k < N) and sum_{k=N}^inf |e_k| R^k <= tau (R >= 2).
 */
struct TruncSeries128 {
    Poly128 coeffs;
    __float128 tau = 0;
    int R = 2;

    TruncSeries128() = default;
    TruncSeries128(Poly128 cs, __float128 t_hi, int rad) : coeffs(std::move(cs)), tau(t_hi), R(rad) {
        if (coeffs.empty() || R < 2 || !(tau >= 0)) fail("invalid TruncSeries128 invariant");
    }

    int N() const noexcept { return static_cast<int>(coeffs.size()); }

    static TruncSeries128 exact_poly(const Poly128& p, int N_len, int rad) {
        if (static_cast<int>(p.size()) > N_len || N_len < 1 || rad < 2) {
            fail("exact_poly degree exceeds target TruncSeries128 length");
        }
        Poly128 out(static_cast<size_t>(N_len), Interval128(0));
        for (size_t k = 0; k < p.size(); ++k) out[k] = p[k];
        return TruncSeries128(std::move(out), 0, rad);
    }

    __float128 poly_l1_norm() const {
        __float128 acc = 0, rp = 1, base = static_cast<__float128>(R);
        for (const auto& c : coeffs) {
            acc = up_add128(acc, up_mul128(mag_hi128(c), rp));
            rp = up_mul128(rp, base);
        }
        return acc;
    }

    TruncSeries128 reduce_to(int N_new, int R_new) const {
        const int n_cur = N();
        if (R_new < 2 || R_new > R || N_new < 1 || N_new > n_cur) fail("invalid TruncSeries128::reduce_to");
        Poly128 out(coeffs.begin(), coeffs.begin() + N_new);
        __float128 spilled = 0;
        for (int k = N_new; k < n_cur; ++k) {
            spilled = up_add128(spilled, up_mul128(mag_hi128(coeffs[static_cast<size_t>(k)]), up_pow128(R_new, k)));
        }
        __float128 ratio_num = up_pow128(R_new, n_cur);
        __float128 ratio_den = down_pow128(R, n_cur);
        __float128 scaled_tau = up_div128(up_mul128(ratio_num, tau), ratio_den);
        return TruncSeries128(std::move(out), up_add128(spilled, scaled_tau), R_new);
    }

    TruncSeries128 scale(const Interval128& s) const {
        return TruncSeries128(poly128_scale(coeffs, s), up_mul128(mag_hi128(s), tau), R);
    }

    TruncSeries128 add(const TruncSeries128& o, const Interval128& sb = Interval128(1)) const {
        if (N() != o.N() || R != o.R) fail("TruncSeries128::add dimension/radius mismatch");
        return TruncSeries128(
            poly128_add(coeffs, o.coeffs, sb),
            up_add128(tau, up_mul128(mag_hi128(sb), o.tau)),
            R
        );
    }

    TruncSeries128 mul(const TruncSeries128& o) const {
        if (N() != o.N() || R != o.R) fail("TruncSeries128::mul dimension/radius mismatch");
        const int n_cur = N();
        Poly128 full = poly128_mul(coeffs, o.coeffs);
        __float128 spilled = 0;
        for (int k = n_cur; k < static_cast<int>(full.size()); ++k) {
            spilled = up_add128(spilled, up_mul128(mag_hi128(full[static_cast<size_t>(k)]), up_pow128(R, k)));
        }
        __float128 l1_a = poly_l1_norm();
        __float128 l1_b = o.poly_l1_norm();
        __float128 cross = up_add128(
            up_add128(up_mul128(l1_a, o.tau), up_mul128(tau, l1_b)),
            up_mul128(tau, o.tau)
        );
        Poly128 kept(full.begin(), full.begin() + n_cur);
        return TruncSeries128(std::move(kept), up_add128(spilled, cross), R);
    }

    TruncSeries128 div_one_minus_t() const {
        const int n_cur = N();
        __float128 pad_rad = up_div128(tau, down_pow128(R, n_cur));
        Interval128 pad(-pad_rad, pad_rad);
        Interval128 val_at_1 = pad;
        for (const auto& c : coeffs) val_at_1 += c;
        if (!val_at_1.contains_zero()) {
            fail("TruncSeries128::div_one_minus_t: enclosure at t = 1 does not contain 0");
        }
        Poly128 out(static_cast<size_t>(n_cur));
        for (int j = 0; j < n_cur; ++j) {
            Interval128 s(0);
            for (int k = j + 1; k < n_cur; ++k) s -= coeffs[static_cast<size_t>(k)];
            out[static_cast<size_t>(j)] = s + pad;
        }
        // Tonelli bound: sum_{j>=N} R^j sum_{k>=j+1} |e_k| = sum_{k>=N+1} |e_k| (R^k - R^N)/(R - 1) <= tau / (R - 1).
        __float128 new_tau = up_div128(tau, static_cast<__float128>(R - 1));
        return TruncSeries128(std::move(out), new_tau, R);
    }

    TruncSeries128 deriv_step_R(int R_new) const {
        const int n_cur = N();
        if (!(2 <= R_new && R_new < R && n_cur >= 2)) fail("invalid TruncSeries128::deriv_step_R");
        // Verify k * R_new^{k-1} / R^k is non-increasing for all k >= N:
        if (!(static_cast<int64_t>(n_cur) * static_cast<int64_t>(R - R_new) >= static_cast<int64_t>(R_new))) {
            fail("TruncSeries128::deriv_step_R monotonicity condition N*(R - R_new) >= R_new failed");
        }
        Poly128 out = poly128_deriv(coeffs);
        __float128 num_f = up_mul128(static_cast<__float128>(n_cur), up_pow128(R_new, n_cur - 1));
        __float128 factor = up_div128(num_f, down_pow128(R, n_cur));
        return TruncSeries128(std::move(out), up_mul128(factor, tau), R_new);
    }

    EvalSeries64 to_eval_series(int max_order) const {
        const int n_cur = N();
        if (max_order < 0 || max_order >= n_cur) fail("invalid max_order in to_eval_series");
        EvalSeries64 ev;
        Poly128 cur_p = coeffs;
        __float128 r_pow_lo = down_pow128(R, n_cur);
        for (int m = 0; m <= max_order; ++m) {
            // Verify (k! / (k - m)!) * R^{-k} is non-increasing for all k >= N on |t| <= 1:
            if (!(static_cast<int64_t>(R - 1) * static_cast<int64_t>(n_cur + 1) >= static_cast<int64_t>(R) * static_cast<int64_t>(m))) {
                fail("to_eval_series derivative remainder monotonicity condition failed");
            }
            __float128 fall = 1;
            for (int j = 0; j < m; ++j) {
                fall = up_mul128(fall, static_cast<__float128>(n_cur - j));
            }
            __float128 rem_rad128 = up_div128(up_mul128(fall, tau), r_pow_lo);
            Interval rem64 = Interval128(-rem_rad128, rem_rad128).to_iv64();
            if (!(rem64.lo <= 0.0 && rem64.hi >= 0.0 && rem64.hi < 1e-25)) {
                fail("derived uniform derivative remainder bound failed sanity check");
            }
            ev.deriv_polys.push_back(to_poly64(cur_p));
            ev.deriv_rems.push_back(rem64);
            if (m < max_order) cur_p = poly128_deriv(cur_p);
        }
        return ev;
    }
};

Interval128 bessel_j0_128(const Interval128& x) {
    if (x.lo < 0 || x.hi > 5) fail("bessel_j0_128 domain out of [0, 5]");
    constexpr int K = 30;
    Interval128 u = (Interval128(0.5) * x).sqr();
    // Leibniz alternating remainder check: for u in [0, 25/4], u <= (K + 1)^2 ensures decreasing terms for k >= K.
    if (!(u.hi <= static_cast<__float128>((K + 1) * (K + 1)))) fail("bessel_j0_128 Leibniz monotonicity failed");
    Interval128 sum(0), term(1);
    for (int k = 0; k < K; ++k) {
        if (k % 2 == 0) sum += term;
        else sum -= term;
        Interval128 den = Interval128::from_i64(static_cast<int64_t>(k + 1) * static_cast<int64_t>(k + 1));
        term = (term * u) / den;
    }
    __float128 r = mag_hi128(term);
    return sum + Interval128(-r, r);
}

Interval128 bessel_j1_128(const Interval128& x) {
    if (x.lo < 0 || x.hi > 5) fail("bessel_j1_128 domain out of [0, 5]");
    constexpr int K = 30;
    Interval128 hx = Interval128(0.5) * x;
    Interval128 u = hx.sqr();
    if (!(u.hi <= static_cast<__float128>((K + 1) * (K + 2)))) fail("bessel_j1_128 Leibniz monotonicity failed");
    Interval128 sum(0), term = hx;
    for (int k = 0; k < K; ++k) {
        if (k % 2 == 0) sum += term;
        else sum -= term;
        Interval128 den = Interval128::from_i64(static_cast<int64_t>(k + 1) * static_cast<int64_t>(k + 2));
        term = (term * u) / den;
    }
    __float128 r = mag_hi128(term);
    return sum + Interval128(-r, r);
}

struct RigorousBesselQuotients {
    static constexpr int N_INIT = 44;
    static constexpr int R_INIT = 8;

    Interval128 j01_128, j11_128, gamma_128, delta_128;
    Interval j01, j11, gamma, delta;
    bool has_delta_shift = false;
    TruncSeries128 q_den_ser, q_num_ser, r_w_ser;
    EvalSeries64 q_den, q_num, r_w;

    explicit RigorousBesselQuotients(const Rat& delta_shift_q) {
        Interval128 j01_lo = Interval128::from_dec_str_div_1e30("2404825557695772768621631879326");
        Interval128 j01_hi = Interval128::from_dec_str_div_1e30("2404825557695772768621631879327");
        Interval128 j11_lo = Interval128::from_dec_str_div_1e30("3831705970207512315614435886308");
        Interval128 j11_hi = Interval128::from_dec_str_div_1e30("3831705970207512315614435886309");

        if (!(bessel_j0_128(j01_lo).gt_zero() && bessel_j0_128(j01_hi).lt_zero())) {
            fail("failed to bracket j_{0,1} at 10^{-30} precision");
        }
        if (!(bessel_j1_128(j11_lo).gt_zero() && bessel_j1_128(j11_hi).lt_zero())) {
            fail("failed to bracket j_{1,1} at 10^{-30} precision");
        }

        // First-zero uniqueness on (0, j_{0,1}] and (0, j_{1,1}]:
        for (int k = 0; k < 16; ++k) {
            Interval128 iv(Rat(k, 16).to_iv128().lo, Rat(k + 1, 16).to_iv128().hi);
            if (!bessel_j0_128(iv).gt_zero()) fail("J_0 positivity on [0, 1] failed");
        }
        for (int k = 0; k < 64; ++k) {
            Rat a = Rat(1, 2) + Rat(3 * k, 64);
            Rat b = Rat(1, 2) + Rat(3 * (k + 1), 64);
            if (!bessel_j1_128(Interval128(a.to_iv128().lo, b.to_iv128().hi)).gt_zero()) {
                fail("J_1 positivity on [1/2, 7/2] failed");
            }
        }
        for (int k = 0; k < 16; ++k) {
            Interval128 s0 = Rat(k, 16).to_iv128(), s1 = Rat(k + 1, 16).to_iv128();
            Interval128 base = Rat(7, 2).to_iv128();
            Interval128 span = j11_hi - base;
            Interval128 iv((base + s0 * span).lo, (base + s1 * span).hi);
            if (!bessel_j0_128(iv).lt_zero()) fail("J_0 < 0 monotonicity near j_{1,1} failed");
        }

        j01_128 = Interval128(j01_lo.lo, j01_hi.hi);
        j11_128 = Interval128(j11_lo.lo, j11_hi.hi);
        gamma_128 = (-j11_128 * bessel_j0_128(j11_128)) / (j01_128 * bessel_j1_128(j01_128));
        has_delta_shift = (delta_shift_q.n != 0);
        Interval128 dshift128 = has_delta_shift ? delta_shift_q.to_iv128() : Interval128(0);
        delta_128 = (j11_128.sqr() - j01_128.sqr()) - dshift128;

        j01 = j01_128.to_iv64();
        j11 = j11_128.to_iv64();
        gamma = gamma_128.to_iv64();
        delta = delta_128.to_iv64();
        if (!(gamma.gt_zero() && (j11.sqr() - j01.sqr() - Interval::point(8.0)).gt_zero())) {
            fail("invalid gamma or delta constants");
        }

        Interval128 a0 = (Interval128(0.5) * j01_128).sqr();
        Interval128 a1 = (Interval128(0.5) * j11_128).sqr();
        Interval128 hj11 = Interval128(0.5) * j11_128;

        // Verify geometric ratio <= 1/2 for k >= N_INIT at radius R_INIT:
        __float128 rat0 = up_div128(up_mul128(a0.hi, static_cast<__float128>(R_INIT)),
                                    static_cast<__float128>((N_INIT + 1) * (N_INIT + 1)));
        __float128 rat1 = up_div128(up_mul128(a1.hi, static_cast<__float128>(R_INIT)),
                                    static_cast<__float128>((N_INIT + 1) * (N_INIT + 2)));
        if (!(rat0 <= static_cast<__float128>(0.5) && rat1 <= static_cast<__float128>(0.5))) {
            fail("Bessel base series geometric tail ratio check failed");
        }

        std::vector<Interval128> fac(N_INIT + 2, Interval128(1));
        for (int k = 1; k <= N_INIT + 1; ++k) fac[static_cast<size_t>(k)] = fac[static_cast<size_t>(k - 1)] * Interval128::from_i64(k);

        Poly128 c_den(static_cast<size_t>(N_INIT)), c_num(static_cast<size_t>(N_INIT));
        Interval128 a0p(1), a1p(1);
        for (int k = 0; k < N_INIT; ++k) {
            Interval128 sgn((k & 1) ? -1 : 1);
            c_den[static_cast<size_t>(k)] = (sgn * a0p) / (fac[static_cast<size_t>(k)] * fac[static_cast<size_t>(k)]);
            c_num[static_cast<size_t>(k)] = (hj11 * sgn * a1p) / (fac[static_cast<size_t>(k)] * fac[static_cast<size_t>(k + 1)]);
            a0p = a0p * a0;
            a1p = a1p * a1;
        }
        Interval128 term_den_N = a0p / (fac[static_cast<size_t>(N_INIT)] * fac[static_cast<size_t>(N_INIT)]);
        Interval128 term_num_N = (hj11 * a1p) / (fac[static_cast<size_t>(N_INIT)] * fac[static_cast<size_t>(N_INIT + 1)]);
        __float128 r_init_N = up_pow128(R_INIT, N_INIT);
        __float128 tau_den = up_mul128(static_cast<__float128>(2), up_mul128(mag_hi128(term_den_N), r_init_N));
        __float128 tau_num = up_mul128(static_cast<__float128>(2), up_mul128(mag_hi128(term_num_N), r_init_N));

        TruncSeries128 s_den(std::move(c_den), tau_den, R_INIT);
        TruncSeries128 s_num(std::move(c_num), tau_num, R_INIT);
        q_den_ser = s_den.div_one_minus_t();
        q_num_ser = s_num.div_one_minus_t();

        TruncSeries128 t_ser = TruncSeries128::exact_poly({Interval128(0), Interval128(1)}, N_INIT, R_INIT);
        TruncSeries128 d_nw = q_den_ser.mul(q_den_ser).scale(gamma_128.sqr()).add(
            t_ser.mul(q_num_ser.mul(q_num_ser)), Interval128(-1)
        );
        // Sequential double division by (1 - t) checks both N_w(1) = 0 and (N_w/(1-t))(1) = -N_w'(1) = 0:
        r_w_ser = d_nw.div_one_minus_t().div_one_minus_t();

        q_den = q_den_ser.to_eval_series(5);
        q_num = q_num_ser.to_eval_series(5);
        r_w   = r_w_ser.to_eval_series(4);
    }
};

using ChebMat = std::vector<std::vector<Interval>>;

ChebMat precompute_cheb_triangle(int deg_max, const std::vector<Interval>& coeffs, size_t offset = 0) {
    size_t need = static_cast<size_t>((deg_max + 1) * (deg_max + 2) / 2);
    if (coeffs.size() < offset + need) fail("insufficient Chebyshev coefficient vector length");
    ChebMat mat(deg_max + 1, std::vector<Interval>(deg_max + 1, Interval(0.0)));
    size_t idx = offset;
    for (int d = 0; d <= deg_max; ++d)
        for (int a = 0; a <= d; ++a) mat[a][d - a] = coeffs[idx++];
    return mat;
}

template <typename T>
struct BivarChebVal {
    T P, Px, Pz, Pxx, Pzz;
};

void build_tight_cheb_1d(
    const Interval& v_iv,
    int deg,
    Interval* T0_out,
    Interval* T1_out,
    Interval* T2_out,
    Interval* T3_out,
    Interval* T4_out
) {
    auto raw_cheb = [&](const Interval& v, Interval* T0, Interval* T1, Interval* T2, Interval* T3, Interval* T4, Interval* T5) {
        Interval s = 2.0 * v - Interval(1.0);
        Interval two_s = 2.0 * s;
        for (int k = 0; k <= 1; ++k) {
            T0[k] = (k == 0) ? Interval(1.0) : s;
            T1[k] = (k == 0) ? Interval(0.0) : Interval(2.0);
            T2[k] = Interval(0.0); T3[k] = Interval(0.0); T4[k] = Interval(0.0); T5[k] = Interval(0.0);
        }
        for (int k = 2; k <= deg; ++k) {
            T0[k] = two_s * T0[k - 1] - T0[k - 2];
            T1[k] = 4.0 * T0[k - 1] + two_s * T1[k - 1] - T1[k - 2];
            T2[k] = 8.0 * T1[k - 1] + two_s * T2[k - 1] - T2[k - 2];
            T3[k] = 12.0 * T2[k - 1] + two_s * T3[k - 1] - T3[k - 2];
            T4[k] = 16.0 * T3[k - 1] + two_s * T4[k - 1] - T4[k - 2];
            T5[k] = 20.0 * T4[k - 1] + two_s * T5[k - 1] - T5[k - 2];
        }
    };

    if (v_iv.lo == v_iv.hi) {
        Interval dummy5[16];
        raw_cheb(v_iv, T0_out, T1_out, T2_out, T3_out, T4_out, dummy5);
        return;
    }
    Interval vm = Interval::point(v_iv.mid());
    Interval dv = v_iv - vm;
    Interval Tm[16], T1m[16], T2m[16], T3m[16], T4m[16], T5m[16];
    Interval Tiv[16], T1iv[16], T2iv[16], T3iv[16], T4iv[16], T5iv[16];
    raw_cheb(vm, Tm, T1m, T2m, T3m, T4m, T5m);
    raw_cheb(v_iv, Tiv, T1iv, T2iv, T3iv, T4iv, T5iv);
    for (int k = 0; k <= deg; ++k) {
        T4_out[k] = T4m[k] + T5iv[k] * dv;
        T3_out[k] = T3m[k] + T4_out[k] * dv;
        T2_out[k] = T2m[k] + T3_out[k] * dv;
        T1_out[k] = T1m[k] + T2_out[k] * dv;
        T0_out[k] = Tm[k] + T1_out[k] * dv;
    }
}

BivarChebVal<Dual2> eval_bivar_cheb(const ChebMat& mat, const Dual2& x, const Dual2& z, bool need_d2) {
    const int deg = static_cast<int>(mat.size()) - 1;
    if (deg >= 16) fail("degree >= 16 not supported");
    Interval Tx[16], Txd[16], Txdd[16], Txddd[16], Tx4[16];
    Interval Tz[16], Tzd[16], Tzdd[16], Tzddd[16], Tz4[16];
    build_tight_cheb_1d(x.v, deg, Tx, Txd, Txdd, Txddd, Tx4);
    build_tight_cheb_1d(z.v, deg, Tz, Tzd, Tzdd, Tzddd, Tz4);

    Interval P(0.0), Px(0.0), Pz(0.0), Pxx(0.0), Pxz(0.0), Pzz(0.0);
    Interval Pxxx(0.0), Pxxz(0.0), Pxzz(0.0), Pzzz(0.0);
    for (int a = 0; a <= deg; ++a) {
        const auto& row = mat[a];
        Interval sv(0.0), sz(0.0), szz(0.0), szzz(0.0);
        for (int b = 0; b <= deg - a; ++b) {
            const Interval& c = row[b];
            sv += c * Tz[b];
            sz += c * Tzd[b];
            szz += c * Tzdd[b];
            if (need_d2) szzz += c * Tzddd[b];
        }
        P += Tx[a] * sv;
        Px += Txd[a] * sv;
        Pz += Tx[a] * sz;
        Pxx += Txdd[a] * sv;
        Pxz += Txd[a] * sz;
        Pzz += Tx[a] * szz;
        if (need_d2) {
            Pxxx += Txddd[a] * sv;
            Pxxz += Txdd[a] * sz;
            Pxzz += Txd[a] * szz;
            Pzzz += Tx[a] * szzz;
        }
    }
    auto mk = [&](const Interval& v, const Interval& fx, const Interval& fz) {
        return Dual2(v, fx * x.d1 + fz * z.d1, fx * x.d2 + fz * z.d2);
    };
    BivarChebVal<Dual2> out;
    out.P = mk(P, Px, Pz);
    out.Px = mk(Px, Pxx, Pxz);
    out.Pz = mk(Pz, Pxz, Pzz);
    if (need_d2) {
        out.Pxx = mk(Pxx, Pxxx, Pxxz);
        out.Pzz = mk(Pzz, Pxzz, Pzzz);
    }
    return out;
}

BivarChebVal<Jet2> eval_bivar_cheb(const ChebMat& mat, const Jet2& x, const Jet2& z, bool need_d2) {
    const int deg = static_cast<int>(mat.size()) - 1;
    if (deg >= 16) fail("degree >= 16 not supported");

    Interval xm = Interval::point(x.v.mid());
    Interval zm = Interval::point(z.v.mid());
    Interval dx = x.v - xm;
    Interval dz = z.v - zm;

    Interval Txm[16], Txdm[16], Txddm[16], Txdddm[16], Tx4m[16];
    Interval Tzm[16], Tzdm[16], Tzddm[16], Tzdddm[16], Tz4m[16];
    build_tight_cheb_1d(xm, deg, Txm, Txdm, Txddm, Txdddm, Tx4m);
    build_tight_cheb_1d(zm, deg, Tzm, Tzdm, Tzddm, Tzdddm, Tz4m);

    Interval Tx[16], Txd[16], Txdd[16], Txddd[16], Tx4[16];
    Interval Tz[16], Tzd[16], Tzdd[16], Tzddd[16], Tz4[16];
    build_tight_cheb_1d(x.v, deg, Tx, Txd, Txdd, Txddd, Tx4);
    build_tight_cheb_1d(z.v, deg, Tz, Tzd, Tzdd, Tzddd, Tz4);

    Interval Pm(0.0), Pxm(0.0), Pzm(0.0), Pxxm(0.0), Pxzm(0.0), Pzzm(0.0);
    Interval Px(0.0), Pz(0.0), Pxx(0.0), Pxz(0.0), Pzz(0.0);
    Interval Pxxx(0.0), Pxxz(0.0), Pxzz(0.0), Pzzz(0.0);
    Interval P4x(0.0), P3xz(0.0), P2x2z(0.0), Px3z(0.0), P4z(0.0);

    for (int a = 0; a <= deg; ++a) {
        const auto& row = mat[a];
        Interval svm(0.0), szm(0.0), szzm(0.0);
        Interval sv(0.0), sz(0.0), szz(0.0), szzz(0.0), s4z(0.0);
        for (int b = 0; b <= deg - a; ++b) {
            const Interval& c = row[b];
            svm += c * Tzm[b];
            szm += c * Tzdm[b];
            szzm += c * Tzddm[b];
            sv += c * Tz[b];
            sz += c * Tzd[b];
            szz += c * Tzdd[b];
            szzz += c * Tzddd[b];
            if (need_d2) s4z += c * Tz4[b];
        }
        Pm += Txm[a] * svm;
        Pxm += Txdm[a] * svm;
        Pzm += Txm[a] * szm;
        Pxxm += Txddm[a] * svm;
        Pxzm += Txdm[a] * szm;
        Pzzm += Txm[a] * szzm;

        Px += Txd[a] * sv;
        Pz += Tx[a] * sz;
        Pxx += Txdd[a] * sv;
        Pxz += Txd[a] * sz;
        Pzz += Tx[a] * szz;
        Pxxx += Txddd[a] * sv;
        Pxxz += Txdd[a] * sz;
        Pxzz += Txd[a] * szz;
        Pzzz += Tx[a] * szzz;
        if (need_d2) {
            P4x += Tx4[a] * sv;
            P3xz += Txddd[a] * sz;
            P2x2z += Txdd[a] * szz;
            Px3z += Txd[a] * szzz;
            P4z += Tx[a] * s4z;
        }
    }

    Interval P_iv = Pm + Px * dx + Pz * dz;
    Interval Px_iv = Pxm + Pxx * dx + Pxz * dz;
    Interval Pz_iv = Pzm + Pxz * dx + Pzz * dz;
    Interval Pxx_iv = Pxxm + Pxxx * dx + Pxxz * dz;
    Interval Pxz_iv = Pxzm + Pxxz * dx + Pxzz * dz;
    Interval Pzz_iv = Pzzm + Pxzz * dx + Pzzz * dz;

    Interval x1_2 = x.d1.sqr(), x2_2 = x.d2.sqr(), z1_2 = z.d1.sqr(), z2_2 = z.d2.sqr();
    Interval x1z1_2 = 2.0 * (x.d1 * z.d1), x2z2_2 = 2.0 * (x.d2 * z.d2);
    Interval x1x2 = x.d1 * x.d2, z1z2 = z.d1 * z.d2, xz_cross = x.d1 * z.d2 + x.d2 * z.d1;

    auto mk_jet = [&](const Interval& fv, const Interval& fx, const Interval& fz,
                      const Interval& fxx, const Interval& fxz, const Interval& fzz) {
        return Jet2(
            fv,
            fx * x.d1 + fz * z.d1,
            fx * x.d2 + fz * z.d2,
            fxx * x1_2 + fxz * x1z1_2 + fzz * z1_2 + fx * x.d11 + fz * z.d11,
            fxx * x1x2 + fxz * xz_cross + fzz * z1z2 + fx * x.d12 + fz * z.d12,
            fxx * x2_2 + fxz * x2z2_2 + fzz * z2_2 + fx * x.d22 + fz * z.d22
        );
    };

    BivarChebVal<Jet2> out;
    out.P = mk_jet(P_iv, Px_iv, Pz_iv, Pxx_iv, Pxz_iv, Pzz_iv);
    out.Px = mk_jet(Px_iv, Pxx_iv, Pxz_iv, Pxxx, Pxxz, Pxzz);
    out.Pz = mk_jet(Pz_iv, Pxz_iv, Pzz_iv, Pxxz, Pxzz, Pzzz);
    if (need_d2) {
        out.Pxx = mk_jet(Pxx_iv, Pxxx, Pxxz, P4x, P3xz, P2x2z);
        out.Pzz = mk_jet(Pzz_iv, Pxzz, Pzzz, P2x2z, Px3z, P4z);
    }
    return out;
}

struct Box2D {
    Rat xa, xb, ya, yb;
    int depth;
};

template <typename MidDualFn, typename BoxJetFn>
std::pair<int64_t, double> adaptive_verify_2d_jet2(
    const std::string& label,
    MidDualFn&& eval_mid_dual_fn,
    BoxJetFn&& eval_box_jet_fn,
    int init_nx = 16,
    int init_ny = 16,
    int max_depth = 44,
    int64_t max_boxes = 1000000
) {
    std::vector<Box2D> stack;
    stack.reserve(4096);
    for (int i = 0; i < init_nx; ++i)
        for (int j = 0; j < init_ny; ++j)
            stack.push_back(Box2D{Rat(i, init_nx), Rat(i + 1, init_nx), Rat(j, init_ny), Rat(j + 1, init_ny), 0});

    int64_t leaves = 0, visited = 0;
    double min_lower = std::numeric_limits<double>::infinity();

    while (!stack.empty()) {
        if (++visited > max_boxes) fail(label + ": exceeded max_boxes without certifying positivity");
        Box2D b = stack.back();
        stack.pop_back();

        Rat xm = (b.xa + b.xb).half();
        Rat ym = (b.ya + b.yb).half();
        Interval xm_iv = xm.to_iv();
        Interval ym_iv = ym.to_iv();

        Dual2 md = eval_mid_dual_fn(xm, ym, xm_iv, ym_iv);
        if (md.v.lt_zero()) {
            std::ostringstream oss;
            oss << label << ": refuted at midpoint (" << xm.n << "/" << xm.d << ", " << ym.n << "/" << ym.d
                << "), val=[" << md.v.lo << ", " << md.v.hi << "]";
            fail(oss.str());
        }

        Interval x_iv(b.xa.to_iv().lo, b.xb.to_iv().hi);
        Interval y_iv(b.ya.to_iv().lo, b.yb.to_iv().hi);
        bool certified = false;
        double cert_lo = 0.0;
        Interval::allow_bisect_on_zero_div = true;
        try {
            Jet2 bj = eval_box_jet_fn(b.xa, b.xb, x_iv, b.ya, b.yb, y_iv);
            Interval::allow_bisect_on_zero_div = false;
            Interval dx = x_iv - xm_iv;
            Interval dy = y_iv - ym_iv;
            Interval mvt1 = md.v + bj.d1 * dx + bj.d2 * dy;
            Interval tay2 = md.v + md.d1 * dx + md.d2 * dy
                            + 0.5 * bj.d11 * dx.sqr() + bj.d12 * (dx * dy) + 0.5 * bj.d22 * dy.sqr();
            Interval enc = bj.v.intersect(mvt1).intersect(tay2);
            if (enc.gt_zero()) {
                certified = true;
                cert_lo = enc.lo;
            }
        } catch (const Interval::NeedsBisect&) {
            Interval::allow_bisect_on_zero_div = false;
        }

        if (certified) {
            ++leaves;
            if (cert_lo < min_lower) min_lower = cert_lo;
            continue;
        }
        if (b.depth >= max_depth) fail(label + ": reached max_depth without certifying positivity");
        if ((b.xb - b.xa) >= (b.yb - b.ya)) {
            stack.push_back(Box2D{b.xa, xm, b.ya, b.yb, b.depth + 1});
            stack.push_back(Box2D{xm, b.xb, b.ya, b.yb, b.depth + 1});
        } else {
            stack.push_back(Box2D{b.xa, b.xb, b.ya, ym, b.depth + 1});
            stack.push_back(Box2D{b.xa, b.xb, ym, b.yb, b.depth + 1});
        }
    }
    return {leaves, min_lower};
}

EvalSeries64 build_kb_numerator_quotient(
    const RigorousBesselQuotients& bq,
    const Poly128& c_p1,
    const Interval128& pa_const,
    const Poly128& c_pa
) {
    if (bq.has_delta_shift) {
        fail("tampered delta_shift violates exact O(h^1) boundary identity B(1) = 0 in Regime I");
    }
    constexpr int N4 = RigorousBesselQuotients::N_INIT - 2;
    constexpr int N_NB = RigorousBesselQuotients::N_INIT - 3;
    constexpr int R_NB = 2;

    // Step radii 8 -> 6 -> 4 for 2nd derivatives q_den'', q_num'', and 4 -> 2 for M_K0':
    TruncSeries128 qdd_6 = bq.q_den_ser.deriv_step_R(6);
    TruncSeries128 qd2_4 = qdd_6.deriv_step_R(4);
    TruncSeries128 qnd_6 = bq.q_num_ser.deriv_step_R(6);
    TruncSeries128 qn2_4 = qnd_6.deriv_step_R(4);

    TruncSeries128 qd_4  = bq.q_den_ser.reduce_to(N4, 4);
    TruncSeries128 qdd_4 = qdd_6.reduce_to(N4, 4);
    TruncSeries128 rw_4  = bq.r_w_ser.reduce_to(N4, 4);
    TruncSeries128 u_4   = TruncSeries128::exact_poly({Interval128(1), Interval128(-1)}, N4, 4);
    TruncSeries128 F_num_4 = qd_4.scale(Interval128(-1)).add(u_4.mul(qdd_4));
    TruncSeries128 M_K0_4  = rw_4.mul(F_num_4);
    TruncSeries128 M_K0_d  = M_K0_4.deriv_step_R(R_NB);

    TruncSeries128 qd    = bq.q_den_ser.reduce_to(N_NB, R_NB);
    TruncSeries128 qdd   = qdd_6.reduce_to(N_NB, R_NB);
    TruncSeries128 qd2   = qd2_4.reduce_to(N_NB, R_NB);
    TruncSeries128 qn    = bq.q_num_ser.reduce_to(N_NB, R_NB);
    TruncSeries128 qnd   = qnd_6.reduce_to(N_NB, R_NB);
    TruncSeries128 qn2   = qn2_4.reduce_to(N_NB, R_NB);
    TruncSeries128 rw    = bq.r_w_ser.reduce_to(N_NB, R_NB);
    TruncSeries128 F_num = F_num_4.reduce_to(N_NB, R_NB);
    TruncSeries128 M_K0  = M_K0_4.reduce_to(N_NB, R_NB);

    Poly128 u_poly = {Interval128(1), Interval128(-1)};
    Poly128 t_poly = {Interval128(0), Interval128(1)};
    TruncSeries128 u_s = TruncSeries128::exact_poly(u_poly, N_NB, R_NB);
    TruncSeries128 t_s = TruncSeries128::exact_poly(t_poly, N_NB, R_NB);
    Interval128 g2 = bq.gamma_128.sqr();

    TruncSeries128 qd_sq = qd.mul(qd);
    TruncSeries128 qd_3  = qd_sq.mul(qd);

    TruncSeries128 n1 = qnd.mul(qd).add(qn.mul(qdd), Interval128(-1));
    TruncSeries128 p_plus_tpd_num = qn.mul(qd).add(t_s.mul(n1));
    TruncSeries128 term_W1 = n1.mul(p_plus_tpd_num).scale(Interval128(4));
    TruncSeries128 term_Fd = qn.mul(qn).mul(qd_sq).scale(-bq.delta_128);

    TruncSeries128 n1d = qn2.mul(qd).add(qn.mul(qd2), Interval128(-1));
    TruncSeries128 n2  = n1d.mul(qd).add(n1.mul(qdd), Interval128(-2));
    TruncSeries128 pd2_plus_ppdd = n1.mul(n1).add(qn.mul(n2));
    TruncSeries128 term_2gpp = qn.mul(n1).mul(qd).scale(Interval128(-8)).add(
        t_s.mul(pd2_plus_ppdd).scale(Interval128(-4))
    );

    TruncSeries128 K0d_num = M_K0_d.mul(qd).add(M_K0.mul(qdd), Interval128(-3));
    TruncSeries128 u0_td_D = M_K0.mul(qd).scale(Interval128(-1)).add(u_s.mul(K0d_num));
    TruncSeries128 term_u0 = u0_td_D.scale(Interval128(4)).add(rw.mul(F_num.mul(F_num)).scale(Interval128(4)));

    Poly128 P1_d = poly128_deriv(c_p1);
    Poly128 u2_poly = poly128_mul(u_poly, u_poly);
    Poly128 g1_p = poly128_mul(u2_poly, c_p1);
    Poly128 g1d_p = poly128_deriv(g1_p);
    Poly128 g1dd_p = poly128_deriv(g1d_p);
    Poly128 J1_p = poly128_add(
        poly128_mul({Interval128(1), Interval128(-3)}, c_p1),
        poly128_mul({Interval128(0), Interval128(1), Interval128(-1)}, P1_d)
    );
    Poly128 g1_comb = poly128_add(poly128_scale(g1d_p, Interval128(-6)),
                                  poly128_scale(poly128_mul(t_poly, g1dd_p), Interval128(-2)));
    TruncSeries128 s1w1_qd = TruncSeries128::exact_poly(g1_comb, N_NB, R_NB).mul(qd).add(
        F_num.mul(TruncSeries128::exact_poly(J1_p, N_NB, R_NB)).scale(Interval128(-4))
    );
    TruncSeries128 term_w1 = s1w1_qd.mul(qd_3).scale(g2);
    TruncSeries128 S1_D = term_W1.add(term_Fd).add(term_2gpp).add(term_u0).add(term_w1);

    Poly128 PA_p = poly128_add({pa_const}, poly128_mul(u_poly, c_pa));
    Poly128 A_p = poly128_mul(u_poly, PA_p);
    Poly128 Ad_p = poly128_deriv(A_p);
    Poly128 a_comb = poly128_add(poly128_scale(A_p, Interval128(4)),
                                 poly128_scale(poly128_mul(t_poly, Ad_p), Interval128(2)));
    TruncSeries128 sub_qd = TruncSeries128::exact_poly(a_comb, N_NB, R_NB).mul(qd).add(
        t_s.mul(F_num).mul(TruncSeries128::exact_poly(PA_p, N_NB, R_NB)).scale(Interval128(4))
    );
    TruncSeries128 NB = S1_D.add(sub_qd.mul(qd_3).scale(-g2)).scale(Interval128(0.5));
    // Checks N_B(1) = 0 enclosure and propagates exact (R = 2)-weighted l1 tail through (1 - t) division and d0..d2:
    return NB.div_one_minus_t().to_eval_series(2);
}

struct JsonVal {
    enum Kind { OBJ, ARR, STR, INT } kind = INT;
    std::map<std::string, JsonVal> obj;
    std::vector<JsonVal> arr;
    std::string str;
    int64_t i64 = 0;

    const JsonVal& at(const std::string& k) const {
        if (kind != OBJ) fail("JSON expected object");
        auto it = obj.find(k);
        if (it == obj.end()) fail("JSON missing key: " + k);
        return it->second;
    }
    int64_t as_int() const {
        if (kind != INT) fail("JSON expected integer");
        return i64;
    }
    const std::string& as_str() const {
        if (kind != STR) fail("JSON expected string");
        return str;
    }
    const std::vector<JsonVal>& as_arr() const {
        if (kind != ARR) fail("JSON expected array");
        return arr;
    }
    std::vector<int64_t> as_int_vec() const {
        const auto& a = as_arr();
        std::vector<int64_t> out;
        out.reserve(a.size());
        for (const auto& v : a) out.push_back(v.as_int());
        return out;
    }
};

struct JsonParser {
    const std::string& s;
    size_t pos = 0;

    void ws() { while (pos < s.size() && std::isspace(static_cast<unsigned char>(s[pos]))) ++pos; }
    char peek() { ws(); if (pos >= s.size()) fail("unexpected EOF in JSON"); return s[pos]; }
    void expect(char c) { if (peek() != c) fail(std::string("JSON expected '") + c + "'"); ++pos; }
    std::string parse_str() {
        expect('"');
        std::string out;
        while (pos < s.size() && s[pos] != '"') {
            if (s[pos] == '\\') { ++pos; if (pos >= s.size()) fail("unterminated escape in JSON"); }
            out.push_back(s[pos++]);
        }
        if (pos >= s.size()) fail("unterminated JSON string");
        ++pos;
        return out;
    }
    JsonVal parse_val() {
        char c = peek();
        if (c == '{') {
            ++pos; JsonVal v; v.kind = JsonVal::OBJ;
            if (peek() == '}') { ++pos; return v; }
            while (true) {
                std::string k = parse_str(); expect(':'); v.obj.emplace(std::move(k), parse_val());
                if (peek() == '}') { ++pos; break; }
                expect(',');
            }
            return v;
        }
        if (c == '[') {
            ++pos; JsonVal v; v.kind = JsonVal::ARR;
            if (peek() == ']') { ++pos; return v; }
            while (true) {
                v.arr.push_back(parse_val());
                if (peek() == ']') { ++pos; break; }
                expect(',');
            }
            return v;
        }
        if (c == '"') { JsonVal v; v.kind = JsonVal::STR; v.str = parse_str(); return v; }
        if (c == '-' || std::isdigit(static_cast<unsigned char>(c))) {
            ws(); bool neg = false;
            if (s[pos] == '-') { neg = true; ++pos; }
            if (pos >= s.size() || !std::isdigit(static_cast<unsigned char>(s[pos]))) fail("invalid integer in JSON");
            int64_t val = 0;
            while (pos < s.size() && std::isdigit(static_cast<unsigned char>(s[pos]))) {
                int d = s[pos++] - '0';
                if (val > (std::numeric_limits<int64_t>::max() - d) / 10) fail("integer overflow in JSON");
                val = val * 10 + d;
            }
            if (pos < s.size() && (s[pos] == '.' || s[pos] == 'e' || s[pos] == 'E')) {
                fail("floating-point literals forbidden in exact rational certificate JSON");
            }
            JsonVal v; v.kind = JsonVal::INT; v.i64 = neg ? -val : val; return v;
        }
        fail("unexpected token in JSON");
    }
};

std::vector<Interval> ints_to_dyadic(const std::vector<int64_t>& v, int64_t denom) {
    std::vector<Interval> out;
    out.reserve(v.size());
    for (int64_t x : v) out.push_back(Interval::from_rat(x, denom));
    return out;
}

Poly128 ints_to_dyadic128(const std::vector<int64_t>& v, int64_t denom) {
    Poly128 out;
    out.reserve(v.size());
    Interval128 d128 = Interval128::from_i64(denom);
    for (int64_t x : v) out.push_back(Interval128::from_i64(x) / d128);
    return out;
}

template <typename T>
struct Regime1Rad {
    T u, u2, p2, Hw0, F, P1, P1d, g1, g1d, g1dd, PA, A, Ad, KB, B, Bd, v0_aniso_u;
};

template <typename T>
Regime1Rad<T> build_regime1_rad(
    const RigorousBesselQuotients& bq,
    const Interval& pa_const,
    const T& t,
    const T& qn, const T& qd, const T& qnd, const T& qdd,
    const T& qn2, const T& qd2, const T& qn3, const T& qd3,
    const T& rw, const T& rwd, const T& rw2,
    const T& P1, const T& P1d, const T& P1dd, const T& P1ddd,
    const T& pa_sub, const T& pa_sub_d, const T& pa_sub_dd,
    const T& qnb_v
) {
    T u = Interval(1.0) - t;
    T u2 = sqr_val(u);
    Interval g2 = bq.gamma.sqr();
    T qd_2 = sqr_val(qd);
    T qd_3 = qd_2 * qd;
    T qd_4 = sqr_val(qd_2);

    T p = qn / (bq.gamma * qd);
    T n1 = qnd * qd - qn * qdd;
    T pd = n1 / (bq.gamma * qd_2);
    T n1d = qn2 * qd - qn * qd2;
    T n1dd = qn3 * qd + qn2 * qdd - qnd * qd2 - qn * qd3;
    T n2 = n1d * qd - 2.0 * n1 * qdd;
    T n2d = n1dd * qd - n1d * qdd - 2.0 * n1 * qd2;
    T pdd = n2 / (bq.gamma * qd_3);
    T pddd = (n2d * qd - 3.0 * n2 * qdd) / (bq.gamma * qd_4);
    T gppp = -6.0 * (sqr_val(pd) + p * pdd) - 2.0 * t * (3.0 * pd * pdd + p * pddd);

    T Hw0 = rw / (g2 * qd_2);
    T Hwd = (rwd * qd - 2.0 * rw * qdd) / (g2 * qd_3);
    T Hwdd = ((rw2 * qd - rwd * qdd - 2.0 * rw * qd2) * qd - 3.0 * (rwd * qd - 2.0 * rw * qdd) * qdd) / (g2 * qd_4);

    T rq = qdd / qd;
    T rqd = (qd2 * qd - sqr_val(qdd)) / qd_2;
    T rqdd = ((qd3 * qd - qdd * qd2) * qd - 2.0 * (qd2 * qd - sqr_val(qdd)) * qdd) / qd_3;
    T F = Interval(-1.0) + u * rq;
    T Fd_t = -rq + u * rqd;
    T Fdd_t = -2.0 * rqd + u * rqdd;

    T K0 = Hw0 * F;
    T K0d = Hwd * F + Hw0 * Fd_t;
    T K0dd = Hwdd * F + 2.0 * Hwd * Fd_t + Hw0 * Fdd_t;
    T u0_tdd = -2.0 * K0d + u * K0dd;
    T q0_radd = 4.0 * (2.0 * K0 * K0d * Hw0 - sqr_val(K0) * Hwd) / sqr_val(Hw0);

    T g1 = u2 * P1;
    T g1d = -2.0 * u * P1 + u2 * P1d;
    T g1dd = 2.0 * P1 - 4.0 * u * P1d + u2 * P1dd;
    T g1ddd = 6.0 * P1d - 6.0 * u * P1dd + u2 * P1ddd;

    T J1_t = (Interval(1.0) - 3.0 * t) * P1 + t * u * P1d;
    T J1_td = -3.0 * P1 + (Interval(2.0) - 5.0 * t) * P1d + t * u * P1dd;
    T S1_w1d = -(8.0 * g1dd + 2.0 * t * g1ddd) - 4.0 * (Fd_t * J1_t + F * J1_td);
    T S1d = 4.0 * pdd * (p + t * pd) + 4.0 * pd * (2.0 * pd + t * pdd) + (-2.0 * bq.delta) * p * pd
            + 2.0 * gppp + 4.0 * u0_tdd + q0_radd + S1_w1d;

    T PA = pa_const + u * pa_sub;
    T PAd = -pa_sub + u * pa_sub_d;
    T PAdd = -2.0 * pa_sub_d + u * pa_sub_dd;
    T A = u * PA;
    T Ad = -PA + u * PAd;
    T Add = -2.0 * PAd + u * PAdd;
    T KB = qnb_v / (g2 * qd_4);
    T B = u * KB;
    T Bd = 0.5 * S1d - 3.0 * Ad - t * Add - 2.0 * (F * PA + t * Fd_t * PA + t * F * PAd);
    T v0_aniso_u = -2.0 * rq + u * (rqd + sqr_val(rq));
    return {u, u2, sqr_val(p), Hw0, F, P1, P1d, g1, g1d, g1dd, PA, A, Ad, KB, B, Bd, v0_aniso_u};
}

std::pair<int64_t, double> verify_regime1_slab(
    const RigorousBesselQuotients& bq,
    const JsonVal& slab,
    int64_t denom
) {
    if (slab.at("h_a_num").as_int() != 0) fail("Regime I slab must start at h_a = 0");
    Interval h1 = Interval::from_rat(slab.at("h_b_num").as_int(), slab.at("h_den").as_int());
    Interval c0_shift = Interval::from_i64(slab.at("c0_shift").as_int());

    int64_t p1_den = slab.at("c_p1_den").as_int();
    auto p1_nums = slab.at("c_p1_num").as_int_vec();
    Poly128 c_p1_128 = ints_to_dyadic128(p1_nums, p1_den);
    Interval128 p1_at_1_128(0);
    for (const auto& c : c_p1_128) p1_at_1_128 += c;
    Interval128 pa_const_128 = Rat(1, 3).to_iv128() + Interval128(2) * p1_at_1_128;
    Interval pa_const = pa_const_128.to_iv64();

    Poly c_p1 = to_poly64(c_p1_128);
    Poly c_p1_d1 = poly_deriv(c_p1);
    Poly c_p1_d2 = poly_deriv(c_p1_d1);
    Poly c_p1_d3 = poly_deriv(c_p1_d2);
    Poly c_p1_d4 = poly_deriv(c_p1_d3);
    Poly c_p1_d5 = poly_deriv(c_p1_d4);

    auto c_pa_nums = slab.at("c_pa").as_int_vec();
    Poly128 c_pa_128 = ints_to_dyadic128(c_pa_nums, denom);
    Poly c_pa = ints_to_dyadic(c_pa_nums, denom);
    auto c_p2 = ints_to_dyadic(slab.at("c_p2").as_int_vec(), denom);
    auto c_k21 = ints_to_dyadic(slab.at("c_k21").as_int_vec(), denom);
    auto c_k22 = ints_to_dyadic(slab.at("c_k22").as_int_vec(), denom);
    Interval alp2 = Interval::from_rat(slab.at("alpha2").as_int(), denom);
    int deg_p2 = static_cast<int>(slab.at("deg_p2").as_int());
    int deg_k2 = static_cast<int>(slab.at("deg_k2").as_int());

    Interval ext_lo = bq.delta - Interval(1.0) - h1 * (bq.delta + Interval(1.0)) - h1.sqr() * alp2.abs_iv();
    Interval asym_lo = bq.delta - h1 * bq.delta - h1.sqr() * alp2.abs_iv();
    if (!(ext_lo.gt_zero() && asym_lo.gt_zero())) fail("Regime I exterior analytical positivity check failed");

    EvalSeries64 q_nb = build_kb_numerator_quotient(bq, c_p1_128, pa_const_128, c_pa_128);
    Poly c_pa_d1 = poly_deriv(c_pa);
    Poly c_pa_d2 = poly_deriv(c_pa_d1);
    Poly c_pa_d3 = poly_deriv(c_pa_d2);
    Poly c_pa_d4 = poly_deriv(c_pa_d3);

    ChebMat mat_p2 = precompute_cheb_triangle(deg_p2, c_p2);
    ChebMat mat_k21 = precompute_cheb_triangle(deg_k2, c_k21);
    ChebMat mat_k22 = precompute_cheb_triangle(deg_k2, c_k22);

    std::map<std::pair<int64_t, int64_t>, Regime1Rad<Dual2>> mid_cache;
    std::map<std::tuple<int64_t, int64_t, int64_t, int64_t>, Regime1Rad<Jet2>> jet_cache;

    auto get_mid = [&](const Rat& tm, const Interval& t) -> const Regime1Rad<Dual2>& {
        auto key = std::make_pair(tm.n, tm.d);
        auto it = mid_cache.find(key);
        if (it != mid_cache.end()) return it->second;
        Dual2 td(t, Interval(1.0), Interval(0.0));
        auto val = build_regime1_rad<Dual2>(
            bq, pa_const, td,
            bq.q_num.eval_mid_dual_t(0, t), bq.q_den.eval_mid_dual_t(0, t),
            bq.q_num.eval_mid_dual_t(1, t), bq.q_den.eval_mid_dual_t(1, t),
            bq.q_num.eval_mid_dual_t(2, t), bq.q_den.eval_mid_dual_t(2, t),
            bq.q_num.eval_mid_dual_t(3, t), bq.q_den.eval_mid_dual_t(3, t),
            bq.r_w.eval_mid_dual_t(0, t), bq.r_w.eval_mid_dual_t(1, t), bq.r_w.eval_mid_dual_t(2, t),
            poly_eval_mid_dual_t(c_p1, c_p1_d1, t), poly_eval_mid_dual_t(c_p1_d1, c_p1_d2, t),
            poly_eval_mid_dual_t(c_p1_d2, c_p1_d3, t), poly_eval_mid_dual_t(c_p1_d3, c_p1_d4, t),
            poly_eval_mid_dual_t(c_pa, c_pa_d1, t), poly_eval_mid_dual_t(c_pa_d1, c_pa_d2, t), poly_eval_mid_dual_t(c_pa_d2, c_pa_d3, t),
            q_nb.eval_mid_dual_t(0, t)
        );
        return mid_cache.emplace(key, std::move(val)).first->second;
    };

    auto get_jet = [&](const Rat& ta, const Rat& tb, const Interval& t_iv) -> const Regime1Rad<Jet2>& {
        auto key = std::make_tuple(ta.n, ta.d, tb.n, tb.d);
        auto it = jet_cache.find(key);
        if (it != jet_cache.end()) return it->second;
        Jet2 tj(t_iv, Interval(1.0), Interval(0.0));
        auto val = build_regime1_rad<Jet2>(
            bq, pa_const, tj,
            bq.q_num.eval_jet_t(0, t_iv), bq.q_den.eval_jet_t(0, t_iv),
            bq.q_num.eval_jet_t(1, t_iv), bq.q_den.eval_jet_t(1, t_iv),
            bq.q_num.eval_jet_t(2, t_iv), bq.q_den.eval_jet_t(2, t_iv),
            bq.q_num.eval_jet_t(3, t_iv), bq.q_den.eval_jet_t(3, t_iv),
            bq.r_w.eval_jet_t(0, t_iv), bq.r_w.eval_jet_t(1, t_iv), bq.r_w.eval_jet_t(2, t_iv),
            poly_eval_jet_t(c_p1, c_p1_d1, c_p1_d2, t_iv), poly_eval_jet_t(c_p1_d1, c_p1_d2, c_p1_d3, t_iv),
            poly_eval_jet_t(c_p1_d2, c_p1_d3, c_p1_d4, t_iv), poly_eval_jet_t(c_p1_d3, c_p1_d4, c_p1_d5, t_iv),
            poly_eval_jet_t(c_pa, c_pa_d1, c_pa_d2, t_iv), poly_eval_jet_t(c_pa_d1, c_pa_d2, c_pa_d3, t_iv), poly_eval_jet_t(c_pa_d2, c_pa_d3, c_pa_d4, t_iv),
            q_nb.eval_jet_t(0, t_iv)
        );
        return jet_cache.emplace(key, std::move(val)).first->second;
    };

    auto eval_mode = [&](int mode, const auto& t, const auto& c, const auto& rad) {
        using T = std::decay_t<decltype(t)>;
        T x2 = t * c;
        T z2 = t * (Interval(1.0) - c);
        T q = x2 - z2;
        if (mode == 0) return eval_bivar_cheb(mat_p2, x2, z2, false).P + c0_shift;
        if (mode == 1) return rad.Hw0;
        if (mode == 2) return rad.Hw0 + h1 * (q * rad.P1 - h1 * c0_shift);

        T q2 = sqr_val(q);
        T K11_r = q * rad.PA - 2.0 * z2 * rad.KB;
        T K12_r = q * rad.PA + 2.0 * x2 * rad.KB;
        T d1_G1 = (3.0 * x2 - z2) * rad.A + 2.0 * x2 * q * rad.Ad - 2.0 * z2 * rad.B - 4.0 * x2 * z2 * rad.Bd;
        T d2_G2 = (x2 - 3.0 * z2) * rad.A + 2.0 * z2 * q * rad.Ad + 2.0 * x2 * rad.B + 4.0 * x2 * z2 * rad.Bd;

        T L_base = (2.0 * rad.g1 + 4.0 * t * rad.g1d + 2.0 * q2 * rad.g1dd)
                   + 4.0 * rad.F * (t * rad.u * rad.P1 + q2 * (-2.0 * rad.P1 + rad.u * rad.P1d))
                   + 4.0 * q2 * rad.u * rad.P1 * rad.v0_aniso_u
                   + (d1_G1 - d2_G2) + 4.0 * rad.F * (x2 * K11_r - z2 * K12_r) + alp2 * (q * rad.p2);

        auto p2b = eval_bivar_cheb(mat_p2, x2, z2, true);
        T dw1 = -2.0 * p2b.P + rad.u * p2b.Px;
        T dw2 = -2.0 * p2b.P + rad.u * p2b.Pz;
        T d11_p2 = (8.0 * x2 - 4.0 * rad.u) * p2b.P - 16.0 * x2 * rad.u * p2b.Px + 2.0 * rad.u2 * (p2b.Px + 2.0 * x2 * p2b.Pxx);
        T d22_p2 = (8.0 * z2 - 4.0 * rad.u) * p2b.P - 16.0 * z2 * rad.u * p2b.Pz + 2.0 * rad.u2 * (p2b.Pz + 2.0 * z2 * p2b.Pzz);

        T L0_val = L_base - 0.5 * (d11_p2 + d22_p2) - 4.0 * rad.F * (x2 * dw1 + z2 * dw2);
        auto k21b = eval_bivar_cheb(mat_k21, x2, z2, false);
        T term_k21 = (-2.0 * x2 + rad.u) * k21b.P + 2.0 * x2 * rad.u * k21b.Px + 4.0 * rad.F * x2 * k21b.P;
        auto k22b = eval_bivar_cheb(mat_k22, x2, z2, false);
        T term_k22 = (-2.0 * z2 + rad.u) * k22b.P + 2.0 * z2 * rad.u * k22b.Pz + 4.0 * rad.F * z2 * k22b.P;
        L0_val = L0_val - term_k21 - term_k22;

        if (mode == 3) return L0_val - (x2 * sqr_val(K11_r) + z2 * sqr_val(K12_r)) / rad.Hw0;

        T L1_val = 0.5 * (d11_p2 - d22_p2) + 4.0 * rad.F * (x2 * dw1 - z2 * dw2)
                   + 4.0 * q * rad.u * p2b.P * rad.v0_aniso_u + term_k21 - term_k22;
        T H_aff_1 = rad.Hw0 + h1 * (q * rad.P1 - h1 * c0_shift);
        T t1_r = (Interval(1.0) - 0.5 * h1) * K11_r + h1 * k21b.P;
        T t2_r = h1 * k21b.P;
        T t3_r = (Interval(1.0) + 0.5 * h1) * K12_r + h1 * k22b.P;
        T t4_r = h1 * k22b.P;
        T num1 = x2 * (sqr_val(t1_r) + sqr_val(t2_r)) + z2 * (sqr_val(t3_r) + (Interval(2.0) + h1) * sqr_val(t4_r));
        return L0_val + h1 * L1_val - num1 / H_aff_1;
    };

    int64_t total_leaves = 0;
    double min_q = std::numeric_limits<double>::infinity();
    for (int mode = 0; mode < 5; ++mode) {
        int nx = (mode < 3) ? 4 : 16;
        auto [lv, mn] = adaptive_verify_2d_jet2(
            "Slab0_mode" + std::to_string(mode),
            [&](const Rat& tm, const Rat&, const Interval& tm_iv, const Interval& cm_iv) {
                return eval_mode(mode, Dual2(tm_iv, Interval(1.0), Interval(0.0)), Dual2(cm_iv, Interval(0.0), Interval(1.0)), get_mid(tm, tm_iv));
            },
            [&](const Rat& ta, const Rat& tb, const Interval& t_iv, const Rat&, const Rat&, const Interval& c_iv) {
                return eval_mode(mode, Jet2(t_iv, Interval(1.0), Interval(0.0)), Jet2(c_iv, Interval(0.0), Interval(1.0)), get_jet(ta, tb, t_iv));
            },
            nx, nx
        );
        total_leaves += lv;
        if (mode >= 3 && mn < min_q) min_q = mn;
    }
    return {total_leaves, min_q};
}

template <typename T>
struct DiskRad {
    T u, u2, p2, W0, W1_rad, Hw0, gp, gpp, K0, u0_t, u0_td;
};

template <typename T>
DiskRad<T> build_disk_rad(
    const RigorousBesselQuotients& bq,
    const T& t,
    const T& qn, const T& qd, const T& qnd, const T& qdd,
    const T& qn2, const T& qd2, const T& rw, const T& rwd
) {
    T u = Interval(1.0) - t;
    T u2 = sqr_val(u);
    Interval g2 = bq.gamma.sqr();
    T qd_2 = sqr_val(qd);
    T qd_3 = qd_2 * qd;
    T p = qn / (bq.gamma * qd);
    T n1 = qnd * qd - qn * qdd;
    T pd = n1 / (bq.gamma * qd_2);
    T n2 = (qn2 * qd - qn * qd2) * qd - 2.0 * n1 * qdd;
    T pdd = n2 / (bq.gamma * qd_3);
    T p2 = sqr_val(p);
    T slope = p + 2.0 * t * pd;
    T W0 = bq.delta * (t * p2) - (p2 + sqr_val(slope));
    T W1_rad = 4.0 * pd * (p + t * pd);
    T Hw0 = rw / (g2 * qd_2);
    T Hwd = (rwd * qd - 2.0 * rw * qdd) / (g2 * qd_3);
    T gp = -p2 - 2.0 * t * p * pd;
    T gpp = -4.0 * p * pd - 2.0 * t * (sqr_val(pd) + p * pdd);
    T rq = qdd / qd;
    T rqd = (qd2 * qd - sqr_val(qdd)) / qd_2;
    T F = Interval(-1.0) + u * rq;
    T Fd_t = -rq + u * rqd;
    T K0 = Hw0 * F;
    T K0d = Hwd * F + Hw0 * Fd_t;
    return {u, u2, p2, W0, W1_rad, Hw0, gp, gpp, K0, u * K0, -K0 + u * K0d};
}

std::pair<int64_t, double> verify_disk_slab(
    const RigorousBesselQuotients& bq,
    int slab_idx,
    const JsonVal& slab,
    int64_t denom
) {
    Interval ha = Interval::from_rat(slab.at("h_a_num").as_int(), slab.at("h_den").as_int());
    Interval hb = Interval::from_rat(slab.at("h_b_num").as_int(), slab.at("h_den").as_int());
    int deg_w = static_cast<int>(slab.at("deg_w").as_int());
    int deg_u = static_cast<int>(slab.at("deg_u").as_int());
    auto cw = ints_to_dyadic(slab.at("cw").as_int_vec(), denom);
    ChebMat mat_w = precompute_cheb_triangle(deg_w, cw, 1);

    struct Ep { Interval h, c1_0, c2_0, alp; ChebMat mat_u1, mat_u2; };
    std::vector<Ep> eps;
    const auto& ep_arr = slab.at("endpoints").as_arr();
    if (ep_arr.size() != 2) fail("expected 2 slab endpoints");
    Interval hs[2] = {ha, hb};
    double min_ext = std::numeric_limits<double>::infinity();
    for (int e = 0; e < 2; ++e) {
        auto cu1 = ints_to_dyadic(ep_arr[e].at("cu1").as_int_vec(), denom);
        auto cu2 = ints_to_dyadic(ep_arr[e].at("cu2").as_int_vec(), denom);
        Interval alp = Interval::from_rat(ep_arr[e].at("alpha").as_int(), denom);
        Interval e1 = bq.delta - Interval(1.0) - (alp - hs[e]).abs_iv();
        Interval e2 = bq.delta - alp.abs_iv();
        if (!(e1.gt_zero() && e2.gt_zero())) fail("Disk slab exterior positivity check failed");
        min_ext = std::min({min_ext, e1.lo, e2.lo});
        eps.push_back(Ep{hs[e], cu1[0], cu2[0], alp, precompute_cheb_triangle(deg_u, cu1, 1), precompute_cheb_triangle(deg_u, cu2, 1)});
    }

    Interval j01_sq = bq.j01.sqr();
    std::map<std::pair<int64_t, int64_t>, DiskRad<Dual2>> mid_cache;
    std::map<std::tuple<int64_t, int64_t, int64_t, int64_t>, DiskRad<Jet2>> jet_cache;

    auto get_mid = [&](const Rat& tm, const Interval& t) -> const DiskRad<Dual2>& {
        auto key = std::make_pair(tm.n, tm.d);
        auto it = mid_cache.find(key);
        if (it != mid_cache.end()) return it->second;
        Dual2 td(t, Interval(1.0), Interval(0.0));
        auto val = build_disk_rad<Dual2>(
            bq, td,
            bq.q_num.eval_mid_dual_t(0, t), bq.q_den.eval_mid_dual_t(0, t),
            bq.q_num.eval_mid_dual_t(1, t), bq.q_den.eval_mid_dual_t(1, t),
            bq.q_num.eval_mid_dual_t(2, t), bq.q_den.eval_mid_dual_t(2, t),
            bq.r_w.eval_mid_dual_t(0, t), bq.r_w.eval_mid_dual_t(1, t)
        );
        return mid_cache.emplace(key, std::move(val)).first->second;
    };

    auto get_jet = [&](const Rat& ta, const Rat& tb, const Interval& t_iv) -> const DiskRad<Jet2>& {
        auto key = std::make_tuple(ta.n, ta.d, tb.n, tb.d);
        auto it = jet_cache.find(key);
        if (it != jet_cache.end()) return it->second;
        Jet2 tj(t_iv, Interval(1.0), Interval(0.0));
        auto val = build_disk_rad<Jet2>(
            bq, tj,
            bq.q_num.eval_jet_t(0, t_iv), bq.q_den.eval_jet_t(0, t_iv),
            bq.q_num.eval_jet_t(1, t_iv), bq.q_den.eval_jet_t(1, t_iv),
            bq.q_num.eval_jet_t(2, t_iv), bq.q_den.eval_jet_t(2, t_iv),
            bq.r_w.eval_jet_t(0, t_iv), bq.r_w.eval_jet_t(1, t_iv)
        );
        return jet_cache.emplace(key, std::move(val)).first->second;
    };

    int64_t total_leaves = 0;
    total_leaves += adaptive_verify_2d_jet2(
        "Slab" + std::to_string(slab_idx) + "_H",
        [&](const Rat& tm, const Rat&, const Interval& t, const Interval& c) {
            Dual2 td(t, Interval(1.0), Interval(0.0)), cd(c, Interval(0.0), Interval(1.0));
            return cw[0] * get_mid(tm, t).Hw0 + eval_bivar_cheb(mat_w, td * cd, td * (Interval(1.0) - cd), false).P;
        },
        [&](const Rat& ta, const Rat& tb, const Interval& t_iv, const Rat&, const Rat&, const Interval& c_iv) {
            Jet2 tj(t_iv, Interval(1.0), Interval(0.0)), cj(c_iv, Interval(0.0), Interval(1.0));
            return cw[0] * get_jet(ta, tb, t_iv).Hw0 + eval_bivar_cheb(mat_w, tj * cj, tj * (Interval(1.0) - cj), false).P;
        },
        4, 4
    ).first;

    double min_e = min_ext;
    for (int e = 0; e < 2; ++e) {
        const Ep& ep = eps[e];
        auto eval_ep = [&](const auto& t, const auto& c, const auto& rad) {
            using T = std::decay_t<decltype(t)>;
            T x2 = t * c;
            T z2 = t * (Interval(1.0) - c);
            T q = x2 - z2;
            auto wb = eval_bivar_cheb(mat_w, x2, z2, true);
            T H_val = cw[0] * rad.Hw0 + wb.P;
            T w_val = rad.u2 * H_val;
            T w11 = cw[0] * (2.0 * rad.gp + 4.0 * x2 * rad.gpp)
                    + ((8.0 * x2 - 4.0 * rad.u) * wb.P - 16.0 * x2 * rad.u * wb.Px + 2.0 * rad.u2 * (wb.Px + 2.0 * x2 * wb.Pxx));
            T w22 = cw[0] * (2.0 * rad.gp + 4.0 * z2 * rad.gpp)
                    + ((8.0 * z2 - 4.0 * rad.u) * wb.P - 16.0 * z2 * rad.u * wb.Pz + 2.0 * rad.u2 * (wb.Pz + 2.0 * z2 * wb.Pzz));
            auto u1b = eval_bivar_cheb(ep.mat_u1, x2, z2, false);
            auto u2b = eval_bivar_cheb(ep.mat_u2, x2, z2, false);
            T K1_r = ep.c1_0 * 2.0 * rad.K0 + u1b.P;
            T dU1 = ep.c1_0 * (2.0 * rad.u0_t + 4.0 * x2 * rad.u0_td) + (-2.0 * x2 + rad.u) * u1b.P + 2.0 * x2 * rad.u * u1b.Px;
            T K2_r = ep.c2_0 * 2.0 * rad.K0 + u2b.P;
            T dU2 = ep.c2_0 * (2.0 * rad.u0_t + 4.0 * z2 * rad.u0_td) + (-2.0 * z2 + rad.u) * u2b.P + 2.0 * z2 * rad.u * u2b.Pz;
            return rad.W0 + ep.h * (q * rad.W1_rad) + ep.alp * (q * rad.p2) - j01_sq * w_val
                   - 0.5 * ((Interval(1.0) - ep.h) * w11 + (Interval(1.0) + ep.h) * w22)
                   - (Interval(1.0) - ep.h) * (dU1 + x2 * sqr_val(K1_r) / H_val)
                   - (Interval(1.0) + ep.h) * (dU2 + z2 * sqr_val(K2_r) / H_val);
        };
        auto [lv, mn] = adaptive_verify_2d_jet2(
            "Slab" + std::to_string(slab_idx) + "_ep" + std::to_string(e),
            [&](const Rat& tm, const Rat&, const Interval& t, const Interval& c) {
                return eval_ep(Dual2(t, Interval(1.0), Interval(0.0)), Dual2(c, Interval(0.0), Interval(1.0)), get_mid(tm, t));
            },
            [&](const Rat& ta, const Rat& tb, const Interval& t_iv, const Rat&, const Rat&, const Interval& c_iv) {
                return eval_ep(Jet2(t_iv, Interval(1.0), Interval(0.0)), Jet2(c_iv, Interval(0.0), Interval(1.0)), get_jet(ta, tb, t_iv));
            },
            16, 16
        );
        total_leaves += lv;
        if (mn < min_e) min_e = mn;
    }
    return {total_leaves, min_e};
}

std::pair<int64_t, double> verify_ellipse_slab(
    const RigorousBesselQuotients& bq,
    int slab_idx,
    const JsonVal& slab,
    int64_t denom
) {
    Rat ha_q(slab.at("h_a_num").as_int(), slab.at("h_den").as_int());
    Rat hb_q(slab.at("h_b_num").as_int(), slab.at("h_den").as_int());
    Rat R1_q(slab.at("R1_num").as_int(), slab.at("R1_den").as_int());
    Rat R2_q(slab.at("R2_num").as_int(), slab.at("R2_den").as_int());
    if (!(R1_q >= R2_q && R2_q > Rat(1, 1))) fail("Ellipse slab requires R1 >= R2 > 1");
    Interval R1 = R1_q.to_iv(), R2 = R2_q.to_iv();
    Interval inv_R1 = 1.0 / R1, inv_R2 = 1.0 / R2;
    Interval inv_R1_2 = inv_R1.sqr(), inv_R2_2 = inv_R2.sqr();
    Interval R1_2 = R1.sqr(), R2_2 = R2.sqr();

    int deg_ew = static_cast<int>(slab.at("deg_ew").as_int());
    int deg_eu = static_cast<int>(slab.at("deg_eu").as_int());
    auto cw = ints_to_dyadic(slab.at("cw").as_int_vec(), denom);
    ChebMat mat_ew = precompute_cheb_triangle(deg_ew, cw, 3);

    struct Ep { Rat hq; Interval h, alp, c1_d[3], c2_d[3]; ChebMat mat_u1, mat_u2; };
    std::vector<Ep> eps;
    const auto& ep_arr = slab.at("endpoints").as_arr();
    if (ep_arr.size() != 2) fail("expected 2 ellipse slab endpoints");
    Rat hqs[2] = {ha_q, hb_q};
    for (int e = 0; e < 2; ++e) {
        auto cu1 = ints_to_dyadic(ep_arr[e].at("cu1").as_int_vec(), denom);
        auto cu2 = ints_to_dyadic(ep_arr[e].at("cu2").as_int_vec(), denom);
        Ep ep;
        ep.hq = hqs[e]; ep.h = hqs[e].to_iv(); ep.alp = Interval::from_rat(ep_arr[e].at("alpha").as_int(), denom);
        for (int k = 0; k < 3; ++k) { ep.c1_d[k] = cu1[k]; ep.c2_d[k] = cu2[k]; }
        ep.mat_u1 = precompute_cheb_triangle(deg_eu, cu1, 3);
        ep.mat_u2 = precompute_cheb_triangle(deg_eu, cu2, 3);
        eps.push_back(std::move(ep));
    }

    double min_all = std::numeric_limits<double>::infinity();
    for (const auto& ep : eps) {
        Interval ea = bq.delta - ep.alp.abs_iv();
        if (!ea.gt_zero()) fail("Ellipse slab asymptotic positivity failed");
        min_all = std::min(min_all, ea.lo);
    }

    constexpr int N_ARC = 512;
    for (int k = 0; k < N_ARC; ++k) {
        Interval c_iv(Rat(k, N_ARC).to_iv().lo, Rat(k + 1, N_ARC).to_iv().hi);
        Interval x2 = R1_2 * c_iv;
        Interval z2 = R2_2 * (Interval(1.0) - c_iv);
        Interval inv_r2 = 1.0 / (x2 + z2);
        Interval qr2 = (x2 - z2) * inv_r2;
        Interval W0_b = bq.delta - inv_r2, W1_b = -qr2 * inv_r2, Fd_b = qr2;
        for (const auto& ep : eps) {
            Interval eb = W0_b + ep.h * W1_b + ep.alp * Fd_b;
            if (!eb.gt_zero()) fail("Ellipse slab 1D boundary positivity check failed");
            min_all = std::min(min_all, eb.lo);
        }
    }

    Interval j01_sq = bq.j01.sqr();
    std::map<std::pair<int64_t, int64_t>, DiskRad<Dual2>> mid_cache;
    std::map<std::tuple<int64_t, int64_t, int64_t, int64_t>, DiskRad<Jet2>> jet_cache;

    auto get_mid = [&](const Rat& tm, const Interval& t) -> const DiskRad<Dual2>& {
        auto key = std::make_pair(tm.n, tm.d);
        auto it = mid_cache.find(key);
        if (it != mid_cache.end()) return it->second;
        Dual2 td(t, Interval(1.0), Interval(0.0));
        auto val = build_disk_rad<Dual2>(
            bq, td,
            bq.q_num.eval_mid_dual_t(0, t), bq.q_den.eval_mid_dual_t(0, t),
            bq.q_num.eval_mid_dual_t(1, t), bq.q_den.eval_mid_dual_t(1, t),
            bq.q_num.eval_mid_dual_t(2, t), bq.q_den.eval_mid_dual_t(2, t),
            bq.r_w.eval_mid_dual_t(0, t), bq.r_w.eval_mid_dual_t(1, t)
        );
        return mid_cache.emplace(key, std::move(val)).first->second;
    };

    auto get_jet = [&](const Rat& ta, const Rat& tb, const Interval& t_iv) -> const DiskRad<Jet2>& {
        auto key = std::make_tuple(ta.n, ta.d, tb.n, tb.d);
        auto it = jet_cache.find(key);
        if (it != jet_cache.end()) return it->second;
        Jet2 tj(t_iv, Interval(1.0), Interval(0.0));
        auto val = build_disk_rad<Jet2>(
            bq, tj,
            bq.q_num.eval_jet_t(0, t_iv), bq.q_den.eval_jet_t(0, t_iv),
            bq.q_num.eval_jet_t(1, t_iv), bq.q_den.eval_jet_t(1, t_iv),
            bq.q_num.eval_jet_t(2, t_iv), bq.q_den.eval_jet_t(2, t_iv),
            bq.r_w.eval_jet_t(0, t_iv), bq.r_w.eval_jet_t(1, t_iv)
        );
        return jet_cache.emplace(key, std::move(val)).first->second;
    };

    int64_t total_leaves = 0;
    auto eval_inner_H = [&](const auto& t, const auto& c, const auto& rad) {
        using T = std::decay_t<decltype(t)>;
        T x2 = t * c, z2 = t * (Interval(1.0) - c);
        T xh = x2 * inv_R1_2, zh = z2 * inv_R2_2;
        T ratio_u2 = sqr_val(rad.u / (Interval(1.0) - (xh + zh)));
        return eval_bivar_cheb(mat_ew, xh, zh, false).P + cw[0] * ratio_u2 * rad.Hw0 + cw[1] * ratio_u2 + cw[2] * ratio_u2 * (x2 - z2);
    };
    total_leaves += adaptive_verify_2d_jet2(
        "Slab" + std::to_string(slab_idx) + "_inner_H",
        [&](const Rat& tm, const Rat&, const Interval& t, const Interval& c) {
            return eval_inner_H(Dual2(t, Interval(1.0), Interval(0.0)), Dual2(c, Interval(0.0), Interval(1.0)), get_mid(tm, t));
        },
        [&](const Rat& ta, const Rat& tb, const Interval& t_iv, const Rat&, const Rat&, const Interval& c_iv) {
            return eval_inner_H(Jet2(t_iv, Interval(1.0), Interval(0.0)), Jet2(c_iv, Interval(0.0), Interval(1.0)), get_jet(ta, tb, t_iv));
        },
        4, 4
    ).first;

    auto eval_outer_H = [&](const auto& s, const auto& c) {
        using T = std::decay_t<decltype(s)>;
        T r_ell_sq = Interval(1.0) / (c * inv_R1_2 + (Interval(1.0) - c) * inv_R2_2);
        T t = Interval(1.0) + s * (r_ell_sq - Interval(1.0));
        return eval_bivar_cheb(mat_ew, (t * c) * inv_R1_2, (t * (Interval(1.0) - c)) * inv_R2_2, false).P;
    };
    total_leaves += adaptive_verify_2d_jet2(
        "Slab" + std::to_string(slab_idx) + "_outer_H",
        [&](const Rat&, const Rat&, const Interval& s, const Interval& c) {
            return eval_outer_H(Dual2(s, Interval(1.0), Interval(0.0)), Dual2(c, Interval(0.0), Interval(1.0)));
        },
        [&](const Rat&, const Rat&, const Interval& s_iv, const Rat&, const Rat&, const Interval& c_iv) {
            return eval_outer_H(Jet2(s_iv, Interval(1.0), Interval(0.0)), Jet2(c_iv, Interval(0.0), Interval(1.0)));
        },
        4, 4
    ).first;

    for (int e = 0; e < 2; ++e) {
        const Ep& ep = eps[e];
        auto eval_inner_ep = [&](const auto& t, const auto& c, const auto& rad) {
            using T = std::decay_t<decltype(t)>;
            T x2 = t * c, z2 = t * (Interval(1.0) - c);
            T xh = x2 * inv_R1_2, zh = z2 * inv_R2_2;
            T ue = Interval(1.0) - (xh + zh), ue2 = sqr_val(ue);
            T ratio_u = rad.u / ue, ratio_u2 = sqr_val(ratio_u);
            T q = x2 - z2;
            auto ewb = eval_bivar_cheb(mat_ew, xh, zh, true);
            T H_val = ewb.P + cw[0] * ratio_u2 * rad.Hw0 + cw[1] * ratio_u2 + cw[2] * ratio_u2 * q;
            T w_val = ue2 * ewb.P + cw[0] * rad.u2 * rad.Hw0 + cw[1] * rad.u2 + cw[2] * rad.u2 * q;
            T w11 = inv_R1_2 * ((8.0 * xh - 4.0 * ue) * ewb.P - 16.0 * xh * ue * ewb.Px + 2.0 * ue2 * (ewb.Px + 2.0 * xh * ewb.Pxx))
                    + cw[0] * (2.0 * rad.gp + 4.0 * x2 * rad.gpp) + cw[1] * (8.0 * x2 - 4.0 * rad.u)
                    + cw[2] * (2.0 * rad.u2 - 4.0 * rad.u * (q + 4.0 * x2) + 8.0 * x2 * q);
            T w22 = inv_R2_2 * ((8.0 * zh - 4.0 * ue) * ewb.P - 16.0 * zh * ue * ewb.Pz + 2.0 * ue2 * (ewb.Pz + 2.0 * zh * ewb.Pzz))
                    + cw[0] * (2.0 * rad.gp + 4.0 * z2 * rad.gpp) + cw[1] * (8.0 * z2 - 4.0 * rad.u)
                    + cw[2] * (-2.0 * rad.u2 - 4.0 * rad.u * (q - 4.0 * z2) + 8.0 * z2 * q);

            auto u2b = eval_bivar_cheb(ep.mat_u2, xh, zh, false);
            T K2_r = inv_R2 * u2b.P + ratio_u * (ep.c2_d[0] * 2.0 * rad.K0 + ep.c2_d[1] + ep.c2_d[2] * q);
            T dU2 = inv_R2 * ((-2.0 * zh + ue) * u2b.P + 2.0 * zh * ue * u2b.Pz)
                    + ep.c2_d[0] * (2.0 * rad.u0_t + 4.0 * z2 * rad.u0_td) + ep.c2_d[1] * (-2.0 * z2 + rad.u)
                    + ep.c2_d[2] * ((x2 - 3.0 * z2) * rad.u - 2.0 * z2 * q);

            T term1(Interval(0.0));
            if (ep.hq != Rat(1, 1)) {
                auto u1b = eval_bivar_cheb(ep.mat_u1, xh, zh, false);
                T K1_r = inv_R1 * u1b.P + ratio_u * (ep.c1_d[0] * 2.0 * rad.K0 + ep.c1_d[1] + ep.c1_d[2] * q);
                T dU1 = inv_R1 * ((-2.0 * xh + ue) * u1b.P + 2.0 * xh * ue * u1b.Px)
                        + ep.c1_d[0] * (2.0 * rad.u0_t + 4.0 * x2 * rad.u0_td) + ep.c1_d[1] * (-2.0 * x2 + rad.u)
                        + ep.c1_d[2] * ((3.0 * x2 - z2) * rad.u - 2.0 * x2 * q);
                term1 = (Interval(1.0) - ep.h) * (dU1 + x2 * sqr_val(K1_r) / H_val);
            }
            return rad.W0 + ep.h * (q * rad.W1_rad) + ep.alp * (q * rad.p2) - j01_sq * w_val
                   - 0.5 * ((Interval(1.0) - ep.h) * w11 + (Interval(1.0) + ep.h) * w22)
                   - term1 - (Interval(1.0) + ep.h) * (dU2 + z2 * sqr_val(K2_r) / H_val);
        };

        auto [lv1, mn1] = adaptive_verify_2d_jet2(
            "Slab" + std::to_string(slab_idx) + "_inner_ep" + std::to_string(e),
            [&](const Rat& tm, const Rat&, const Interval& t, const Interval& c) {
                return eval_inner_ep(Dual2(t, Interval(1.0), Interval(0.0)), Dual2(c, Interval(0.0), Interval(1.0)), get_mid(tm, t));
            },
            [&](const Rat& ta, const Rat& tb, const Interval& t_iv, const Rat&, const Rat&, const Interval& c_iv) {
                return eval_inner_ep(Jet2(t_iv, Interval(1.0), Interval(0.0)), Jet2(c_iv, Interval(0.0), Interval(1.0)), get_jet(ta, tb, t_iv));
            },
            12, 12
        );
        total_leaves += lv1;
        min_all = std::min(min_all, mn1);

        auto eval_outer_ep = [&](const auto& s, const auto& c) {
            using T = std::decay_t<decltype(s)>;
            T inv_rell2 = c * inv_R1_2 + (Interval(1.0) - c) * inv_R2_2;
            T r_ell_sq = Interval(1.0) / inv_rell2;
            T t = Interval(1.0) + s * (r_ell_sq - Interval(1.0));
            T x2 = t * c, z2 = t * (Interval(1.0) - c);
            T xh = x2 * inv_R1_2, zh = z2 * inv_R2_2;
            T ue = (Interval(1.0) - s) * (Interval(1.0) - inv_rell2);
            T ue2 = sqr_val(ue);

            T inv_t = Interval(1.0) / t;
            T qt = (x2 - z2) * inv_t;
            T W0 = bq.delta - inv_t, W1 = -qt * inv_t, Fd = qt;

            auto ewb = eval_bivar_cheb(mat_ew, xh, zh, true);
            T H_val = ewb.P, w_val = ue2 * ewb.P;
            T w11 = inv_R1_2 * ((8.0 * xh - 4.0 * ue) * ewb.P - 16.0 * xh * ue * ewb.Px + 2.0 * ue2 * (ewb.Px + 2.0 * xh * ewb.Pxx));
            T w22 = inv_R2_2 * ((8.0 * zh - 4.0 * ue) * ewb.P - 16.0 * zh * ue * ewb.Pz + 2.0 * ue2 * (ewb.Pz + 2.0 * zh * ewb.Pzz));

            auto u2b = eval_bivar_cheb(ep.mat_u2, xh, zh, false);
            T K2_r = inv_R2 * u2b.P;
            T dU2 = inv_R2 * ((-2.0 * zh + ue) * u2b.P + 2.0 * zh * ue * u2b.Pz);

            T term1(Interval(0.0));
            if (ep.hq != Rat(1, 1)) {
                auto u1b = eval_bivar_cheb(ep.mat_u1, xh, zh, false);
                T K1_r = inv_R1 * u1b.P;
                T dU1 = inv_R1 * ((-2.0 * xh + ue) * u1b.P + 2.0 * xh * ue * u1b.Px);
                term1 = (Interval(1.0) - ep.h) * (dU1 + x2 * sqr_val(K1_r) / H_val);
            }
            return W0 + ep.h * W1 + ep.alp * Fd - j01_sq * w_val
                   - 0.5 * ((Interval(1.0) - ep.h) * w11 + (Interval(1.0) + ep.h) * w22)
                   - term1 - (Interval(1.0) + ep.h) * (dU2 + z2 * sqr_val(K2_r) / H_val);
        };

        auto [lv2, mn2] = adaptive_verify_2d_jet2(
            "Slab" + std::to_string(slab_idx) + "_outer_ep" + std::to_string(e),
            [&](const Rat&, const Rat&, const Interval& s, const Interval& c) {
                return eval_outer_ep(Dual2(s, Interval(1.0), Interval(0.0)), Dual2(c, Interval(0.0), Interval(1.0)));
            },
            [&](const Rat&, const Rat&, const Interval& s_iv, const Rat&, const Rat&, const Interval& c_iv) {
                return eval_outer_ep(Jet2(s_iv, Interval(1.0), Interval(0.0)), Jet2(c_iv, Interval(0.0), Interval(1.0)));
            },
            16, 16
        );
        total_leaves += lv2;
        min_all = std::min(min_all, mn2);
    }
    return {total_leaves, min_all};
}

Rat parse_rat_str(const std::string& s) {
    auto slash = s.find('/');
    if (slash == std::string::npos) return Rat(std::stoll(s), 1);
    return Rat(std::stoll(s.substr(0, slash)), std::stoll(s.substr(slash + 1)));
}

}  // namespace

int main(int argc, char** argv) {
    if (std::fesetround(FE_UPWARD) != 0) fail("std::fesetround(FE_UPWARD) failed");
    verify_directed_rounding_active();

    std::string cert_path;
    std::string tamper_delta_str = "0";
    int tamper_drop_slab = -1;
    int tamper_zero_vf = -1;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--tamper-overclaim-delta") {
            if (i + 1 >= argc) fail("missing value for --tamper-overclaim-delta");
            tamper_delta_str = argv[++i];
        } else if (arg == "--tamper-drop-slab") {
            if (i + 1 >= argc) fail("missing value for --tamper-drop-slab");
            tamper_drop_slab = std::stoi(argv[++i]);
        } else if (arg == "--tamper-zero-vector-field") {
            if (i + 1 >= argc) fail("missing value for --tamper-zero-vector-field");
            tamper_zero_vf = std::stoi(argv[++i]);
        } else if (!arg.empty() && arg[0] == '-') {
            fail("unknown flag: " + arg);
        } else if (cert_path.empty()) {
            cert_path = arg;
        } else {
            fail("unexpected positional argument: " + arg);
        }
    }
    if (cert_path.empty()) fail("usage: verify <certificate_data.json> [flags]");

    std::ifstream ifs(cert_path);
    if (!ifs) fail("cannot open certificate file: " + cert_path);
    std::string content((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
    JsonVal doc = JsonParser{content, 0}.parse_val();

    if (doc.at("format").as_str() != "ppw-planar-barta-slab-cover-v1") fail("unexpected certificate format tag");
    int64_t denom_pow2 = doc.at("denom_pow2").as_int();
    if (denom_pow2 < 1 || denom_pow2 > 52) fail("invalid denom_pow2");
    int64_t denom = int64_t{1} << denom_pow2;

    std::vector<JsonVal> slabs = doc.at("slabs").as_arr();
    if (tamper_drop_slab >= 0 && static_cast<size_t>(tamper_drop_slab) < slabs.size()) {
        slabs.erase(slabs.begin() + tamper_drop_slab);
    }
    if (slabs.empty()) fail("empty slab list");

    Rat cur_h(0, 1);
    for (size_t idx = 0; idx < slabs.size(); ++idx) {
        Rat ha(slabs[idx].at("h_a_num").as_int(), slabs[idx].at("h_den").as_int());
        Rat hb(slabs[idx].at("h_b_num").as_int(), slabs[idx].at("h_den").as_int());
        if (ha != cur_h) fail("h-cover gap or mismatch at slab " + std::to_string(idx));
        if (!(hb > ha)) fail("non-positive slab width at slab " + std::to_string(idx));
        cur_h = hb;
    }
    if (cur_h != Rat(1, 1)) fail("h-cover does not terminate at h = 1");

    if (tamper_zero_vf >= 0 && static_cast<size_t>(tamper_zero_vf) < slabs.size()) {
        JsonVal& sl = slabs[tamper_zero_vf];
        auto zero_arr = [](JsonVal& a) { for (auto& x : a.arr) x.i64 = 0; };
        if (sl.at("kind").as_str() == "regime1_oh2_disk") {
            zero_arr(sl.obj["c_pa"]);
            zero_arr(sl.obj["c_k21"]);
            zero_arr(sl.obj["c_k22"]);
        } else {
            for (auto& ep : sl.obj["endpoints"].arr) {
                zero_arr(ep.obj["cu1"]);
                zero_arr(ep.obj["cu2"]);
            }
        }
    }

    RigorousBesselQuotients bq(parse_rat_str(tamper_delta_str));

    int64_t total_leaves = 0;
    double global_min = std::numeric_limits<double>::infinity();
    for (size_t idx = 0; idx < slabs.size(); ++idx) {
        const auto& sl = slabs[idx];
        const std::string& kind = sl.at("kind").as_str();
        if (idx == 0 && kind != "regime1_oh2_disk") fail("slab 0 must be regime1_oh2_disk covering h -> 0+");
        std::pair<int64_t, double> res;
        if (kind == "regime1_oh2_disk") res = verify_regime1_slab(bq, sl, denom);
        else if (kind == "regime2_disk") res = verify_disk_slab(bq, static_cast<int>(idx), sl, denom);
        else if (kind == "regime2_ellipse") res = verify_ellipse_slab(bq, static_cast<int>(idx), sl, denom);
        else fail("unknown slab kind: " + kind);
        total_leaves += res.first;
        global_min = std::min(global_min, res.second);
        std::cout << "  [PASS] slab=" << idx << " kind=" << std::left << std::setw(16) << kind
                  << " h=[" << sl.at("h_a_num").as_int() << "/" << sl.at("h_den").as_int()
                  << ", " << sl.at("h_b_num").as_int() << "/" << sl.at("h_den").as_int()
                  << "] leaves=" << std::right << std::setw(7) << res.first
                  << " min_lower=" << std::scientific << std::setprecision(3) << res.second << std::fixed << "\n";
    }

    verify_directed_rounding_active();
    Interval two_k2 = 2.0 * (bq.j11.sqr() / bq.j01.sqr());
    std::cout << "CPP_IEEE754_CERTIFIED: PlanarPPW <= 2*j11^2/j01^2 (["
              << std::setprecision(12) << two_k2.lo << ", " << two_k2.hi
              << "]) | slabs=" << slabs.size() << " cover=[0,1] total_leaves=" << total_leaves
              << " min_certified_margin=" << std::scientific << std::setprecision(3) << global_min << "\n";
    return 0;
}
