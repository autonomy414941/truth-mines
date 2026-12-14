// Rigorous C++20 IEEE-754 outward-rounded Filon-Taylor & Self-Certifying Cauchy-Disk Bromwich
// verifier for multi-body Maynard-Tao rational trial lower bounds
// (MultiBody53EnergyCert -> standardMaynardConstant 52 > 39968 / 10000 = 3.9968).
//
// Zero unrounded <cmath> transcendentals (no std::pow, std::exp, std::log, std::sin, std::cos,
// std::hypot) are used anywhere: every interval endpoint, quadrature node/weight product,
// Gauss-Legendre moment defect, Cauchy disk denominator lower bound, and asymptotic tail bound
// is computed with explicit IEEE-754 outward-directed rounding (FE_UPWARD + neg_bar).
//
// Compile: g++ -std=c++20 -O3 -frounding-math verify_multibody53.cpp -o verify_multibody53

#include <algorithm>
#include <array>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

#pragma STDC FENV_ACCESS ON

[[noreturn]] void fail(const std::string& msg) {
    std::cerr << "FAIL: " << msg << "\n";
    std::exit(1);
}

inline double neg_bar(double x) {
#if defined(__GNUC__) || defined(__clang__)
    asm volatile("" : "+x"(x));
#endif
    return -x;
}
inline double add_up(double a, double b) { return a + b; }
inline double add_dn(double a, double b) { return -((neg_bar(a)) + (-b)); }
inline double sub_up(double a, double b) { return a - b; }
inline double sub_dn(double a, double b) { return -((neg_bar(a)) + b); }
inline double mul_up(double a, double b) { return a * b; }
inline double mul_dn(double a, double b) { return -((neg_bar(a)) * b); }
inline double div_up(double a, double b) { return a / b; }
inline double div_dn(double a, double b) { return -((neg_bar(a)) / b); }

inline double pow_up(double base, int exp) {
    if (base < 0.0 || exp < 0) fail("pow_up negative argument");
    double res = 1.0, b = base;
    int e = exp;
    while (e > 0) {
        if (e & 1) res = mul_up(res, b);
        e >>= 1;
        if (e > 0) b = mul_up(b, b);
    }
    return res;
}

inline double pow_dn(double base, int exp) {
    if (base < 0.0 || exp < 0) fail("pow_dn negative argument");
    double res = 1.0, b = base;
    int e = exp;
    while (e > 0) {
        if (e & 1) res = mul_dn(res, b);
        e >>= 1;
        if (e > 0) b = mul_dn(b, b);
    }
    return res;
}

inline double sqrt_up(double s) {
    if (s <= 0.0) return 0.0;
    double r = std::sqrt(s);
    while (mul_dn(r, r) < s) r = std::nextafter(r, INFINITY);
    return r;
}

inline double sqrt_dn(double s) {
    if (s <= 0.0) return 0.0;
    double r = std::sqrt(s);
    while (mul_up(r, r) > s) r = std::nextafter(r, 0.0);
    return r;
}

inline double hypot_up(double x, double y) {
    double ax = std::abs(x), ay = std::abs(y);
    return sqrt_up(add_up(mul_up(ax, ax), mul_up(ay, ay)));
}

inline double hypot_dn(double x, double y) {
    double ax = std::abs(x), ay = std::abs(y);
    return sqrt_dn(add_dn(mul_dn(ax, ax), mul_dn(ay, ay)));
}

struct Iv {
    double lo;
    double hi;
};

inline Iv iv_pt(double v) { return {v, v}; }

inline Iv iv_rat(int64_t num, int64_t den) {
    if (den <= 0) fail("non-positive denominator");
    std::fesetround(FE_UPWARD);
    double n = static_cast<double>(num);
    double d = static_cast<double>(den);
    return {div_dn(n, d), div_up(n, d)};
}

inline Iv operator+(Iv a, Iv b) { return {add_dn(a.lo, b.lo), add_up(a.hi, b.hi)}; }
inline Iv operator-(Iv a, Iv b) { return {sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)}; }
inline Iv operator-(Iv a) { return {-a.hi, -a.lo}; }

inline Iv operator*(Iv a, Iv b) {
    double l1 = mul_dn(a.lo, b.lo), l2 = mul_dn(a.lo, b.hi), l3 = mul_dn(a.hi, b.lo), l4 = mul_dn(a.hi, b.hi);
    double h1 = mul_up(a.lo, b.lo), h2 = mul_up(a.lo, b.hi), h3 = mul_up(a.hi, b.lo), h4 = mul_up(a.hi, b.hi);
    return {std::min({l1, l2, l3, l4}), std::max({h1, h2, h3, h4})};
}

inline Iv operator/(Iv a, Iv b) {
    if (b.lo <= 0.0 && b.hi >= 0.0) fail("interval division by zero-straddling interval");
    if (b.lo > 0.0) {
        double lo = (a.lo >= 0.0) ? div_dn(a.lo, b.hi) : div_dn(a.lo, b.lo);
        double hi = (a.hi >= 0.0) ? div_up(a.hi, b.lo) : div_up(a.hi, b.hi);
        return {lo, hi};
    } else {
        return (-a) / (-b);
    }
}

inline double iv_abs_hi(Iv a) { return std::max(std::abs(a.lo), std::abs(a.hi)); }
inline Iv iv_ball(double rad) {
    if (rad < 0.0 || !std::isfinite(rad)) fail("invalid ball radius");
    return {-rad, rad};
}

static Iv PI_IV;
static Iv LOG2_IV;
constexpr int N_GAUSS = 16;
static const int64_t XG_DYADIC52[N_GAUSS] = {-4455865682148415LL, -4253987721936088LL, -3898456360514114LL, -3402039011981622LL, -2782667224052828LL, -2062724189186524LL, -1268229646355679LL, -427898303900320LL, 427898303900320LL, 1268229646355679LL, 2062724189186524LL, 2782667224052828LL, 3402039011981622LL, 3898456360514114LL, 4253987721936088LL, 4455865682148415LL};
static const int64_t WG_DYADIC52[N_GAUSS] = {122283806088969LL, 280364947212595LL, 428555837754404LL, 561278988505991LL, 673720439490456LL, 761813237714623LL, 822372671952898LL, 853209698650560LL, 853209698650560LL, 822372671952898LL, 761813237714623LL, 673720439490456LL, 561278988505991LL, 428555837754404LL, 280364947212595LL, 122283806088969LL};
static double XG[N_GAUSS];
static double WG[N_GAUSS];
static double GAUSS_MOMENT_DEFECT[2 * N_GAUSS];

void init_constants() {
    std::fesetround(FE_UPWARD);
    auto atan_inv = [](int64_t q) -> Iv {
        Iv x = iv_rat(1, q);
        Iv x2 = x * x, cur = x, acc{0.0, 0.0};
        for (int m = 0; m < 18; ++m) {
            Iv term = cur / iv_pt(static_cast<double>(2 * m + 1));
            acc = (m % 2 == 0) ? (acc + term) : (acc - term);
            cur = cur * x2;
        }
        return acc + iv_ball(iv_abs_hi(cur));
    };
    PI_IV = iv_pt(4.0) * (iv_pt(4.0) * atan_inv(5) - atan_inv(239));

    Iv u = iv_rat(1, 3), u2 = u * u, cur = u, acc{0.0, 0.0};
    for (int m = 0; m < 25; ++m) {
        acc = acc + cur / iv_pt(static_cast<double>(2 * m + 1));
        cur = cur * u2;
    }
    Iv rem = (iv_pt(2.0) * cur) / (iv_pt(51.0) * (iv_pt(1.0) - u2));
    LOG2_IV = iv_pt(2.0) * acc + Iv{0.0, rem.hi};

    constexpr int64_t SCALE52 = 1LL << 52;
    int64_t w_half_sum = 0;
    for (int g = 0; g < N_GAUSS; ++g) {
        XG[g] = std::ldexp(static_cast<double>(XG_DYADIC52[g]), -52);
        WG[g] = std::ldexp(static_cast<double>(WG_DYADIC52[g]), -52);
        if (XG[g] <= -1.0 || XG[g] >= 1.0 || WG[g] <= 0.0) fail("invalid quadrature node/weight");
    }
    for (int g = 0; g < N_GAUSS / 2; ++g) {
        if (XG_DYADIC52[g] != -XG_DYADIC52[N_GAUSS - 1 - g]) fail("asymmetric XG_DYADIC52");
        if (WG_DYADIC52[g] !=  WG_DYADIC52[N_GAUSS - 1 - g]) fail("asymmetric WG_DYADIC52");
        w_half_sum += WG_DYADIC52[g];
    }
    if (w_half_sum != SCALE52) fail("WG_DYADIC52 half-sum != 2^52");

    // Exact big-integer computation of |2/(m+1) - sum_g W_g X_g^m| with outward upward rounding.
    auto big_mul_u64 = [](const std::vector<uint64_t>& a, uint64_t b) {
        std::vector<uint64_t> out(a.size() + 1, 0);
        unsigned __int128 carry = 0;
        for (size_t i = 0; i < a.size(); ++i) {
            unsigned __int128 cur = static_cast<unsigned __int128>(a[i]) * b + carry;
            out[i] = static_cast<uint64_t>(cur);
            carry = cur >> 64;
        }
        out[a.size()] = static_cast<uint64_t>(carry);
        while (out.size() > 1 && out.back() == 0) out.pop_back();
        return out;
    };
    auto big_add_inplace = [](std::vector<uint64_t>& a, const std::vector<uint64_t>& b) {
        if (b.size() > a.size()) a.resize(b.size(), 0);
        unsigned __int128 carry = 0;
        for (size_t i = 0; i < a.size(); ++i) {
            unsigned __int128 bi = (i < b.size()) ? b[i] : 0;
            unsigned __int128 cur = static_cast<unsigned __int128>(a[i]) + bi + carry;
            a[i] = static_cast<uint64_t>(cur);
            carry = cur >> 64;
        }
        if (carry) a.push_back(static_cast<uint64_t>(carry));
    };
    auto big_cmp = [](const std::vector<uint64_t>& a, const std::vector<uint64_t>& b) -> int {
        if (a.size() != b.size()) return (a.size() < b.size()) ? -1 : 1;
        for (size_t i = a.size(); i-- > 0;) if (a[i] != b[i]) return (a[i] < b[i]) ? -1 : 1;
        return 0;
    };
    auto big_sub = [](const std::vector<uint64_t>& a, const std::vector<uint64_t>& b) {
        std::vector<uint64_t> out(a.size(), 0);
        unsigned __int128 borrow = 0;
        for (size_t i = 0; i < a.size(); ++i) {
            unsigned __int128 bi = (i < b.size()) ? b[i] : 0;
            unsigned __int128 ai = a[i];
            if (ai >= bi + borrow) { out[i] = static_cast<uint64_t>(ai - bi - borrow); borrow = 0; }
            else { out[i] = static_cast<uint64_t>((static_cast<unsigned __int128>(1) << 64) + ai - bi - borrow); borrow = 1; }
        }
        while (out.size() > 1 && out.back() == 0) out.pop_back();
        return out;
    };
    GAUSS_MOMENT_DEFECT[0] = 0.0;
    for (int m = 1; m < 2 * N_GAUSS; ++m) {
        if (m % 2 == 1) {
            GAUSS_MOMENT_DEFECT[m] = 0.0;
        } else {
            int bit_pos = 52 * (m + 1) + 1;
            std::vector<uint64_t> num_exact(static_cast<size_t>(bit_pos / 64) + 1, 0);
            num_exact[static_cast<size_t>(bit_pos / 64)] = 1ULL << (bit_pos % 64);
            std::vector<uint64_t> sum_wx{0};
            for (int g = N_GAUSS / 2; g < N_GAUSS; ++g) {
                std::vector<uint64_t> term{static_cast<uint64_t>(WG_DYADIC52[g])};
                uint64_t xg_u = static_cast<uint64_t>(XG_DYADIC52[g]);
                for (int e = 0; e < m; ++e) term = big_mul_u64(term, xg_u);
                big_add_inplace(sum_wx, term);
            }
            std::vector<uint64_t> num_quad = big_mul_u64(sum_wx, static_cast<uint64_t>(2 * (m + 1)));
            std::vector<uint64_t> diff = (big_cmp(num_exact, num_quad) >= 0)
                ? big_sub(num_exact, num_quad) : big_sub(num_quad, num_exact);
            // Upper bound diff <= (top_u64 + 1) * 2^{64 * top_idx}; divide upward by (m+1)*2^{52(m+1)}.
            size_t top_idx = diff.size() - 1;
            double top_hi = (top_idx == 0)
                ? static_cast<double>(diff[0])
                : add_up(static_cast<double>(diff[top_idx]), 1.0);
            double scaled = std::ldexp(top_hi, static_cast<int>(64 * top_idx) - 52 * (m + 1));
            GAUSS_MOMENT_DEFECT[m] = div_up(scaled, static_cast<double>(m + 1));
        }
    }
}

Iv iv_exp_scalar(double x) {
    int k = static_cast<int>(std::floor(x / 0.6931471805599453 + 0.5));
    Iv r = iv_pt(x) - iv_pt(static_cast<double>(k)) * LOG2_IV;
    if (iv_abs_hi(r) > 0.5) fail("exp range reduction exceeded 0.5");
    Iv cur{1.0, 1.0}, acc{1.0, 1.0};
    for (int n = 1; n <= 18; ++n) {
        cur = (cur * r) / iv_pt(static_cast<double>(n));
        acc = acc + cur;
    }
    double rad = mul_up(2.0, iv_abs_hi((cur * r) / iv_pt(19.0)));
    return (acc + iv_ball(rad)) * iv_pt(std::ldexp(1.0, k));
}

inline Iv iv_exp(Iv x) {
    return {iv_exp_scalar(x.lo).lo, iv_exp_scalar(x.hi).hi};
}

Iv iv_log_scalar(double z_val) {
    if (z_val < 1.0) fail("iv_log_scalar < 1");
    if (z_val == 1.0) return {0.0, 0.0};
    int k = 0;
    double tmp = z_val;
    while (tmp > 1.41421356237) { tmp *= 0.5; ++k; }
    Iv w = iv_pt(z_val) / iv_pt(std::ldexp(1.0, k));
    Iv u = (w - iv_pt(1.0)) / (w + iv_pt(1.0));
    double um = iv_abs_hi(u);
    if (um >= 0.5) fail("log range reduction u >= 0.5");
    Iv u2 = u * u, cur = u, acc{0.0, 0.0};
    for (int m = 0; m < 15; ++m) {
        acc = acc + cur / iv_pt(static_cast<double>(2 * m + 1));
        cur = cur * u2;
    }
    Iv denom = iv_pt(1.0) - Iv{um, um} * Iv{um, um};
    Iv rem = (iv_pt(2.0) * Iv{0.0, iv_abs_hi(cur)}) / (iv_pt(31.0) * denom);
    return iv_pt(static_cast<double>(k)) * LOG2_IV + iv_pt(2.0) * acc + iv_ball(rem.hi);
}

inline Iv iv_log(Iv z) {
    if (z.lo < 1.0) fail("iv_log < 1");
    return {iv_log_scalar(z.lo).lo, iv_log_scalar(z.hi).hi};
}

void iv_sincos_scalar(double x, Iv& out_sin, Iv& out_cos) {
    int64_t q = static_cast<int64_t>(std::floor(x / 1.5707963267948966 + 0.5));
    Iv r = iv_pt(x) - iv_pt(static_cast<double>(q)) * (PI_IV * iv_pt(0.5));
    if (iv_abs_hi(r) > 0.9) fail("sincos range reduction exceeded 0.9");
    Iv r2 = r * r;
    Iv s_cur = r, s_acc = r, c_cur{1.0, 1.0}, c_acc{1.0, 1.0};
    for (int m = 1; m <= 10; ++m) {
        s_cur = -(s_cur * r2) / iv_pt(static_cast<double>((2 * m) * (2 * m + 1)));
        s_acc = s_acc + s_cur;
        c_cur = -(c_cur * r2) / iv_pt(static_cast<double>((2 * m - 1) * (2 * m)));
        c_acc = c_acc + c_cur;
    }
    Iv s_next = (s_cur * r2) / iv_pt(22.0 * 23.0);
    Iv c_next = (c_cur * r2) / iv_pt(21.0 * 22.0);
    Iv sr = s_acc + iv_ball(iv_abs_hi(s_next));
    Iv cr = c_acc + iv_ball(iv_abs_hi(c_next));
    int mod = static_cast<int>(((q % 4) + 4) % 4);
    if (mod == 0) { out_sin = sr;  out_cos = cr; }
    else if (mod == 1) { out_sin = cr;  out_cos = -sr; }
    else if (mod == 2) { out_sin = -sr; out_cos = -cr; }
    else { out_sin = -cr; out_cos = sr; }
}

inline void iv_sincos(Iv x, Iv& out_sin, Iv& out_cos) {
    double mid = 0.5 * (x.lo + x.hi);
    double rad = std::max(sub_up(mid, x.lo), sub_up(x.hi, mid));
    iv_sincos_scalar(mid, out_sin, out_cos);
    if (rad > 0.0) {
        Iv b = iv_ball(rad);
        out_sin = out_sin + b;
        out_cos = out_cos + b;
    }
}

inline Iv iv_from_q69(__int128 v_q69) {
    bool neg = (v_q69 < 0);
    __int128 a = neg ? -v_q69 : v_q69;
    double hi = std::ldexp(static_cast<double>(static_cast<int64_t>(a >> 30)), -39);
    double lo = std::ldexp(static_cast<double>(static_cast<int64_t>(a & ((1LL << 30) - 1))), -69);
    Iv res = iv_pt(hi) + iv_pt(lo);
    return neg ? (-res) : res;
}

// Exact Cody-Waite range-reduced sin/cos of v_q69 * 2^-67 with zero rounding of the argument.
void iv_sincos_q69(__int128 v_q69, Iv& out_sin, Iv& out_cos) {
    double hi = std::ldexp(static_cast<double>(static_cast<int64_t>(v_q69 >> 30)), -39);
    double lo = std::ldexp(static_cast<double>(static_cast<int64_t>(v_q69 & ((1LL << 30) - 1))), -69);
    int64_t q = static_cast<int64_t>(std::floor((hi + lo) / 1.5707963267948966 + 0.5));
    if (std::abs(q) > (1LL << 24)) fail("q overflow in iv_sincos_q69");
    double pi_h_hi = std::ldexp(static_cast<double>(static_cast<int64_t>(std::floor(PI_IV.lo * 0.5 * static_cast<double>(1LL << 26)))), -26);
    Iv pi_h_rem = (PI_IV * iv_pt(0.5)) - iv_pt(pi_h_hi);
    Iv r = (iv_pt(hi) - iv_pt(static_cast<double>(q) * pi_h_hi)) + iv_pt(lo) - iv_pt(static_cast<double>(q)) * pi_h_rem;
    if (iv_abs_hi(r) > 0.9) fail("sincos_q67 range reduction exceeded 0.9");
    Iv r2 = r * r;
    Iv s_cur = r, s_acc = r, c_cur{1.0, 1.0}, c_acc{1.0, 1.0};
    for (int m = 1; m <= 10; ++m) {
        s_cur = -(s_cur * r2) / iv_pt(static_cast<double>((2 * m) * (2 * m + 1)));
        s_acc = s_acc + s_cur;
        c_cur = -(c_cur * r2) / iv_pt(static_cast<double>((2 * m - 1) * (2 * m)));
        c_acc = c_acc + c_cur;
    }
    Iv s_next = (s_cur * r2) / iv_pt(22.0 * 23.0);
    Iv c_next = (c_cur * r2) / iv_pt(21.0 * 22.0);
    Iv sr = s_acc + iv_ball(iv_abs_hi(s_next));
    Iv cr = c_acc + iv_ball(iv_abs_hi(c_next));
    int mod = static_cast<int>(((q % 4) + 4) % 4);
    if (mod == 0) { out_sin = sr;  out_cos = cr; }
    else if (mod == 1) { out_sin = cr;  out_cos = -sr; }
    else if (mod == 2) { out_sin = -sr; out_cos = -cr; }
    else { out_sin = -cr; out_cos = sr; }
}


struct CIv {
    Iv re;
    Iv im;
};

inline CIv operator+(CIv a, CIv b) { return {a.re + b.re, a.im + b.im}; }
inline CIv operator-(CIv a, CIv b) { return {a.re - b.re, a.im - b.im}; }
inline CIv operator-(CIv a) { return {-a.re, -a.im}; }
inline CIv operator*(CIv a, CIv b) {
    return {a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re};
}
inline CIv operator*(CIv a, Iv s) { return {a.re * s, a.im * s}; }

struct CDisk {
    double re;
    double im;
    double rad;
};

inline CDisk cdisk_from_civ(CIv a) {
    double cre = 0.5 * (a.re.lo + a.re.hi);
    double cim = 0.5 * (a.im.lo + a.im.hi);
    double dre = std::max(sub_up(cre, a.re.lo), sub_up(a.re.hi, cre));
    double dim = std::max(sub_up(cim, a.im.lo), sub_up(a.im.hi, cim));
    return {cre, cim, hypot_up(dre, dim)};
}

inline CIv civ_from_cdisk(CDisk d) {
    return {iv_pt(d.re) + iv_ball(d.rad), iv_pt(d.im) + iv_ball(d.rad)};
}

inline CDisk cdisk_mul(CDisk a, CDisk b) {
    Iv pre = iv_pt(a.re) * iv_pt(b.re) - iv_pt(a.im) * iv_pt(b.im);
    Iv pim = iv_pt(a.re) * iv_pt(b.im) + iv_pt(a.im) * iv_pt(b.re);
    CDisk base = cdisk_from_civ({pre, pim});
    double ma = hypot_up(a.re, a.im);
    double mb = hypot_up(b.re, b.im);
    double extra = add_up(add_up(mul_up(ma, b.rad), mul_up(mb, a.rad)), mul_up(a.rad, b.rad));
    return {base.re, base.im, add_up(base.rad, extra)};
}

inline CDisk cdisk_pow(CDisk base, int exp) {
    CDisk res{1.0, 0.0, 0.0};
    while (exp > 0) {
        if (exp & 1) res = cdisk_mul(res, base);
        exp >>= 1;
        if (exp > 0) base = cdisk_mul(base, base);
    }
    return res;
}

constexpr int P_T = 16;

struct TJet {
    std::array<Iv, P_T> c;
    double rad;
};

inline TJet tjet_zero() {
    TJet j{};
    for (int p = 0; p < P_T; ++p) j.c[p] = {0.0, 0.0};
    j.rad = 0.0;
    return j;
}

inline TJet operator+(const TJet& a, const TJet& b) {
    TJet out{};
    for (int p = 0; p < P_T; ++p) out.c[p] = a.c[p] + b.c[p];
    out.rad = add_up(a.rad, b.rad);
    return out;
}

inline TJet operator-(const TJet& a, const TJet& b) {
    TJet out{};
    for (int p = 0; p < P_T; ++p) out.c[p] = a.c[p] - b.c[p];
    out.rad = add_up(a.rad, b.rad);
    return out;
}

inline TJet tjet_scale(const TJet& a, Iv s) {
    TJet out{};
    for (int p = 0; p < P_T; ++p) out.c[p] = a.c[p] * s;
    out.rad = mul_up(a.rad, iv_abs_hi(s));
    return out;
}

inline TJet operator*(const TJet& a, const TJet& b) {
    TJet out = tjet_zero();
    double trunc_rad = 0.0, na = 0.0, nb = 0.0;
    std::array<double, P_T> ca{}, cb{};
    for (int p = 0; p < P_T; ++p) {
        ca[p] = iv_abs_hi(a.c[p]);
        cb[p] = iv_abs_hi(b.c[p]);
        na = add_up(na, ca[p]);
        nb = add_up(nb, cb[p]);
    }
    for (int p = 0; p < P_T; ++p) {
        for (int q = 0; q < P_T; ++q) {
            if (p + q < P_T) out.c[p + q] = out.c[p + q] + (a.c[p] * b.c[q]);
            else trunc_rad = add_up(trunc_rad, mul_up(ca[p], cb[q]));
        }
    }
    out.rad = add_up(trunc_rad, add_up(mul_up(a.rad, add_up(nb, b.rad)), mul_up(b.rad, na)));
    return out;
}

std::pair<TJet, Iv> tjet_integrate_from_left(const TJet& f, double ht, Iv val_left) {
    TJet out = tjet_zero();
    Iv ht_iv = iv_pt(ht), const_acc = val_left;
    double extra_rad = 0.0;
    for (int p = 0; p < P_T; ++p) {
        Iv coeff = (ht_iv * f.c[p]) / iv_pt(static_cast<double>(p + 1));
        if ((p + 1) % 2 == 0) const_acc = const_acc - coeff;
        else const_acc = const_acc + coeff;
        if (p + 1 < P_T) out.c[p + 1] = coeff;
        else extra_rad = add_up(extra_rad, iv_abs_hi(coeff));
    }
    out.c[0] = const_acc;
    double rem_int = mul_up(2.0, mul_up(ht, f.rad));
    out.rad = add_up(extra_rad, rem_int);
    Iv val_right = val_left;
    for (int m = 0; 2 * m < P_T; ++m) val_right = val_right + ht_iv * f.c[2 * m] * iv_rat(2, 2 * m + 1);
    val_right = val_right + iv_ball(rem_int);
    return {out, val_right};
}

// Rigorous interval Filon moments M_p(theta) = ∫_{-1}^1 u^p e^{-i theta u} du for an interval
// theta_iv. Since |M_p'(theta)| = |∫_{-1}^1 (-i u^{p+1}) e^{-i theta u} du| <= 2/(p+2) <= 1,
// widening the midpoint enclosure by theta_rad encloses M_p over all of theta_iv.
std::array<CIv, P_T> filon_moments(Iv theta_iv) {
    double theta = 0.5 * (theta_iv.lo + theta_iv.hi);
    double th_rad = std::max(sub_up(theta, theta_iv.lo), sub_up(theta_iv.hi, theta));
    std::array<CIv, P_T> M{};
    if (std::abs(theta) <= 0.85) {
        std::array<Iv, 32> th_pf{};
        th_pf[0] = {1.0, 1.0};
        Iv th_pt = iv_pt(theta);
        for (int n = 1; n <= 31; ++n) th_pf[n] = (th_pf[n - 1] * th_pt) / iv_pt(static_cast<double>(n));
        double rem_b = add_up(mul_up(2.0, iv_abs_hi(th_pf[31])), th_rad);
        for (int p = 0; p < P_T; ++p) {
            Iv re{0.0, 0.0}, im{0.0, 0.0};
            for (int n = 0; n <= 30; ++n) {
                if ((p + n) % 2 != 0) continue;
                Iv term = th_pf[n] * iv_rat(2, p + n + 1);
                int mod = n % 4;
                if (mod == 0) re = re + term;
                else if (mod == 1) im = im - term;
                else if (mod == 2) re = re - term;
                else im = im + term;
            }
            M[p] = {re + iv_ball(rem_b), im + iv_ball(rem_b)};
        }
    } else {
        Iv s_th, c_th;
        iv_sincos_scalar(theta, s_th, c_th);
        Iv inv_th = iv_pt(1.0) / iv_pt(theta);
        CIv e_minus{c_th, -s_th}, e_plus{c_th, s_th};
        M[0] = {iv_pt(2.0) * s_th * inv_th, {0.0, 0.0}};
        for (int p = 1; p < P_T; ++p) {
            CIv bnd = (p % 2 == 0) ? (e_minus - e_plus) : (e_minus + e_plus);
            CIv inside = bnd - (M[p - 1] * iv_pt(static_cast<double>(p)));
            M[p] = {-inside.im * inv_th, inside.re * inv_th};
        }
        if (th_rad > 0.0) {
            Iv b = iv_ball(th_rad);
            for (int p = 0; p < P_T; ++p) M[p] = {M[p].re + b, M[p].im + b};
        }
    }
    return M;
}

struct MBTerm {
    int d;
    std::vector<int> modes;
    __int128 num;
};

int64_t find_int_json(const std::string& src, const std::string& key, size_t start_pos = 0) {
    std::string needle = "\"" + key + "\"";
    size_t pos = src.find(needle, start_pos);
    if (pos == std::string::npos) fail("missing JSON key: " + key);
    pos = src.find(':', pos + needle.size());
    if (pos == std::string::npos) fail("missing colon for key: " + key);
    ++pos;
    while (pos < src.size() && (src[pos] == ' ' || src[pos] == '\t' || src[pos] == '\n' || src[pos] == '\r')) ++pos;
    char* endptr = nullptr;
    long long val = std::strtoll(src.c_str() + pos, &endptr, 10);
    if (endptr == src.c_str() + pos) fail("invalid integer for key: " + key);
    return static_cast<int64_t>(val);
}

std::vector<MBTerm> parse_mb_array(const std::string& content, const std::string& array_key) {
    std::string needle = "\"" + array_key + "\"";
    size_t pos = content.find(needle);
    if (pos == std::string::npos) fail("missing JSON array: " + array_key);
    size_t lb = content.find('[', pos + needle.size());
    if (lb == std::string::npos) fail("malformed array: " + array_key);
    int depth = 0;
    size_t rb = lb;
    for (; rb < content.size(); ++rb) {
        if (content[rb] == '[') ++depth;
        else if (content[rb] == ']') {
            --depth;
            if (depth == 0) break;
        }
    }
    std::vector<MBTerm> out;
    size_t cur = lb + 1;
    while (true) {
        size_t ob = content.find('{', cur);
        if (ob == std::string::npos || ob >= rb) break;
        size_t cb = content.find('}', ob);
        if (cb == std::string::npos || cb >= rb) fail("unclosed object in " + array_key);
        std::string obj = content.substr(ob, cb - ob + 1);
        MBTerm t{};
        t.d = static_cast<int>(find_int_json(obj, "collarDeg"));
        t.num = static_cast<__int128>(find_int_json(obj, "num"));
        size_t mp = obj.find("\"modes\"");
        size_t mlb = obj.find('[', mp);
        size_t mrb = obj.find(']', mlb);
        size_t p = mlb + 1;
        while (p < mrb) {
            while (p < mrb && (obj[p] < '0' || obj[p] > '9') && obj[p] != '-') ++p;
            if (p >= mrb) break;
            char* ep = nullptr;
            long v = std::strtol(obj.c_str() + p, &ep, 10);
            t.modes.push_back(static_cast<int>(v));
            p = static_cast<size_t>(ep - obj.c_str());
        }
        std::sort(t.modes.begin(), t.modes.end());
        out.push_back(std::move(t));
        cur = cb + 1;
    }
    return out;
}

using BlockTuple = std::vector<int>;
using PartitionKey = std::pair<int, std::vector<BlockTuple>>;

std::map<PartitionKey, int64_t> set_partitions_blocks(const std::vector<int>& modes) {
    int R = static_cast<int>(modes.size());
    std::map<PartitionKey, int64_t> res;
    if (R == 0) {
        res[{0, {}}] = 1;
        return res;
    }
    std::vector<BlockTuple> blocks;
    auto rec = [&](auto& self, int idx) -> void {
        if (idx == R) {
            std::vector<BlockTuple> sb = blocks;
            for (auto& b : sb) std::sort(b.begin(), b.end());
            std::sort(sb.begin(), sb.end());
            res[{static_cast<int>(sb.size()), sb}] += 1;
            return;
        }
        int v = modes[idx];
        for (size_t b = 0; b < blocks.size(); ++b) {
            blocks[b].push_back(v);
            self(self, idx + 1);
            blocks[b].pop_back();
        }
        blocks.push_back({v});
        self(self, idx + 1);
        blocks.pop_back();
    };
    rec(rec, 0);
    return res;
}

std::pair<Iv, Iv> enclose_bromwich(
    int k,
    int64_t A_int,
    int64_t coeff_den,
    const std::map<int, int64_t>& mu_map,
    const std::vector<MBTerm>& cterms,
    int64_t sigma_q8,
    int64_t S_int
) {
    std::fesetround(FE_UPWARD);
    for (const auto& [m_key, mv] : mu_map) {
        (void)m_key;
        if (mv < 0 || mv > k) fail("mu_map entry outside [0, k]");
    }
    // Exact dyadic contour parameters: sigma = sigma_q8 / 8, R_disk = 39 / 16 = 2.4375.
    double sigma = std::ldexp(static_cast<double>(sigma_q8), -3);
    double R_disk = std::ldexp(39.0, -4);
    int64_t sigma_min_q16 = 2 * sigma_q8 - 39;
    if (sigma_min_q16 < 24) fail("sigma_min < 1.5");
    double sigma_min = std::ldexp(static_cast<double>(sigma_min_q16), -4);
    double A = static_cast<double>(A_int);
    double S2 = static_cast<double>(S_int * S_int);
    constexpr int64_t T_MAX_INT = 22;
    double T_max = static_cast<double>(T_MAX_INT);
    double Y_max = (k >= 20) ? 445.0 : 300.0;

    int max_d = 0, max_sum_m = 0, max_R = 0;
    for (const auto& t : cterms) {
        max_d = std::max(max_d, t.d);
        int sm = 0;
        for (int m : t.modes) sm += m;
        max_sum_m = std::max(max_sum_m, sm);
        max_R = std::max(max_R, static_cast<int>(t.modes.size()));
    }
    int max_q = 2 + 2 * max_sum_m;
    int max_q_K = 1 + max_sum_m;
    int M_deg = 2 * max_d + 2;
    if (T_MAX_INT < M_deg || sigma <= 1.0) fail("T_max < M_deg or sigma <= 1");

    std::map<std::pair<int, std::vector<int>>, __int128> F2_groups;
    for (size_t i = 0; i < cterms.size(); ++i) {
        for (size_t j = i; j < cterms.size(); ++j) {
            __int128 w = cterms[i].num * cterms[j].num * (i == j ? 1 : 2);
            std::vector<int> mc = cterms[i].modes;
            mc.insert(mc.end(), cterms[j].modes.begin(), cterms[j].modes.end());
            std::sort(mc.begin(), mc.end());
            F2_groups[{cterms[i].d + cterms[j].d, mc}] += w;
        }
    }

    std::map<std::vector<int>, std::map<std::pair<int, std::vector<int>>, __int128>> M0_by_rem;
    for (const auto& ct : cterms) {
        int R = static_cast<int>(ct.modes.size());
        for (int mask = 0; mask < (1 << R); ++mask) {
            std::vector<int> b0, rem;
            for (int r = 0; r < R; ++r) {
                if ((mask >> r) & 1) b0.push_back(ct.modes[r]);
                else rem.push_back(ct.modes[r]);
            }
            std::sort(b0.begin(), b0.end());
            std::sort(rem.begin(), rem.end());
            M0_by_rem[rem][{ct.d, b0}] += ct.num;
        }
    }
    std::vector<std::vector<int>> rem_list;
    for (const auto& kv : M0_by_rem) rem_list.push_back(kv.first);
    int n_rem = static_cast<int>(rem_list.size());

    std::map<std::vector<int>, std::vector<std::tuple<int, int, int>>> rem_pair_groups;
    for (int a = 0; a < n_rem; ++a) {
        for (int b = a; b < n_rem; ++b) {
            std::vector<int> mc = rem_list[a];
            mc.insert(mc.end(), rem_list[b].begin(), rem_list[b].end());
            std::sort(mc.begin(), mc.end());
            rem_pair_groups[mc].emplace_back(a, b, (a == b) ? 1 : 2);
        }
    }
    std::vector<std::vector<int>> J_mc_list;
    for (const auto& kv : rem_pair_groups) J_mc_list.push_back(kv.first);
    int n_Jmc = static_cast<int>(J_mc_list.size());

    std::set<BlockTuple> block_set;
    block_set.insert(BlockTuple{});
    std::map<std::vector<int>, std::map<PartitionKey, int64_t>> Rk_parts, Rkm1_parts;
    for (const auto& kv : F2_groups) {
        const auto& mc = kv.first.second;
        if (!Rk_parts.count(mc)) {
            auto sp = set_partitions_blocks(mc);
            for (const auto& pkv : sp)
                for (const auto& b : pkv.first.second) block_set.insert(b);
            Rk_parts[mc] = std::move(sp);
        }
    }
    for (const auto& mc : J_mc_list) {
        if (!Rkm1_parts.count(mc)) {
            auto sp = set_partitions_blocks(mc);
            for (const auto& pkv : sp)
                for (const auto& b : pkv.first.second) block_set.insert(b);
            Rkm1_parts[mc] = std::move(sp);
        }
    }
    std::vector<BlockTuple> blocks_vec(block_set.begin(), block_set.end());
    std::map<BlockTuple, int> block_id;
    for (size_t i = 0; i < blocks_vec.size(); ++i) block_id[blocks_vec[i]] = static_cast<int>(i);

    std::vector<std::vector<std::pair<int, Iv>>> block_u_poly(blocks_vec.size());
    for (size_t bi = 0; bi < blocks_vec.size(); ++bi) {
        std::map<int, Iv> poly;
        poly[2] = {1.0, 1.0};
        for (int m : blocks_vec[bi]) {
            Iv alpha = iv_rat(mu_map.count(m) ? mu_map.at(m) : 0, k);
            std::map<int, Iv> next;
            for (const auto& [deg, c] : poly) {
                next[deg + m] = (next.count(deg + m) ? next[deg + m] : Iv{0,0}) + c;
                next[deg]     = (next.count(deg) ? next[deg] : Iv{0,0}) - (c * alpha);
            }
            poly = std::move(next);
        }
        for (const auto& [deg, c] : poly) block_u_poly[bi].push_back({deg, c});
    }

    Iv inv_cden = iv_rat(1, coeff_den);
    Iv inv_cden2 = inv_cden * inv_cden;
    std::vector<std::vector<std::tuple<int, int, Iv>>> Ka_expansion(n_rem);
    for (int a = 0; a < n_rem; ++a) {
        std::map<std::pair<int, int>, Iv> dq_map;
        for (const auto& [db0, num128] : M0_by_rem[rem_list[a]]) {
            int d = db0.first;
            Iv base_c = iv_pt(static_cast<double>(static_cast<int64_t>(num128))) * inv_cden;
            std::map<int, Iv> poly;
            poly[1] = base_c;
            for (int m : db0.second) {
                Iv alpha = iv_rat(mu_map.count(m) ? mu_map.at(m) : 0, k);
                std::map<int, Iv> next;
                for (const auto& [deg, c] : poly) {
                    next[deg + m] = (next.count(deg + m) ? next[deg + m] : Iv{0,0}) + c;
                    next[deg]     = (next.count(deg) ? next[deg] : Iv{0,0}) - (c * alpha);
                }
                poly = std::move(next);
            }
            for (const auto& [q, c] : poly) {
                auto key = std::make_pair(d, q);
                dq_map[key] = (dq_map.count(key) ? dq_map[key] : Iv{0,0}) + c;
            }
        }
        for (const auto& [dq, c] : dq_map) Ka_expansion[a].emplace_back(dq.first, dq.second, c);
    }

    // Exact integer-grid dyadic partition of [0, T_max] in units of 2^-14:
    // every tL, t0, tR, and ht is an exact binary64 dyadic rational with zero rounding gap.
    constexpr int64_t T_GRID = 1LL << 14;
    const int64_t T_END_Q = T_MAX_INT * T_GRID;
    std::vector<std::tuple<double, double, double, double, int64_t, int64_t>> t_panels;
    {
        int64_t cur_q = 0;
        int64_t inv_A_q = T_GRID / A_int;
        int64_t lim_sig_q = (24 * T_GRID * 8) / (100 * sigma_q8);
        int64_t lim_cap_q = (16 * T_GRID) / 100;
        while (cur_q < T_END_Q) {
            int64_t rem_q = T_END_Q - cur_q;
            int64_t w1_q = (21 * (cur_q + inv_A_q)) / 100;
            int64_t max_ht_q = std::min({w1_q, lim_sig_q, lim_cap_q, rem_q}) >> 1;
            int64_t ht_q = 1;
            if (max_ht_q <= 1) {
                ht_q = rem_q >> 1;
            } else {
                while ((ht_q << 1) <= max_ht_q) ht_q <<= 1;
                while (ht_q > 1 && cur_q + (ht_q << 1) > T_END_Q) ht_q >>= 1;
            }
            if (ht_q <= 0 || cur_q + (ht_q << 1) > T_END_Q) fail("invalid dyadic t_panel");
            double tL = std::ldexp(static_cast<double>(cur_q), -14);
            double t0 = std::ldexp(static_cast<double>(cur_q + ht_q), -14);
            double tR = std::ldexp(static_cast<double>(cur_q + (ht_q << 1)), -14);
            double ht = std::ldexp(static_cast<double>(ht_q), -14);
            t_panels.emplace_back(t0, ht, tL, tR, cur_q + ht_q, ht_q);
            cur_q += (ht_q << 1);
        }
        if (cur_q != T_END_Q) fail("t_panels failed to tile [0, T_max] exactly");
    }
    int Nt = static_cast<int>(t_panels.size());

    int n_phi = max_q - 1;
    int n_funcs = n_phi + n_Jmc;
    std::vector<std::vector<Iv>> t_coeffs(n_funcs, std::vector<Iv>(Nt * P_T, Iv{0,0}));
    std::vector<double> t_err_sum(n_funcs, 0.0);
    std::vector<double> block_disk_bound(blocks_vec.size(), 0.0);
    std::vector<double> Wmc_disk_bound(n_Jmc, 0.0);

    std::vector<std::vector<Iv>> K_left(max_d + 1, std::vector<Iv>(max_q_K + 1, Iv{0.0, 0.0}));
    Iv S2_iv = iv_pt(S2);
    Iv A_iv = iv_pt(A);
    Iv sigma_iv = iv_pt(sigma);
    Iv sigma_min_iv = iv_pt(sigma_min);

    for (int m = 0; m < Nt; ++m) {
        auto [t0, ht, tL, tR, t0_q, ht_q] = t_panels[m]; (void)t0_q; (void)ht_q;
        Iv t0_iv = iv_pt(t0), ht_iv = iv_pt(ht);

        TJet jet_t = tjet_zero();
        jet_t.c[0] = t0_iv; jet_t.c[1] = ht_iv;

        TJet jet_exp = tjet_zero();
        Iv e_base = iv_exp(-(sigma_iv * t0_iv));
        Iv sh_pow{1.0, 1.0}, neg_sh = -(sigma_iv * ht_iv);
        for (int p = 0; p < P_T; ++p) {
            jet_exp.c[p] = e_base * sh_pow;
            sh_pow = (sh_pow * neg_sh) / iv_pt(static_cast<double>(p + 1));
        }
        jet_exp.rad = mul_up(iv_abs_hi(e_base * sh_pow), iv_exp(sigma_iv * ht_iv).hi);

        Iv u0 = iv_pt(1.0) / (iv_pt(1.0) + A_iv * t0_iv);
        Iv ratio = -(A_iv * ht_iv * u0);
        double r_abs = iv_abs_hi(ratio);
        if (r_abs >= 0.5) fail("t-panel ratio >= 0.5");
        TJet jet_u = tjet_zero();
        Iv r_pow{1.0, 1.0};
        for (int p = 0; p < P_T; ++p) {
            jet_u.c[p] = u0 * r_pow;
            r_pow = r_pow * ratio;
        }
        jet_u.rad = div_up(iv_abs_hi(u0 * r_pow), sub_dn(1.0, r_abs));

        int top_q = std::max(max_q, max_q_K);
        std::vector<TJet> jet_u_pow(top_q + 1);
        jet_u_pow[1] = jet_u;
        for (int q = 2; q <= top_q; ++q) jet_u_pow[q] = jet_u_pow[q - 1] * jet_u;

        std::vector<std::vector<TJet>> jet_K(max_d + 1, std::vector<TJet>(max_q_K + 1, tjet_zero()));
        if (mul_up(A, tL) < 0.8) {
            for (int q = 1; q <= max_q_K; ++q) {
                auto [k0_jet, k0_right] = tjet_integrate_from_left(jet_u_pow[q], ht, K_left[0][q]);
                jet_K[0][q] = k0_jet; K_left[0][q] = k0_right;
                for (int d = 1; d <= max_d; ++d) {
                    TJet sp = tjet_scale(jet_K[d - 1][q], iv_pt(static_cast<double>(d)));
                    auto [kd_jet, kd_right] = tjet_integrate_from_left(sp, ht, K_left[d][q]);
                    jet_K[d][q] = kd_jet; K_left[d][q] = kd_right;
                }
            }
        } else {
            TJet jet_1_At = tjet_zero();
            jet_1_At.c[0] = iv_pt(1.0) + A_iv * t0_iv;
            jet_1_At.c[1] = A_iv * ht_iv;
            TJet t_pow = jet_t;
            for (int d = 0; d <= max_d; ++d) {
                jet_K[d][0] = tjet_scale(t_pow, iv_rat(1, d + 1));
                if (d < max_d) t_pow = t_pow * jet_t;
            }
            TJet jet_log = tjet_zero();
            jet_log.c[0] = iv_log(iv_pt(1.0) + A_iv * t0_iv);
            Iv rp = ratio;
            for (int p = 1; p < P_T; ++p) {
                jet_log.c[p] = -(rp / iv_pt(static_cast<double>(p)));
                rp = rp * ratio;
            }
            jet_log.rad = div_up(iv_abs_hi(rp), mul_dn(static_cast<double>(P_T), sub_dn(1.0, r_abs)));
            Iv inv_A = iv_pt(1.0) / A_iv;
            jet_K[0][1] = tjet_scale(jet_log, inv_A);
            TJet one_jet = tjet_zero(); one_jet.c[0] = {1.0, 1.0};
            for (int q = 2; q <= max_q_K; ++q) {
                jet_K[0][q] = tjet_scale(one_jet - jet_u_pow[q - 1], iv_pt(1.0) / (iv_pt(static_cast<double>(q - 1)) * A_iv));
            }
            for (int d = 1; d <= max_d; ++d)
                for (int q = 1; q <= max_q_K; ++q)
                    jet_K[d][q] = tjet_scale((jet_1_At * jet_K[d - 1][q]) - jet_K[d - 1][q - 1], inv_A);
        }

        TJet w0 = tjet_scale(jet_exp, S2_iv);
        for (int q = 2; q <= max_q; ++q) {
            int fid = q - 2;
            TJet fj = w0 * jet_u_pow[q];
            for (int p = 0; p < P_T; ++p) t_coeffs[fid][m * P_T + p] = fj.c[p];
            t_err_sum[fid] = add_up(t_err_sum[fid], mul_up(2.0, mul_up(ht, fj.rad)));
        }

        std::vector<TJet> jet_Ka(n_rem, tjet_zero());
        for (int a = 0; a < n_rem; ++a)
            for (const auto& [d, q, c] : Ka_expansion[a])
                jet_Ka[a] = jet_Ka[a] + tjet_scale(jet_K[d][q], c);

        double e_smin_hi = iv_exp(-(sigma_min_iv * iv_pt(tL))).hi;
        Iv t_box{tL, tR};
        Iv u_box = iv_pt(1.0) / (iv_pt(1.0) + A_iv * t_box);
        Iv u2_int = (iv_pt(2.0) * ht_iv) / ((iv_pt(1.0) + A_iv * iv_pt(tL)) * (iv_pt(1.0) + A_iv * iv_pt(tR)));
        for (size_t bi = 0; bi < blocks_vec.size(); ++bi) {
            double prod_hi = u2_int.hi;
            for (int mm : blocks_vec[bi]) {
                Iv um = u_box;
                for (int e = 1; e < mm; ++e) um = um * u_box;
                Iv diff = um - iv_rat(mu_map.count(mm) ? mu_map.at(mm) : 0, k);
                prod_hi = mul_up(prod_hi, iv_abs_hi(diff));
            }
            block_disk_bound[bi] = add_up(block_disk_bound[bi], mul_up(mul_up(S2, e_smin_hi), prod_hi));
        }

        for (int mc_i = 0; mc_i < n_Jmc; ++mc_i) {
            TJet w_mc = tjet_zero();
            for (const auto& [a, b, mult] : rem_pair_groups[J_mc_list[mc_i]]) {
                TJet prod = jet_Ka[a] * jet_Ka[b];
                if (mult == 2) prod = tjet_scale(prod, Iv{2.0, 2.0});
                w_mc = w_mc + prod;
            }
            int fid = n_phi + mc_i;
            TJet fj = w0 * w_mc;
            for (int p = 0; p < P_T; ++p) t_coeffs[fid][m * P_T + p] = fj.c[p];
            t_err_sum[fid] = add_up(t_err_sum[fid], mul_up(2.0, mul_up(ht, fj.rad)));

            double wmc_sup = w_mc.rad;
            for (int p = 0; p < P_T; ++p) wmc_sup = add_up(wmc_sup, iv_abs_hi(w_mc.c[p]));
            Wmc_disk_bound[mc_i] = add_up(Wmc_disk_bound[mc_i],
                mul_up(mul_up(2.0, ht), mul_up(mul_up(S2, e_smin_hi), wmc_sup)));
        }
    }

    Iv T_max_iv = iv_pt(T_max);
    double e_tail = iv_exp(-(sigma_iv * T_max_iv)).hi;
    double e_tail_min = iv_exp(-(sigma_min_iv * T_max_iv)).hi;
    double one_p_AT_lo = add_dn(1.0, mul_dn(A, T_max));
    for (int q = 2; q <= max_q; ++q) {
        t_err_sum[q - 2] = add_up(t_err_sum[q - 2],
            div_up(mul_up(S2, e_tail), mul_dn(sigma, pow_dn(one_p_AT_lo, q))));
    }
    for (size_t bi = 0; bi < blocks_vec.size(); ++bi) {
        block_disk_bound[bi] = add_up(block_disk_bound[bi],
            div_up(mul_up(S2, e_tail_min), mul_dn(sigma_min, pow_dn(one_p_AT_lo, 2))));
    }

    std::vector<std::vector<double>> Ka_by_d(n_rem, std::vector<double>(max_d + 1, 0.0));
    std::vector<std::vector<double>> dKa_by_d(n_rem, std::vector<double>(max_d + 1, 0.0));
    for (int a = 0; a < n_rem; ++a) {
        for (const auto& [d, q, c] : Ka_expansion[a]) {
            Ka_by_d[a][d] = add_up(Ka_by_d[a][d], div_up(iv_abs_hi(c), static_cast<double>(d + 1)));
            dKa_by_d[a][d] = add_up(dKa_by_d[a][d], iv_abs_hi(c));
        }
    }
    // Exact global supremum sup_{L >= 0} L^M e^{-L/2} = (2 M)^M e^{-M} for general M = M_deg >= 0.
    double max_LM_ehalf = mul_up(pow_up(static_cast<double>(2 * M_deg), M_deg),
                                 iv_exp_scalar(-static_cast<double>(M_deg)).hi);
    double e_smin_half_tail = iv_exp(-((sigma_min_iv - iv_pt(0.5)) * T_max_iv)).hi;
    double smin_m_half_lo = sub_dn(sigma_min, 0.5);
    double sig_m_one_lo = sub_dn(sigma, 1.0);
    double TM_pow_hi = pow_up(T_max, M_deg);
    for (int mc_i = 0; mc_i < n_Jmc; ++mc_i) {
        double s = 0.0;
        for (const auto& [a, b, mult] : rem_pair_groups[J_mc_list[mc_i]]) {
            double ca = 0.0, cb = 0.0;
            for (int d = 0; d <= max_d; ++d) {
                ca = add_up(ca, Ka_by_d[a][d]);
                cb = add_up(cb, Ka_by_d[b][d]);
            }
            s = add_up(s, mul_up(static_cast<double>(mult), mul_up(ca, cb)));
        }
        t_err_sum[n_phi + mc_i] = add_up(t_err_sum[n_phi + mc_i],
            div_up(mul_up(mul_up(S2, s), mul_up(TM_pow_hi, e_tail)), sig_m_one_lo));
        Wmc_disk_bound[mc_i] = add_up(Wmc_disk_bound[mc_i],
            div_up(mul_up(mul_up(S2, s), mul_up(max_LM_ehalf, e_smin_half_tail)), smin_m_half_lo));
    }

    auto ffact = [](int n, int p) -> Iv {
        int64_t v = 1;
        for (int i = 0; i < p; ++i) v *= (n - i);
        return iv_pt(static_cast<double>(v));
    };
    struct PartTermSpec { int p; Iv coeff; std::vector<int> block_ids; };
    std::vector<std::vector<int>> Rk_mc_list;
    std::map<std::vector<int>, int> Rk_mc_id;
    std::vector<std::vector<PartTermSpec>> Rk_compiled;
    for (const auto& [mc, sp] : Rk_parts) {
        int id = static_cast<int>(Rk_mc_list.size());
        Rk_mc_id[mc] = id; Rk_mc_list.push_back(mc);
        std::vector<PartTermSpec> tsp;
        for (const auto& [pk, mult] : sp) {
            if (pk.first > k) continue;
            PartTermSpec pts{pk.first, iv_pt(static_cast<double>(mult)) * ffact(k, pk.first), {}};
            for (const auto& b : pk.second) pts.block_ids.push_back(block_id[b]);
            tsp.push_back(std::move(pts));
        }
        Rk_compiled.push_back(std::move(tsp));
    }
    std::vector<std::vector<PartTermSpec>> Rkm1_compiled(n_Jmc);
    for (int mc_i = 0; mc_i < n_Jmc; ++mc_i) {
        for (const auto& [pk, mult] : Rkm1_parts[J_mc_list[mc_i]]) {
            if (pk.first > k - 1) continue;
            PartTermSpec pts{pk.first, iv_pt(static_cast<double>(mult)) * ffact(k - 1, pk.first), {}};
            for (const auto& b : pk.second) pts.block_ids.push_back(block_id[b]);
            Rkm1_compiled[mc_i].push_back(std::move(pts));
        }
    }
    struct F2Compiled { int D; int rk_id; Iv weight; };
    std::vector<F2Compiled> F2_compiled;
    for (const auto& [dmc, w128] : F2_groups) {
        F2_compiled.push_back({dmc.first, Rk_mc_id[dmc.second], iv_pt(static_cast<double>(w128)) * inv_cden2});
    }

    std::vector<double> Wmc_ibp_const(n_Jmc, 0.0), Wmc_ibp_disk(n_Jmc, 0.0);
    for (int mc_i = 0; mc_i < n_Jmc; ++mc_i) {
        double c_ibp = 0.0, c_disk = 0.0;
        for (const auto& [a, b, mult] : rem_pair_groups[J_mc_list[mc_i]]) {
            for (int d1 = 0; d1 <= max_d; ++d1) {
                for (int d2 = 0; d2 <= max_d; ++d2) {
                    int degL = d1 + d2 + 1;
                    double coeffL = mul_up(static_cast<double>(mult),
                        add_up(mul_up(dKa_by_d[a][d1], Ka_by_d[b][d2]),
                               mul_up(Ka_by_d[a][d1], dKa_by_d[b][d2])));
                    double fact = 1.0;
                    for (int f = 1; f <= degL; ++f) fact = mul_up(fact, static_cast<double>(f));
                    double num_hi = mul_up(S2, mul_up(coeffL, fact));
                    c_ibp  = add_up(c_ibp,  div_up(num_hi, pow_dn(sigma, degL + 1)));
                    c_disk = add_up(c_disk, div_up(num_hi, pow_dn(sigma_min, degL + 1)));
                }
            }
        }
        Wmc_ibp_const[mc_i] = c_ibp;
        Wmc_ibp_disk[mc_i] = c_disk;
    }
    std::vector<double> block_l1(blocks_vec.size(), 0.0);
    for (size_t bi = 0; bi < blocks_vec.size(); ++bi)
        for (const auto& [deg, c] : block_u_poly[bi]) block_l1[bi] = add_up(block_l1[bi], iv_abs_hi(c));

    // Exact dyadic y-panels in units of 1/8 = 2^-3: every y0 and hy is exact in binary64.
    // Exact 1/8-unit integer grid (y0 = y0_q8 / 8, hy = hy_q8 / 8), exact in binary64 & q55!
    std::vector<std::pair<int64_t, int64_t>> y_panels;
    if (k >= 20) {
        for (int i = 0; i < 140; ++i) y_panels.push_back({10LL * i + 5LL, 5LL});
        for (int i = 0; i < 40; ++i)  y_panels.push_back({1400LL + 12LL * i + 6LL, 6LL});
        for (int i = 0; i < 105; ++i) y_panels.push_back({1880LL + 16LL * i + 8LL, 8LL});
    } else {
        for (int i = 0; i < 112; ++i) y_panels.push_back({10LL * i + 5LL, 5LL});
        for (int i = 0; i < 64; ++i)  y_panels.push_back({1120LL + 20LL * i + 10LL, 10LL});
    }

    Iv e_sigma = iv_exp(sigma_iv);
    double e_sigma_plus_R = iv_exp(sigma_iv + iv_pt(R_disk)).hi;
    int n_Rk = static_cast<int>(Rk_compiled.size());
    int Ntot = Nt * P_T;
    std::vector<std::vector<double>> t_mid(n_funcs, std::vector<double>(Ntot, 0.0));
    std::vector<std::vector<double>> t_rad(n_funcs, std::vector<double>(Ntot, 0.0));
    std::vector<std::vector<double>> t_abs(n_funcs, std::vector<double>(Ntot, 0.0));
    for (int fid = 0; fid < n_funcs; ++fid) {
        for (int idx = 0; idx < Ntot; ++idx) {
            const Iv& v = t_coeffs[fid][idx];
            double mid = 0.5 * (v.lo + v.hi);
            double rad = std::max(sub_up(mid, v.lo), sub_up(v.hi, mid));
            t_mid[fid][idx] = mid;
            t_rad[fid][idx] = rad;
            t_abs[fid][idx] = add_up(std::abs(mid), rad);
        }
    }
    std::vector<double> f_re_mid(Ntot), f_re_rad(Ntot), f_re_abs(Ntot);
    std::vector<double> f_im_mid(Ntot), f_im_rad(Ntot), f_im_abs(Ntot);
    std::vector<CIv> phi_val(max_q + 1), block_val(blocks_vec.size());
    std::vector<CIv> Rk_val(n_Rk), Rkm1_val(n_Jmc);

    Iv total_I{0.0, 0.0}, total_J0{0.0, 0.0};

    for (const auto& [y0_q8, hy_q8] : y_panels) {
        double y0 = 0.125 * static_cast<double>(y0_q8);
        double hy = 0.125 * static_cast<double>(hy_q8);
        double hr_hi = div_up(hy, R_disk);
        if (hr_hi >= 0.9) fail("hy / R_disk >= 0.9");
        double cauchy_factor = 0.0;
        for (int m = 0; m < 2 * N_GAUSS; ++m) {
            if (GAUSS_MOMENT_DEFECT[m] > 0.0) {
                cauchy_factor = add_up(cauchy_factor, mul_up(GAUSS_MOMENT_DEFECT[m], pow_up(hr_hi, m)));
            }
        }
        cauchy_factor = add_up(cauchy_factor,
            div_up(mul_up(4.0, pow_up(hr_hi, 2 * N_GAUSS)), sub_dn(1.0, mul_up(hr_hi, hr_hi))));

        double y_disk_min_lo = std::max(0.0, sub_dn(y0, R_disk));
        double z_disk_min_lo = hypot_dn(sigma_min, y_disk_min_lo);
        if (z_disk_min_lo <= 0.0) fail("z_disk_min_lo <= 0");

        std::vector<double> blk_M(blocks_vec.size(), 0.0);
        for (size_t bi = 0; bi < blocks_vec.size(); ++bi) {
            double bnd = block_disk_bound[bi];
            if (y_disk_min_lo > 1.0) {
                bnd = std::min(bnd, mul_up(block_l1[bi], div_up(S2, y_disk_min_lo)));
            }
            blk_M[bi] = bnd;
        }
        double p2_M = blk_M[block_id[BlockTuple{}]];
        int max_p = 2 * max_R;
        std::vector<double> p2k_M(max_p + 1, 0.0), p2km1_M(max_p + 1, 0.0);
        for (int p = 0; p <= max_p; ++p) {
            if (k - p >= 0) p2k_M[p] = pow_up(p2_M, k - p);
            if (k - 1 - p >= 0) p2km1_M[p] = pow_up(p2_M, k - 1 - p);
        }
        std::vector<double> Rk_M(n_Rk, 0.0);
        for (int id = 0; id < n_Rk; ++id) {
            double acc = 0.0;
            for (const auto& pts : Rk_compiled[id]) {
                double t = mul_up(p2k_M[pts.p], pts.coeff.hi);
                for (int bid : pts.block_ids) t = mul_up(t, blk_M[bid]);
                acc = add_up(acc, t);
            }
            Rk_M[id] = acc;
        }
        double GI_M = 0.0;
        for (const auto& f2c : F2_compiled) {
            double df = 1.0;
            for (int f = 1; f <= f2c.D; ++f) df = mul_up(df, static_cast<double>(f));
            double zpow_lo = pow_dn(z_disk_min_lo, f2c.D + 1);
            GI_M = add_up(GI_M, mul_up(iv_abs_hi(f2c.weight), mul_up(div_up(df, zpow_lo), Rk_M[f2c.rk_id])));
        }
        double GJ_M = 0.0;
        for (int mc_i = 0; mc_i < n_Jmc; ++mc_i) {
            double acc = 0.0;
            for (const auto& pts : Rkm1_compiled[mc_i]) {
                double t = mul_up(p2km1_M[pts.p], pts.coeff.hi);
                for (int bid : pts.block_ids) t = mul_up(t, blk_M[bid]);
                acc = add_up(acc, t);
            }
            double w_bnd = (y_disk_min_lo > 1.0)
                ? std::min(Wmc_disk_bound[mc_i], div_up(Wmc_ibp_disk[mc_i], y_disk_min_lo))
                : Wmc_disk_bound[mc_i];
            GJ_M = add_up(GJ_M, mul_up(w_bnd, acc));
        }
        double panel_rem_I  = mul_up(mul_up(hy, cauchy_factor), mul_up(e_sigma_plus_R, GI_M));
        double panel_rem_J0 = mul_up(mul_up(hy, cauchy_factor), mul_up(e_sigma_plus_R, GJ_M));

        Iv panel_I{0.0, 0.0}, panel_J0{0.0, 0.0};
        Iv hy_iv = iv_pt(hy);
        for (int g = 0; g < N_GAUSS; ++g) {
            // Exact 65-bit integer numerator of y_g = y_q55 * 2^-55 = y_0 + h_y * X_g (including 5*(2^52+...)/2^55!).
            __int128 y_q55 = (static_cast<__int128>(y0_q8) << 52) + static_cast<__int128>(hy_q8) * static_cast<__int128>(XG_DYADIC52[g]);
            Iv yg_iv = iv_from_q69(y_q55 << 14);
            for (int m = 0; m < Nt; ++m) {
                auto [t0_unused, ht, tL_unused, tR_unused, t0_q, ht_q] = t_panels[m];
                (void)t0_unused; (void)tL_unused; (void)tR_unused;
                Iv ht_iv = iv_pt(ht);
                Iv s_yt, c_yt;
                iv_sincos_q69(y_q55 * static_cast<__int128>(t0_q), s_yt, c_yt);
                CIv phase_ht = CIv{c_yt, -s_yt} * ht_iv;
                auto fm = filon_moments(iv_from_q69(y_q55 * static_cast<__int128>(ht_q)));
                for (int p = 0; p < P_T; ++p) {
                    CIv fv = phase_ht * fm[p];
                    int idx = m * P_T + p;
                    double mr = 0.5 * (fv.re.lo + fv.re.hi);
                    double rr = std::max(sub_up(mr, fv.re.lo), sub_up(fv.re.hi, mr));
                    double mi = 0.5 * (fv.im.lo + fv.im.hi);
                    double ri = std::max(sub_up(mi, fv.im.lo), sub_up(fv.im.hi, mi));
                    f_re_mid[idx] = mr; f_re_rad[idx] = rr; f_re_abs[idx] = std::abs(mr);
                    f_im_mid[idx] = mi; f_im_rad[idx] = ri; f_im_abs[idx] = std::abs(mi);
                }
            }

            auto eval_func = [&](int fid) -> CIv {
                const double* cm = t_mid[fid].data();
                const double* cr = t_rad[fid].data();
                const double* ca = t_abs[fid].data();
                double sre_lo = 0.0, sre_hi = 0.0, sim_lo = 0.0, sim_hi = 0.0;
                double err_re = t_err_sum[fid], err_im = t_err_sum[fid];
                for (int idx = 0; idx < Ntot; ++idx) {
                    double pr_hi = mul_up(f_re_mid[idx], cm[idx]);
                    double pr_lo = mul_dn(f_re_mid[idx], cm[idx]);
                    sre_hi = add_up(sre_hi, pr_hi);
                    sre_lo = add_dn(sre_lo, pr_lo);
                    err_re = add_up(err_re, add_up(mul_up(f_re_abs[idx], cr[idx]), mul_up(ca[idx], f_re_rad[idx])));

                    double pi_hi = mul_up(f_im_mid[idx], cm[idx]);
                    double pi_lo = mul_dn(f_im_mid[idx], cm[idx]);
                    sim_hi = add_up(sim_hi, pi_hi);
                    sim_lo = add_dn(sim_lo, pi_lo);
                    err_im = add_up(err_im, add_up(mul_up(f_im_abs[idx], cr[idx]), mul_up(ca[idx], f_im_rad[idx])));
                }
                return {Iv{sre_lo, sre_hi} + iv_ball(err_re), Iv{sim_lo, sim_hi} + iv_ball(err_im)};
            };

            for (int q = 2; q <= max_q; ++q) phi_val[q] = eval_func(q - 2);
            for (size_t bi = 0; bi < blocks_vec.size(); ++bi) {
                CIv acc{{0,0},{0,0}};
                for (const auto& [deg, c] : block_u_poly[bi]) acc = acc + phi_val[deg] * c;
                block_val[bi] = acc;
            }

            std::vector<CIv> p2k_v(max_p + 1), p2km1_v(max_p + 1);
            CDisk phi2_disk = cdisk_from_civ(phi_val[2]);
            for (int p = 0; p <= max_p; ++p) {
                if (k - p >= 0) p2k_v[p] = civ_from_cdisk(cdisk_pow(phi2_disk, k - p));
                if (k - 1 - p >= 0) p2km1_v[p] = civ_from_cdisk(cdisk_pow(phi2_disk, k - 1 - p));
            }
            for (int id = 0; id < n_Rk; ++id) {
                CIv acc{{0,0},{0,0}};
                for (const auto& pts : Rk_compiled[id]) {
                    CIv term = p2k_v[pts.p] * pts.coeff;
                    for (int bid : pts.block_ids) term = term * block_val[bid];
                    acc = acc + term;
                }
                Rk_val[id] = acc;
            }
            for (int mc_i = 0; mc_i < n_Jmc; ++mc_i) {
                CIv acc{{0,0},{0,0}};
                for (const auto& pts : Rkm1_compiled[mc_i]) {
                    CIv term = p2km1_v[pts.p] * pts.coeff;
                    for (int bid : pts.block_ids) term = term * block_val[bid];
                    acc = acc + term;
                }
                Rkm1_val[mc_i] = acc;
            }

            CIv z{sigma_iv, yg_iv};
            Iv zn2 = z.re * z.re + z.im * z.im;
            CIv zinv{z.re / zn2, -z.im / zn2};
            std::vector<CIv> zD(2 * max_d + 1);
            zD[0] = zinv;
            for (int D = 1; D <= 2 * max_d; ++D) zD[D] = (zD[D - 1] * zinv) * iv_pt(static_cast<double>(D));

            CIv GI_v{{0,0},{0,0}};
            for (const auto& f2c : F2_compiled) GI_v = GI_v + (zD[f2c.D] * Rk_val[f2c.rk_id]) * f2c.weight;

            CIv GJ_v{{0,0},{0,0}};
            for (int mc_i = 0; mc_i < n_Jmc; ++mc_i) {
                CIv W_v = eval_func(n_phi + mc_i);
                GJ_v = GJ_v + (W_v * Rkm1_val[mc_i]);
            }

            Iv sy, cy;
            iv_sincos_q69(y_q55 << 14, sy, cy);
            CIv ez{e_sigma * cy, e_sigma * sy};
            Iv wg_hy = hy_iv * iv_pt(WG[g]);
            
            panel_I  = panel_I  + wg_hy * (ez * GI_v).re;
            panel_J0 = panel_J0 + wg_hy * (ez * GJ_v).re;
        }

        total_I  = total_I  + panel_I  + iv_ball(panel_rem_I);
        total_J0 = total_J0 + panel_J0 + iv_ball(panel_rem_J0);
    }

    double base_r_hi = div_up(S2, Y_max);
    if (k >= 10 && base_r_hi >= 0.95) fail("Y_max too small");
    double base_r_k_hi = pow_up(base_r_hi, k);
    double base_r_km1_hi = pow_up(base_r_hi, k - 1);
    double tail_I = 0.0;
    for (const auto& f2c : F2_compiled) {
        int D = f2c.D;
        double df = 1.0;
        for (int f = 1; f <= D; ++f) df = mul_up(df, static_cast<double>(f));
        double denom_lo = mul_dn(static_cast<double>(k + D), pow_dn(Y_max, D));
        for (const auto& pts : Rk_compiled[f2c.rk_id]) {
            double cp = pts.coeff.hi;
            for (int bid : pts.block_ids) cp = mul_up(cp, block_l1[bid]);
            double num_hi = mul_up(mul_up(e_sigma.hi, iv_abs_hi(f2c.weight)),
                                   mul_up(mul_up(df, cp), base_r_k_hi));
            tail_I = add_up(tail_I, div_up(num_hi, denom_lo));
        }
    }
    double tail_J0 = 0.0;
    for (int mc_i = 0; mc_i < n_Jmc; ++mc_i) {
        double cw = Wmc_ibp_const[mc_i];
        for (const auto& pts : Rkm1_compiled[mc_i]) {
            double cp = pts.coeff.hi;
            for (int bid : pts.block_ids) cp = mul_up(cp, block_l1[bid]);
            double num_hi = mul_up(mul_up(e_sigma.hi, cw), mul_up(cp, base_r_km1_hi));
            tail_J0 = add_up(tail_J0, div_up(num_hi, static_cast<double>(k - 1)));
        }
    }

    Iv inv_pi = iv_pt(1.0) / PI_IV;
    return {(total_I + iv_ball(tail_I)) * inv_pi, (total_J0 + iv_ball(tail_J0)) * inv_pi};
}

void run_small_k2_control() {
    std::map<int, int64_t> mu0;
    std::vector<MBTerm> terms = {{1, {2}, 1}};
    // Exact closed-form benchmark on R_2 for F(t_1, t_2) = (1 - t_1 - t_2)((1+3 t_1)^{-1}(1+3 t_2)^{-1})((1+3 t_1)^{-2} + (1+3 t_2)^{-2}),
    // tested across two distinct dyadic contours sigma = 36/8 = 4.5 and sigma = 48/8 = 6.0 with S = 1.
    auto [I4, J4] = enclose_bromwich(2, 3, 1, mu0, terms, 36, 1);
    auto [I5, J5] = enclose_bromwich(2, 3, 1, mu0, terms, 48, 1);
    double I_ref = 2.939286741084964e-02;
    double J_ref = 1.159682618428390e-02;
    if (!(I4.lo <= I_ref && I_ref <= I4.hi && I5.lo <= I_ref && I_ref <= I5.hi)) fail("k=2 control I2 outside certified interval");
    if (!(J4.lo <= J_ref && J_ref <= J4.hi && J5.lo <= J_ref && J_ref <= J5.hi)) fail("k=2 control J0 outside certified interval");
    std::fesetround(FE_TONEAREST);
    std::cout << std::scientific << std::setprecision(8)
              << "CPP K2 CONTROL PASSED: I2 in [" << I4.lo << ", " << I4.hi
              << "], J0 in [" << J4.lo << ", " << J4.hi << "]\n";
}

int main(int argc, char** argv) {
    init_constants();
    if (argc >= 2 && std::string(argv[1]) == "--small-k2-control") {
        run_small_k2_control();
        return 0;
    }
    if (argc < 2) fail("usage: verify_multibody53 <witness.json> [--use-single-channel-control] [--override-target NUM DEN]");

    std::string path = argv[1];
    bool use_1ch = false, has_ov = false;
    int64_t ov_num = 0, ov_den = 1;
    for (int i = 2; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--use-single-channel-control") use_1ch = true;
        else if (arg == "--override-target" && i + 2 < argc) {
            has_ov = true; ov_num = std::stoll(argv[++i]); ov_den = std::stoll(argv[++i]);
        } else fail("unknown flag: " + arg);
    }

    std::ifstream ifs(path);
    if (!ifs) fail("cannot open witness: " + path);
    std::stringstream ss; ss << ifs.rdbuf();
    std::string content = ss.str();

    int k = static_cast<int>(find_int_json(content, "k"));
    int N = static_cast<int>(find_int_json(content, "N"));
    if (k != N + 1 || k < 2) fail("invalid k / N");
    int64_t A_num = find_int_json(content, "A_num");
    int64_t A_den = find_int_json(content, "A_den");
    if (A_num <= 0 || A_den != 1) fail("expected integer A_num > 0 and A_den == 1");
    int64_t coeff_den = find_int_json(content, "coeff_den");
    int64_t t_num = has_ov ? ov_num : find_int_json(content, "target_num");
    int64_t t_den = has_ov ? ov_den : find_int_json(content, "target_den");

    std::map<int, int64_t> mu_map;
    std::vector<MBTerm> cterms;
    if (use_1ch) {
        cterms = parse_mb_array(content, "single_channel_control_terms");
    } else {
        auto cm_pos = content.find("\"centered_mu\"");
        auto cm_rb = content.find('}', cm_pos);
        std::string cm_str = content.substr(cm_pos, cm_rb - cm_pos + 1);
        for (int m = 1; m <= 4; ++m) {
            if (cm_str.find("\"" + std::to_string(m) + "\"") != std::string::npos)
                mu_map[m] = find_int_json(cm_str, std::to_string(m));
        }
        cterms = parse_mb_array(content, "centered_terms");
        auto raw_terms = parse_mb_array(content, "terms");

        std::map<std::pair<int, std::vector<int>>, __int128> expanded, raw_map;
        for (const auto& ct : cterms) {
            int R = static_cast<int>(ct.modes.size());
            for (int mask = 0; mask < (1 << R); ++mask) {
                std::vector<int> sub;
                __int128 pneg = 1;
                for (int r = 0; r < R; ++r) {
                    if ((mask >> r) & 1) sub.push_back(ct.modes[r]);
                    else pneg *= -static_cast<__int128>(mu_map.at(ct.modes[r]));
                }
                std::sort(sub.begin(), sub.end());
                expanded[{ct.d, sub}] += ct.num * pneg;
            }
        }
        for (const auto& rt : raw_terms) raw_map[{rt.d, rt.modes}] += rt.num;
        for (const auto& [key, val] : expanded) if (val != raw_map[key]) fail("exact __int128 centered-to-raw mismatch");
        for (const auto& [key, val] : raw_map) if (val != expanded[key]) fail("exact __int128 raw-to-centered mismatch");
    }

    // Two distinct exact dyadic Bromwich contours: sigma = 37/8 = 4.625 and sigma = 41/8 = 5.125, S = 13.
    auto [I1, J1] = enclose_bromwich(k, A_num, coeff_den, mu_map, cterms, 37, 13);
    auto [I2, J2] = enclose_bromwich(k, A_num, coeff_den, mu_map, cterms, 41, 13);

    if (I1.lo <= 0.0 || I2.lo <= 0.0) fail("certified energy I_lo is not strictly positive");
    if (std::max(I1.lo, I2.lo) > std::min(I1.hi, I2.hi)) fail("Cauchy contour invariance failed on I");
    if (std::max(J1.lo, J2.lo) > std::min(J1.hi, J2.hi)) fail("Cauchy contour invariance failed on J0");

    Iv target_iv = iv_rat(t_num, t_den);
    Iv k_iv = iv_pt(static_cast<double>(k));
    Iv ratio1 = (k_iv * J1) / I1;
    Iv ratio2 = (k_iv * J2) / I2;
    Iv margin1 = (k_iv * Iv{J1.lo, J1.lo}) - (target_iv * Iv{I1.hi, I1.hi});
    Iv margin2 = (k_iv * Iv{J2.lo, J2.lo}) - (target_iv * Iv{I2.hi, I2.hi});

    if (margin1.lo <= 0.0 || margin2.lo <= 0.0) {
        std::fesetround(FE_TONEAREST);
        std::ostringstream oss;
        oss << std::fixed << std::setprecision(7)
            << "target " << t_num << "/" << t_den
            << " not met: certified ratio(4.625) in [" << ratio1.lo << ", " << ratio1.hi << "]";
        fail(oss.str());
    }

    std::fesetround(FE_TONEAREST);
    std::cout << std::scientific << std::setprecision(8)
              << "SCALED_13_106_ENCLOSURE_4.625: I=[" << I1.lo << ", " << I1.hi
              << "] J0=[" << J1.lo << ", " << J1.hi << "]\n"
              << "SCALED_13_106_ENCLOSURE_5.125: I=[" << I2.lo << ", " << I2.hi
              << "] J0=[" << J2.lo << ", " << J2.hi << "]\n";
    std::cout << std::fixed << std::setprecision(7)
              << "CPP MULTIBODY CERTIFIED: M_" << k << " > " << t_num << "/" << t_den
              << " | ratio_4.625=[" << ratio1.lo << ", " << ratio1.hi << "]"
              << " ratio_5.125=[" << ratio2.lo << ", " << ratio2.hi << "]"
              << " terms=" << cterms.size() << "\n";
    return 0;
}
