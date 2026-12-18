// Rigorous Outward-Rounded IEEE-754 Interval Arithmetic Verifier (C++20, FE_UPWARD)
// for the Three-Dimensional Payne-Polya-Weinberger Eigenvalue Sum Conjecture
// (ThreeDimPPWBartaCoverHolds).
//
// Compile: g++ -O3 -std=c++20 -frounding-math verify.cpp -o verify

#include <cfenv>
#include <cmath>
#include <cstdint>
#include <algorithm>
#include <array>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <map>

inline double keep_f64(double x) {
#if defined(__GNUC__) || defined(__clang__)
    asm volatile("" : "+x"(x));
#endif
    return x;
}

struct Iv {
    double lo, hi;
    constexpr Iv() : lo(0.0), hi(0.0) {}
    constexpr Iv(double v) : lo(v), hi(v) {}
    constexpr Iv(double l, double h) : lo(l), hi(h) {}

    static Iv from_int(int64_t n) {
        double hi = static_cast<double>(n);
        double neg_n = static_cast<double>(-n);
        double lo = -keep_f64(neg_n);
        return Iv(lo, hi);
    }
    static Iv rat(int64_t num, int64_t den);
    double mid() const { return 0.5 * (lo + hi); }
    double rad() const { return 0.5 * (hi - lo); }
    double abs_max() const { return std::max(std::abs(lo), std::abs(hi)); }
};

// All arithmetic assumes fesetround(FE_UPWARD) is active!
inline Iv operator+(const Iv& a, const Iv& b) {
    double nlo = keep_f64(-a.lo) + keep_f64(-b.lo);
    return Iv(-keep_f64(nlo), a.hi + b.hi);
}
inline Iv operator-(const Iv& a, const Iv& b) {
    double nlo = keep_f64(-a.lo) + b.hi;
    return Iv(-keep_f64(nlo), a.hi + keep_f64(-b.lo));
}
inline Iv operator-(const Iv& a) {
    return Iv(-a.hi, -a.lo);
}
inline Iv operator*(const Iv& a, const Iv& b) {
    double h1 = a.lo * b.lo, h2 = a.lo * b.hi, h3 = a.hi * b.lo, h4 = a.hi * b.hi;
    double hi = std::max({h1, h2, h3, h4});
    double na_lo = keep_f64(-a.lo), na_hi = keep_f64(-a.hi);
    double l1 = -keep_f64(na_lo * b.lo), l2 = -keep_f64(na_lo * b.hi), l3 = -keep_f64(na_hi * b.lo), l4 = -keep_f64(na_hi * b.hi);
    double lo = std::min({l1, l2, l3, l4});
    return Iv(lo, hi);
}
inline Iv sqr(const Iv& a) {
    if (a.lo >= 0.0) return Iv(-((-a.lo) * a.lo), a.hi * a.hi);
    if (a.hi <= 0.0) return Iv(-((-a.hi) * a.hi), a.lo * a.lo);
    double m = std::max(-a.lo, a.hi);
    return Iv(0.0, m * m);
}
inline Iv operator/(const Iv& a, const Iv& b) {
    if (b.lo <= 0.0 && b.hi >= 0.0) {
        throw std::runtime_error("Interval division by interval containing zero");
    }
    // 1/b in [lo_inv, hi_inv]
    double inv_hi = (b.lo > 0.0) ? (1.0 / b.lo) : -((-1.0) / b.lo);
    double inv_lo = (b.lo > 0.0) ? -((-1.0) / b.hi) : (1.0 / b.hi);
    // Careful outward division directly:
    double h1 = a.lo / b.lo, h2 = a.lo / b.hi, h3 = a.hi / b.lo, h4 = a.hi / b.hi;
    double hi = std::max({h1, h2, h3, h4});
    double na_lo = keep_f64(-a.lo), na_hi = keep_f64(-a.hi);
    double l1 = -keep_f64(na_lo / b.lo), l2 = -keep_f64(na_lo / b.hi), l3 = -keep_f64(na_hi / b.lo), l4 = -keep_f64(na_hi / b.hi);
    double lo = std::min({l1, l2, l3, l4});
    (void)inv_hi; (void)inv_lo;
    return Iv(lo, hi);
}
inline Iv Iv::rat(int64_t num, int64_t den) {
    return Iv::from_int(num) / Iv::from_int(den);
}
inline Iv hull(const Iv& a, const Iv& b) {
    return Iv(std::min(a.lo, b.lo), std::max(a.hi, b.hi));
}

// First-principles constants under FE_UPWARD
Iv atan_inv_int(int64_t q) {
    // atan(1/q) = sum_{k=0}^{21} (-1)^k / ((2k+1) q^{2k+1}) + R, |R| <= 1 / (45 q^{45})
    Iv inv_q = Iv::rat(1, q);
    Iv inv_q2 = sqr(inv_q);
    Iv p = inv_q;
    Iv sum(0.0);
    for (int k = 0; k < 22; ++k) {
        Iv term = p / Iv::from_int(2 * k + 1);
        if (k % 2 == 0) sum = sum + term;
        else sum = sum - term;
        p = p * inv_q2;
    }
    Iv rem = p / Iv::from_int(45);
    return sum + Iv(-rem.hi, rem.hi);
}

Iv compute_pi() {
    return Iv::from_int(16) * atan_inv_int(5) - Iv::from_int(4) * atan_inv_int(239);
}

Iv sin_iv(const Iv& x) {
    // Valid for |x| <= 8: 22-term alternating Taylor series + remainder |x|^45 / 45!
    Iv x2 = sqr(x);
    Iv p = x;
    Iv sum(0.0);
    for (int k = 0; k < 22; ++k) {
        if (k % 2 == 0) sum = sum + p;
        else sum = sum - p;
        p = (p * x2) / Iv::from_int((2 * k + 2) * (2 * k + 3));
    }
    double r = p.abs_max();
    return sum + Iv(-r, r);
}

Iv cos_iv(const Iv& x) {
    Iv x2 = sqr(x);
    Iv p(1.0);
    Iv sum(0.0);
    for (int k = 0; k < 22; ++k) {
        if (k % 2 == 0) sum = sum + p;
        else sum = sum - p;
        p = (p * x2) / Iv::from_int((2 * k + 1) * (2 * k + 2));
    }
    double r = p.abs_max();
    return sum + Iv(-r, r);
}

struct Constants3D {
    Iv pi, pi2, j32, j32_2, gamma3, Delta3, Delta3_claim, overclaim_delta, Hw0_at_1;
    std::array<Iv, 38> d_u, n_u, qD2_u, qN2_u, rw_u;
    Iv tail_CD, tail_CN, tail_Crw;
};

Constants3D init_constants() {
    Constants3D C;
    C.pi = compute_pi();
    C.pi2 = sqr(C.pi);
    // Bisect f(x) = sin(x) - x cos(x) on [4.0, 4.7]
    double lo = 4.4, hi = 4.6;
    auto f_pt = [](double v) -> Iv {
        Iv xv(v, v);
        return sin_iv(xv) - xv * cos_iv(xv);
    };
    if (!(f_pt(lo).lo > 0.0 && f_pt(hi).hi < 0.0)) {
        throw std::runtime_error("Initial j_{3/2,1} bracket failed");
    }
    for (int it = 0; it < 60; ++it) {
        double mid = 0.5 * (lo + hi);
        Iv fm = f_pt(mid);
        if (fm.lo > 0.0) lo = mid;
        else if (fm.hi < 0.0) hi = mid;
        else break;
    }
    // Widen slightly until strict sign change is certified
    double eps = 1e-15;
    while (!(f_pt(lo).lo > 0.0)) { lo = -((-lo) + eps); eps *= 2.0; }
    eps = 1e-15;
    while (!(f_pt(hi).hi < 0.0)) { hi = hi + eps; eps *= 2.0; }
    // Verify [lo, hi] subset (pi, 3*pi/2) and strict monotonicity f'(x) = x sin(x) < 0 on [lo, hi]
    if (!(lo > C.pi.hi && hi < (Iv::rat(3, 2) * C.pi).lo)) {
        throw std::runtime_error("j_{3/2,1} bracket not inside (pi, 3*pi/2)");
    }
    Iv j_iv(lo, hi);
    if (!((j_iv * sin_iv(j_iv)).hi < 0.0)) {
        throw std::runtime_error("Strict monotonicity of sin(x) - x cos(x) failed");
    }
    C.j32 = j_iv;
    C.j32_2 = sqr(C.j32);
    C.gamma3 = -sin_iv(C.j32);
    if (!(C.gamma3.lo > 0.97)) throw std::runtime_error("gamma3 positivity failed");
    C.Delta3 = C.j32_2 - C.pi2;
    C.Delta3_claim = C.Delta3;
    C.overclaim_delta = Iv(0.0);
    C.Hw0_at_1 = (C.Delta3 - Iv::from_int(2)) / Iv::from_int(12);

    // Precompute ODE series around t = 1 (u = 1 - t in [0, 1/4]) + rigorous outward-rounded inductive tail bounds!
    C.d_u.fill(Iv(0.0)); C.n_u.fill(Iv(0.0));
    C.d_u[1] = Iv(1.0); C.n_u[1] = Iv(1.0);
    for (int m = 1; m <= 36; ++m) {
        C.d_u[m + 1] = (Iv::from_int(m * (4 * m + 2)) * C.d_u[m] - C.pi2 * C.d_u[m - 1]) / Iv::from_int(4 * m * (m + 1));
        C.n_u[m + 1] = (Iv::from_int(m * (4 * m + 6)) * C.n_u[m] - C.j32_2 * C.n_u[m - 1]) / Iv::from_int(4 * m * (m + 1));
    }
    // Certify inductive tail bound for m >= 24:
    // |d_m| <= CD for all m >= 36, |n_m| <= CN * (6/5)^m for all m >= 36!
    Iv ratio_D = Iv::rat(4 * 24 + 2, 4 * 24 + 4) + C.pi2 / Iv::from_int(4 * 24 * 25);
    Iv rho = Iv::rat(6, 5);
    Iv ratio_N = (Iv::rat(4 * 24 + 6, 4 * 24 + 4) / rho) + (C.j32_2 / (sqr(rho) * Iv::from_int(4 * 24 * 25)));
    if (!(ratio_D.hi < 1.0 && ratio_N.hi < 1.0)) {
        throw std::runtime_error("ODE tail induction step failed");
    }
    C.tail_CD = Iv(std::max(C.d_u[36].abs_max(), C.d_u[37].abs_max()));
    Iv rho_p(1.0);
    Iv CD_all(0.0), CN_all(0.0), CN_36_37(0.0);
    for (int m = 1; m <= 37; ++m) {
        rho_p = rho_p * rho;
        Iv dm_abs(C.d_u[m].abs_max());
        Iv nm_scaled = Iv(C.n_u[m].abs_max()) / rho_p;
        if (dm_abs.hi > CD_all.hi) CD_all = Iv(dm_abs.hi);
        if (nm_scaled.hi > CN_all.hi) CN_all = Iv(nm_scaled.hi);
        if (m >= 36 && nm_scaled.hi > CN_36_37.hi) CN_36_37 = Iv(nm_scaled.hi);
    }
    C.tail_CN = CN_36_37;
    // rw_k = (qD^2)_{k+2} - (qN^2)_{k+2} + (qN^2)_{k+1}:
    // |(qD^2)_j| <= (j+1)*CD_all^2, |(qN^2)_j| <= (j+1)*(rho*CN_all)^2 * rho^j
    // For k >= 34, (k+3) <= 37 * (21/20)^(k - 34) <= 37 * (21/20)^k, and (6/5)*(21/20) = 126/100 = 63/50!
    Iv c1 = sqr(CD_all);
    Iv c2 = sqr(rho * CN_all) * (sqr(rho) + rho);
    C.tail_Crw = Iv::from_int(37) * (c1 + c2);

    for (int k = 0; k <= 36; ++k) {
        Iv sd(0.0), sn(0.0);
        for (int a = 0; a <= k; ++a) {
            sd = sd + C.d_u[a + 1] * C.d_u[k - a + 1];
            sn = sn + C.n_u[a + 1] * C.n_u[k - a + 1];
        }
        C.qD2_u[k] = sd;
        C.qN2_u[k] = sn;
    }
    for (int k = 0; k <= 34; ++k) {
        C.rw_u[k] = C.qD2_u[k + 2] - C.qN2_u[k + 2] + C.qN2_u[k + 1];
    }
    return C;
}

// 1D Radial Spherical Bessel Evaluation on I_t = [ta, tb] subset [0, 1]
// Uses Taylor-1 (midpoint + derivative over I_t) for sharp O(dt^2) enclosures!
struct RadialRaw {
    Iv p, pd1, pd2, pd3, pd4, pd5;
    Iv F, Fp, Fpp, Fppp;
    Iv Hw0, Hw0p, Hw0pp, Hw0ppp;
    Iv w0, w0_d1, w0_d2, w0_d3, w0_d4, w0_d5;
    Iv K0, K0p, K0pp;
    Iv u0_rad, u0_rad_p, u0_rad_pp, u0_rad_ppp, u0_rad_4;
    Iv S0, S0p, S0pp, S0ppp, B0, B0p, B0pp, B0ppp;
};

RadialRaw eval_radial_raw(const Constants3D& C, const Iv& t) {
    RadialRaw R;
    Iv u = Iv(1.0) - t;

    if (t.lo >= 0.75) {
        double u_hi = std::max(0.0, u.hi);
        if (u_hi > 0.2500001) throw std::runtime_error("u_hi > 0.25 in near-1 branch");
        double um = 0.5 * (u.lo + u.hi);
        Iv Ium(um, um);
        Iv du = u - Ium;

        auto eval_u_series6 = [&](const auto& coeff_arr, int n_terms, int offset, const Iv& C_tail, const Iv& rho_iv) -> std::array<Iv, 6> {
            std::array<Iv, 38> upm;
            upm[0] = Iv(1.0);
            for (int m = 1; m <= n_terms; ++m) upm[m] = upm[m - 1] * Ium;
            Iv gm[6] = {Iv(0.0), Iv(0.0), Iv(0.0), Iv(0.0), Iv(0.0), Iv(0.0)};
            for (int m = 0; m < n_terms; ++m) {
                const Iv& c = coeff_arr[m + offset];
                gm[0] = gm[0] + c * upm[m];
                if (m >= 1) gm[1] = gm[1] + Iv::from_int(m) * c * upm[m - 1];
                if (m >= 2) gm[2] = gm[2] + Iv::from_int(m * (m - 1)) * c * upm[m - 2];
                if (m >= 3) gm[3] = gm[3] + Iv::from_int(m * (m - 1) * (m - 2)) * c * upm[m - 3];
                if (m >= 4) gm[4] = gm[4] + Iv::from_int(int64_t(m) * (m - 1) * (m - 2) * (m - 3)) * c * upm[m - 4];
                if (m >= 5) gm[5] = gm[5] + Iv::from_int(int64_t(m) * (m - 1) * (m - 2) * (m - 3) * (m - 4)) * c * upm[m - 5];
            }
            Iv alpha_m = rho_iv * Ium;
            Iv om_m = Iv(1.0) - alpha_m;
            if (!(om_m.lo > 0.0)) throw std::runtime_error("Series radius exceeded at midpoint");
            for (int r = 0; r < 6; ++r) {
                Iv p_al(1.0), rho_r(1.0), den(1.0);
                for (int i = 0; i < n_terms - r; ++i) p_al = p_al * alpha_m;
                for (int i = 0; i < r + offset; ++i) rho_r = rho_r * rho_iv;
                int64_t comb = 1;
                for (int i = 0; i < r; ++i) comb *= (n_terms - i);
                for (int i = 0; i <= r; ++i) den = den * om_m;
                Iv err_iv = (C_tail * rho_r * Iv::from_int(comb) * p_al) / den;
                gm[r] = gm[r] + Iv(-err_iv.hi, err_iv.hi);
            }
            Iv Iuhi(u_hi, u_hi);
            Iv sum6(0.0), up_hi(1.0);
            for (int m = 6; m < n_terms; ++m) {
                Iv cm_abs(coeff_arr[m + offset].abs_max());
                int64_t fac6 = int64_t(m) * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5);
                sum6 = sum6 + Iv::from_int(fac6) * cm_abs * up_hi;
                up_hi = up_hi * Iuhi;
            }
            Iv alpha_hi = rho_iv * Iuhi;
            Iv om_hi = Iv(1.0) - alpha_hi;
            if (!(om_hi.lo > 0.0)) throw std::runtime_error("Series radius exceeded at u_hi");
            Iv p_al6(1.0), rho_base(1.0), den6(1.0);
            for (int i = 0; i < n_terms - 6; ++i) p_al6 = p_al6 * alpha_hi;
            for (int i = 0; i < 6 + offset; ++i) rho_base = rho_base * rho_iv;
            int64_t comb6 = int64_t(n_terms) * (n_terms - 1) * (n_terms - 2) * (n_terms - 3) * (n_terms - 4) * (n_terms - 5);
            for (int i = 0; i < 7; ++i) den6 = den6 * om_hi;
            sum6 = sum6 + (C_tail * rho_base * Iv::from_int(comb6) * p_al6) / den6;
            Iv g6(-sum6.hi, sum6.hi);

            Iv du2 = sqr(du), du3 = du2 * du, du4 = sqr(du2), du5 = du4 * du, du6 = sqr(du3);
            Iv u5 = gm[5] + g6 * du;
            Iv u4 = gm[4] + gm[5] * du + Iv(0.5) * g6 * du2;
            Iv u3 = gm[3] + gm[4] * du + Iv(0.5) * gm[5] * du2 + (g6 / Iv::from_int(6)) * du3;
            Iv u2_d = gm[2] + gm[3] * du + Iv(0.5) * gm[4] * du2 + (gm[5] / Iv::from_int(6)) * du3 + (g6 / Iv::from_int(24)) * du4;
            Iv u1 = gm[1] + gm[2] * du + Iv(0.5) * gm[3] * du2 + (gm[4] / Iv::from_int(6)) * du3 + (gm[5] / Iv::from_int(24)) * du4 + (g6 / Iv::from_int(120)) * du5;
            Iv u0 = gm[0] + gm[1] * du + Iv(0.5) * gm[2] * du2 + (gm[3] / Iv::from_int(6)) * du3 + (gm[4] / Iv::from_int(24)) * du4 + (gm[5] / Iv::from_int(120)) * du5 + (g6 / Iv::from_int(720)) * du6;
            return {u0, -u1, u2_d, -u3, u4, -u5};
        };

        auto qD_a = eval_u_series6(C.d_u, 36, 1, C.tail_CD, Iv(1.0));
        auto qN_a = eval_u_series6(C.n_u, 36, 1, C.tail_CN, Iv::rat(6, 5));
        auto rw_a = eval_u_series6(C.rw_u, 34, 0, C.tail_Crw, Iv::rat(63, 50));

        Iv qD = qD_a[0], qDp = qD_a[1], qDpp = qD_a[2], qDppp = qD_a[3], qD4 = qD_a[4], qD5 = qD_a[5];
        Iv qN = qN_a[0], qNp = qN_a[1], qNpp = qN_a[2], qNppp = qN_a[3], qN4 = qN_a[4], qN5 = qN_a[5];

        R.p = qN / qD;
        R.pd1 = (qNp - R.p * qDp) / qD;
        R.pd2 = (qNpp - Iv::from_int(2) * R.pd1 * qDp - R.p * qDpp) / qD;
        R.pd3 = (qNppp - Iv::from_int(3) * R.pd2 * qDp - Iv::from_int(3) * R.pd1 * qDpp - R.p * qDppp) / qD;
        R.pd4 = (qN4 - Iv::from_int(4) * R.pd3 * qDp - Iv::from_int(6) * R.pd2 * qDpp - Iv::from_int(4) * R.pd1 * qDppp - R.p * qD4) / qD;
        R.pd5 = (qN5 - Iv::from_int(5) * R.pd4 * qDp - Iv::from_int(10) * R.pd3 * qDpp - Iv::from_int(10) * R.pd2 * qDppp - Iv::from_int(5) * R.pd1 * qD4 - R.p * qD5) / qD;

        Iv Qr = qDp / qD;
        Iv Qrp = (qDpp - Qr * qDp) / qD;
        Iv Qrpp = (qDppp - Iv::from_int(2) * Qrp * qDp - Qr * qDpp) / qD;
        Iv Qrppp = (qD4 - Iv::from_int(3) * Qrpp * qDp - Iv::from_int(3) * Qrp * qDpp - Qr * qDppp) / qD;
        Iv Qr4 = (qD5 - Iv::from_int(4) * Qrppp * qDp - Iv::from_int(6) * Qrpp * qDpp - Iv::from_int(4) * Qrp * qDppp - Qr * qD4) / qD;
        R.F = Iv(-1.0) + u * Qr;
        R.Fp = -Qr + u * Qrp;
        R.Fpp = Iv::from_int(-2) * Qrp + u * Qrpp;
        R.Fppp = Iv::from_int(-3) * Qrpp + u * Qrppp;
        Iv F4 = Iv::from_int(-4) * Qrppp + u * Qr4;

        Iv g0 = sqr(qD);
        Iv g1 = Iv::from_int(2) * qD * qDp;
        Iv g2 = Iv::from_int(2) * (sqr(qDp) + qD * qDpp);
        Iv g3 = Iv::from_int(2) * (Iv::from_int(3) * qDp * qDpp + qD * qDppp);
        Iv g4 = Iv::from_int(2) * (Iv::from_int(3) * sqr(qDpp) + Iv::from_int(4) * qDp * qDppp + qD * qD4);
        Iv g5 = Iv::from_int(2) * (Iv::from_int(10) * qDpp * qDppp + Iv::from_int(5) * qDp * qD4 + qD * qD5);
        R.Hw0 = rw_a[0] / g0;
        R.Hw0p = (rw_a[1] - R.Hw0 * g1) / g0;
        R.Hw0pp = (rw_a[2] - Iv::from_int(2) * R.Hw0p * g1 - R.Hw0 * g2) / g0;
        R.Hw0ppp = (rw_a[3] - Iv::from_int(3) * R.Hw0pp * g1 - Iv::from_int(3) * R.Hw0p * g2 - R.Hw0 * g3) / g0;
        Iv Hw0_4 = (rw_a[4] - Iv::from_int(4) * R.Hw0ppp * g1 - Iv::from_int(6) * R.Hw0pp * g2 - Iv::from_int(4) * R.Hw0p * g3 - R.Hw0 * g4) / g0;
        Iv Hw0_5 = (rw_a[5] - Iv::from_int(5) * Hw0_4 * g1 - Iv::from_int(10) * R.Hw0ppp * g2 - Iv::from_int(10) * R.Hw0pp * g3 - Iv::from_int(5) * R.Hw0p * g4 - R.Hw0 * g5) / g0;

        Iv u2 = sqr(u);
        R.w0 = u2 * R.Hw0;
        R.w0_d1 = Iv::from_int(-2) * u * R.Hw0 + u2 * R.Hw0p;
        R.w0_d2 = Iv::from_int(2) * R.Hw0 - Iv::from_int(4) * u * R.Hw0p + u2 * R.Hw0pp;
        R.w0_d3 = Iv::from_int(6) * R.Hw0p - Iv::from_int(6) * u * R.Hw0pp + u2 * R.Hw0ppp;
        R.w0_d4 = Iv::from_int(12) * R.Hw0pp - Iv::from_int(8) * u * R.Hw0ppp + u2 * Hw0_4;
        R.w0_d5 = Iv::from_int(20) * R.Hw0ppp - Iv::from_int(10) * u * Hw0_4 + u2 * Hw0_5;

        R.K0 = R.Hw0 * R.F;
        R.K0p = R.Hw0p * R.F + R.Hw0 * R.Fp;
        R.K0pp = R.Hw0pp * R.F + Iv::from_int(2) * R.Hw0p * R.Fp + R.Hw0 * R.Fpp;
        Iv K0ppp = R.Hw0ppp * R.F + Iv::from_int(3) * R.Hw0pp * R.Fp + Iv::from_int(3) * R.Hw0p * R.Fpp + R.Hw0 * R.Fppp;
        Iv K0_4 = Hw0_4 * R.F + Iv::from_int(4) * R.Hw0ppp * R.Fp + Iv::from_int(6) * R.Hw0pp * R.Fpp + Iv::from_int(4) * R.Hw0p * R.Fppp + R.Hw0 * F4;

        R.u0_rad = u * R.K0;
        R.u0_rad_p = -R.K0 + u * R.K0p;
        R.u0_rad_pp = Iv::from_int(-2) * R.K0p + u * R.K0pp;
        R.u0_rad_ppp = Iv::from_int(-3) * R.K0pp + u * K0ppp;
        R.u0_rad_4 = Iv::from_int(-4) * K0ppp + u * K0_4;

        Iv h_an = R.p + t * R.pd1;
        Iv h_an_p = Iv::from_int(2) * R.pd1 + t * R.pd2;
        Iv h_an_pp = Iv::from_int(3) * R.pd2 + t * R.pd3;
        Iv h_an_ppp = Iv::from_int(4) * R.pd3 + t * R.pd4;
        Iv F2 = sqr(R.F);
        Iv F2_1 = Iv::from_int(2) * R.F * R.Fp;
        Iv F2_2 = Iv::from_int(2) * (sqr(R.Fp) + R.F * R.Fpp);
        Iv F2_3 = Iv::from_int(2) * (Iv::from_int(3) * R.Fp * R.Fpp + R.F * R.Fppp);
        Iv hf2 = R.Hw0 * F2;
        Iv hf2_p = R.Hw0p * F2 + R.Hw0 * F2_1;
        Iv hf2_pp = R.Hw0pp * F2 + Iv::from_int(2) * R.Hw0p * F2_1 + R.Hw0 * F2_2;
        Iv hf2_ppp = R.Hw0ppp * F2 + Iv::from_int(3) * R.Hw0pp * F2_1 + Iv::from_int(3) * R.Hw0p * F2_2 + R.Hw0 * F2_3;
        R.S0 = Iv::from_int(2) * R.w0_d2 + Iv::from_int(4) * R.u0_rad_p + Iv::from_int(4) * hf2
               + Iv::from_int(4) * R.pd1 * h_an - C.Delta3 * sqr(R.p);
        R.S0p = Iv::from_int(2) * R.w0_d3 + Iv::from_int(4) * R.u0_rad_pp + Iv::from_int(4) * hf2_p
                + Iv::from_int(4) * (R.pd2 * h_an + R.pd1 * h_an_p)
                - Iv::from_int(2) * C.Delta3 * R.p * R.pd1;
        R.S0pp = Iv::from_int(2) * R.w0_d4 + Iv::from_int(4) * R.u0_rad_ppp + Iv::from_int(4) * hf2_pp
                 + Iv::from_int(4) * (R.pd3 * h_an + Iv::from_int(2) * R.pd2 * h_an_p + R.pd1 * h_an_pp)
                 - Iv::from_int(2) * C.Delta3 * (sqr(R.pd1) + R.p * R.pd2);
        R.S0ppp = Iv::from_int(2) * R.w0_d5 + Iv::from_int(4) * R.u0_rad_4 + Iv::from_int(4) * hf2_ppp
                  + Iv::from_int(4) * (R.pd4 * h_an + Iv::from_int(3) * R.pd3 * h_an_p + Iv::from_int(3) * R.pd2 * h_an_pp + R.pd1 * h_an_ppp)
                  - Iv::from_int(2) * C.Delta3 * (Iv::from_int(3) * R.pd1 * R.pd2 + R.p * R.pd3);
    } else {
        double tm = 0.5 * (t.lo + t.hi);
        Iv Im(tm, tm);
        Iv dt = t - Im;
        Iv zDm = C.pi2 * Im;
        Iv Dm[6];
        for (int r = 0; r < 6; ++r) {
            Iv term = Iv::from_int(2);
            for (int i = 0; i < r; ++i) term = -(term * C.pi2);
            int64_t fac_num = 1, fac_den = 1;
            for (int i = 1; i <= r; ++i) fac_num *= i;
            for (int i = 1; i <= 2 * r + 1; ++i) fac_den *= i;
            term = term * Iv::rat(fac_num, fac_den);
            Iv acc(0.0);
            for (int m = 0; m < 18; ++m) {
                acc = acc + term;
                term = -(term * zDm * Iv::rat(m + r + 1, int64_t(m + 1) * (2 * m + 2 * r + 2) * (2 * m + 2 * r + 3)));
            }
            double rem = term.abs_max();
            Dm[r] = acc + Iv(-rem, rem);
        }
        Iv zD_hi = C.pi2 * Iv(t.hi, t.hi);
        Iv pi2_6 = sqr(C.pi2) * sqr(sqr(C.pi2));
        Iv tD6 = Iv::from_int(2) * pi2_6 * Iv::rat(720, 6227020800LL);
        Iv sumD6(0.0);
        for (int m = 0; m < 20; ++m) {
            sumD6 = sumD6 + tD6;
            tD6 = tD6 * zD_hi * Iv::rat(m + 7, int64_t(m + 1) * (2 * m + 14) * (2 * m + 15));
        }
        sumD6 = sumD6 + Iv::from_int(2) * tD6;
        Iv D6_iv(-sumD6.hi, sumD6.hi);

        Iv dt2 = sqr(dt), dt3 = dt2 * dt, dt4 = sqr(dt2), dt5 = dt4 * dt, dt6 = sqr(dt3);
        Iv D5 = Dm[5] + D6_iv * dt;
        Iv D4 = Dm[4] + Dm[5] * dt + Iv(0.5) * D6_iv * dt2;
        Iv D3 = Dm[3] + Dm[4] * dt + Iv(0.5) * Dm[5] * dt2 + (D6_iv / Iv::from_int(6)) * dt3;
        Iv D2 = Dm[2] + Dm[3] * dt + Iv(0.5) * Dm[4] * dt2 + (Dm[5] / Iv::from_int(6)) * dt3 + (D6_iv / Iv::from_int(24)) * dt4;
        Iv D1 = Dm[1] + Dm[2] * dt + Iv(0.5) * Dm[3] * dt2 + (Dm[4] / Iv::from_int(6)) * dt3 + (Dm[5] / Iv::from_int(24)) * dt4 + (D6_iv / Iv::from_int(120)) * dt5;
        Iv D0 = Dm[0] + Dm[1] * dt + Iv(0.5) * Dm[2] * dt2 + (Dm[3] / Iv::from_int(6)) * dt3 + (Dm[4] / Iv::from_int(24)) * dt4 + (Dm[5] / Iv::from_int(120)) * dt5 + (D6_iv / Iv::from_int(720)) * dt6;

        Iv zNm = C.j32_2 * Im;
        Iv pref = (Iv::from_int(4) * C.j32) / C.gamma3;
        Iv Nm[6];
        for (int r = 0; r < 6; ++r) {
            Iv term = pref * Iv::from_int(r + 1);
            for (int i = 0; i < r; ++i) term = -(term * C.j32_2);
            int64_t fac_num = 1, fac_den = 1;
            for (int i = 1; i <= r; ++i) fac_num *= i;
            for (int i = 1; i <= 2 * r + 3; ++i) fac_den *= i;
            term = term * Iv::rat(fac_num, fac_den);
            Iv acc(0.0);
            for (int m = 0; m < 20; ++m) {
                acc = acc + term;
                term = -(term * zNm * Iv::rat(m + r + 2, int64_t(m + 1) * (2 * m + 2 * r + 4) * (2 * m + 2 * r + 5)));
            }
            double rem = term.abs_max();
            Nm[r] = acc + Iv(-rem, rem);
        }
        Iv zN_hi = C.j32_2 * Iv(t.hi, t.hi);
        Iv j2_6 = sqr(C.j32_2) * sqr(sqr(C.j32_2));
        Iv tN6 = pref * Iv::from_int(7) * j2_6 * Iv::rat(720, 1307674368000LL);
        Iv sumN6(0.0);
        for (int m = 0; m < 24; ++m) {
            sumN6 = sumN6 + tN6;
            tN6 = tN6 * zN_hi * Iv::rat(m + 8, int64_t(m + 1) * (2 * m + 16) * (2 * m + 17));
        }
        sumN6 = sumN6 + Iv::from_int(2) * tN6;
        Iv N6_iv(-sumN6.hi, sumN6.hi);

        Iv N5 = Nm[5] + N6_iv * dt;
        Iv N4 = Nm[4] + Nm[5] * dt + Iv(0.5) * N6_iv * dt2;
        Iv N3 = Nm[3] + Nm[4] * dt + Iv(0.5) * Nm[5] * dt2 + (N6_iv / Iv::from_int(6)) * dt3;
        Iv N2 = Nm[2] + Nm[3] * dt + Iv(0.5) * Nm[4] * dt2 + (Nm[5] / Iv::from_int(6)) * dt3 + (N6_iv / Iv::from_int(24)) * dt4;
        Iv N1 = Nm[1] + Nm[2] * dt + Iv(0.5) * Nm[3] * dt2 + (Nm[4] / Iv::from_int(6)) * dt3 + (Nm[5] / Iv::from_int(24)) * dt4 + (N6_iv / Iv::from_int(120)) * dt5;
        Iv N0 = Nm[0] + Nm[1] * dt + Iv(0.5) * Nm[2] * dt2 + (Nm[3] / Iv::from_int(6)) * dt3 + (Nm[4] / Iv::from_int(24)) * dt4 + (Nm[5] / Iv::from_int(120)) * dt5 + (N6_iv / Iv::from_int(720)) * dt6;

        R.p = N0 / D0;
        R.pd1 = (N1 - R.p * D1) / D0;
        R.pd2 = (N2 - Iv::from_int(2) * R.pd1 * D1 - R.p * D2) / D0;
        R.pd3 = (N3 - Iv::from_int(3) * R.pd2 * D1 - Iv::from_int(3) * R.pd1 * D2 - R.p * D3) / D0;
        R.pd4 = (N4 - Iv::from_int(4) * R.pd3 * D1 - Iv::from_int(6) * R.pd2 * D2 - Iv::from_int(4) * R.pd1 * D3 - R.p * D4) / D0;
        R.pd5 = (N5 - Iv::from_int(5) * R.pd4 * D1 - Iv::from_int(10) * R.pd3 * D2 - Iv::from_int(10) * R.pd2 * D3 - Iv::from_int(5) * R.pd1 * D4 - R.p * D5) / D0;

        Iv Rd = D1 / D0;
        Iv Rdp = (D2 - Rd * D1) / D0;
        Iv Rdpp = (D3 - Iv::from_int(2) * Rdp * D1 - Rd * D2) / D0;
        Iv Rdppp = (D4 - Iv::from_int(3) * Rdpp * D1 - Iv::from_int(3) * Rdp * D2 - Rd * D3) / D0;
        Iv Rd4 = (D5 - Iv::from_int(4) * Rdppp * D1 - Iv::from_int(6) * Rdpp * D2 - Iv::from_int(4) * Rdp * D3 - Rd * D4) / D0;

        R.F = u * Rd;
        R.Fp = -Rd + u * Rdp;
        R.Fpp = Iv::from_int(-2) * Rdp + u * Rdpp;
        R.Fppp = Iv::from_int(-3) * Rdpp + u * Rdppp;

        Iv p2 = sqr(R.p);
        Iv p2_1 = Iv::from_int(2) * R.p * R.pd1;
        Iv p2_2 = Iv::from_int(2) * (sqr(R.pd1) + R.p * R.pd2);
        Iv p2_3 = Iv::from_int(2) * (Iv::from_int(3) * R.pd1 * R.pd2 + R.p * R.pd3);
        Iv p2_4 = Iv::from_int(2) * (Iv::from_int(3) * sqr(R.pd2) + Iv::from_int(4) * R.pd1 * R.pd3 + R.p * R.pd4);
        Iv p2_5 = Iv::from_int(2) * (Iv::from_int(10) * R.pd2 * R.pd3 + Iv::from_int(5) * R.pd1 * R.pd4 + R.p * R.pd5);
        R.w0 = Iv(1.0) - t * p2;
        R.w0_d1 = -(p2 + t * p2_1);
        R.w0_d2 = -(Iv::from_int(2) * p2_1 + t * p2_2);
        R.w0_d3 = -(Iv::from_int(3) * p2_2 + t * p2_3);
        R.w0_d4 = -(Iv::from_int(4) * p2_3 + t * p2_4);
        R.w0_d5 = -(Iv::from_int(5) * p2_4 + t * p2_5);

        Iv u2 = sqr(u);
        R.Hw0 = R.w0 / u2;
        R.Hw0p = (R.w0_d1 + Iv::from_int(2) * u * R.Hw0) / u2;
        R.Hw0pp = (R.w0_d2 + Iv::from_int(4) * u * R.Hw0p - Iv::from_int(2) * R.Hw0) / u2;

        R.K0 = R.Hw0 * R.F;
        R.K0p = R.Hw0p * R.F + R.Hw0 * R.Fp;
        R.K0pp = R.Hw0pp * R.F + Iv::from_int(2) * R.Hw0p * R.Fp + R.Hw0 * R.Fpp;

        R.u0_rad = R.w0 * Rd;
        R.u0_rad_p = R.w0_d1 * Rd + R.w0 * Rdp;
        R.u0_rad_pp = R.w0_d2 * Rd + Iv::from_int(2) * R.w0_d1 * Rdp + R.w0 * Rdpp;
        R.u0_rad_ppp = R.w0_d3 * Rd + Iv::from_int(3) * R.w0_d2 * Rdp + Iv::from_int(3) * R.w0_d1 * Rdpp + R.w0 * Rdppp;
        R.u0_rad_4 = R.w0_d4 * Rd + Iv::from_int(4) * R.w0_d3 * Rdp + Iv::from_int(6) * R.w0_d2 * Rdpp + Iv::from_int(4) * R.w0_d1 * Rdppp + R.w0 * Rd4;

        Iv h_an = R.p + t * R.pd1;
        Iv h_an_p = Iv::from_int(2) * R.pd1 + t * R.pd2;
        Iv h_an_pp = Iv::from_int(3) * R.pd2 + t * R.pd3;
        Iv h_an_ppp = Iv::from_int(4) * R.pd3 + t * R.pd4;
        Iv Rd2 = sqr(Rd);
        Iv Rd2_1 = Iv::from_int(2) * Rd * Rdp;
        Iv Rd2_2 = Iv::from_int(2) * (sqr(Rdp) + Rd * Rdpp);
        Iv Rd2_3 = Iv::from_int(2) * (Iv::from_int(3) * Rdp * Rdpp + Rd * Rdppp);
        Iv hf2 = R.w0 * Rd2;
        Iv hf2_p = R.w0_d1 * Rd2 + R.w0 * Rd2_1;
        Iv hf2_pp = R.w0_d2 * Rd2 + Iv::from_int(2) * R.w0_d1 * Rd2_1 + R.w0 * Rd2_2;
        Iv hf2_ppp = R.w0_d3 * Rd2 + Iv::from_int(3) * R.w0_d2 * Rd2_1 + Iv::from_int(3) * R.w0_d1 * Rd2_2 + R.w0 * Rd2_3;
        R.S0 = Iv::from_int(2) * R.w0_d2 + Iv::from_int(4) * R.u0_rad_p + Iv::from_int(4) * hf2
               + Iv::from_int(4) * R.pd1 * h_an - C.Delta3 * p2;
        R.S0p = Iv::from_int(2) * R.w0_d3 + Iv::from_int(4) * R.u0_rad_pp + Iv::from_int(4) * hf2_p
                + Iv::from_int(4) * (R.pd2 * h_an + R.pd1 * h_an_p)
                - Iv::from_int(2) * C.Delta3 * R.p * R.pd1;
        R.S0pp = Iv::from_int(2) * R.w0_d4 + Iv::from_int(4) * R.u0_rad_ppp + Iv::from_int(4) * hf2_pp
                 + Iv::from_int(4) * (R.pd3 * h_an + Iv::from_int(2) * R.pd2 * h_an_p + R.pd1 * h_an_pp)
                 - Iv::from_int(2) * C.Delta3 * (sqr(R.pd1) + R.p * R.pd2);
        R.S0ppp = Iv::from_int(2) * R.w0_d5 + Iv::from_int(4) * R.u0_rad_4 + Iv::from_int(4) * hf2_ppp
                  + Iv::from_int(4) * (R.pd4 * h_an + Iv::from_int(3) * R.pd3 * h_an_p + Iv::from_int(3) * R.pd2 * h_an_pp + R.pd1 * h_an_ppp)
                  - Iv::from_int(2) * C.Delta3 * (Iv::from_int(3) * R.pd1 * R.pd2 + R.p * R.pd3);
    }

    R.B0 = (R.S0 - Iv::rat(5, 2) * u + t - Iv::from_int(2) * t * R.F) / Iv::from_int(3);
    R.B0p = (R.S0p + Iv::rat(7, 2) - Iv::from_int(2) * R.F - Iv::from_int(2) * t * R.Fp) / Iv::from_int(3);
    R.B0pp = (R.S0pp - Iv::from_int(4) * R.Fp - Iv::from_int(2) * t * R.Fpp) / Iv::from_int(3);
    R.B0ppp = (R.S0ppp - Iv::from_int(6) * R.Fpp - Iv::from_int(2) * t * R.Fppp) / Iv::from_int(3);
    return R;
}

// ============================================================================
// Rigorous 1D & 2D Mean-Value-Theorem Taylor-1 Jets (eliminates O(dt) cancellation!)
// ============================================================================
// 2nd-order 1D Taylor Jet on I_t (or I_s) around midpoint tm:
//   f(t) in f(tm) + f'(tm)*(It - tm) + 0.5 * f''(It) * (It - tm)^2 -> true O(dt^2) enclosure!
struct Jet1 {
    Iv m, dm, I, d1, d2;
    constexpr Jet1() : m(0.0), dm(0.0), I(0.0), d1(0.0), d2(0.0) {}
    explicit constexpr Jet1(const Iv& c) : m(c), dm(0.0), I(c), d1(0.0), d2(0.0) {}
    constexpr Jet1(const Iv& m_, const Iv& dm_, const Iv& I_, const Iv& d1_, const Iv& d2_)
        : m(m_), dm(dm_), I(I_), d1(d1_), d2(d2_) {}
    Iv enclose(const Iv& dt_c) const {
        Iv t2 = m + dm * dt_c + Iv(0.5) * d2 * sqr(dt_c);
        return Iv(std::max(I.lo, t2.lo), std::min(I.hi, t2.hi));
    }
};
inline Jet1 operator+(const Jet1& a, const Jet1& b) {
    return Jet1(a.m + b.m, a.dm + b.dm, a.I + b.I, a.d1 + b.d1, a.d2 + b.d2);
}
inline Jet1 operator-(const Jet1& a, const Jet1& b) {
    return Jet1(a.m - b.m, a.dm - b.dm, a.I - b.I, a.d1 - b.d1, a.d2 - b.d2);
}
inline Jet1 operator-(const Jet1& a) {
    return Jet1(-a.m, -a.dm, -a.I, -a.d1, -a.d2);
}
inline Jet1 operator*(const Jet1& a, const Jet1& b) {
    return Jet1(
        a.m * b.m,
        a.dm * b.m + a.m * b.dm,
        a.I * b.I,
        a.d1 * b.I + a.I * b.d1,
        a.d2 * b.I + Iv::from_int(2) * a.d1 * b.d1 + a.I * b.d2
    );
}
inline Jet1 operator*(const Iv& s, const Jet1& a) {
    return Jet1(s * a.m, s * a.dm, s * a.I, s * a.d1, s * a.d2);
}
inline Jet1 sqr_j1(const Jet1& a) {
    return Jet1(
        sqr(a.m),
        Iv::from_int(2) * a.m * a.dm,
        sqr(a.I),
        Iv::from_int(2) * a.I * a.d1,
        Iv::from_int(2) * (sqr(a.d1) + a.I * a.d2)
    );
}

// Exact division of Jet1 by u = 1 - t (where u' = -1, u'' = 0):
//   q = a / u => q' = (a' + q) / u => q'' = (a'' + 2*q') / u!
inline Jet1 div_by_u_j1(const Jet1& a, const Jet1& u, const Iv& dt_c) {
    Iv qm = a.m / u.m;
    Iv dqm = (a.dm + qm) / u.m;
    Iv aI = a.enclose(dt_c);
    Iv qI = aI / u.I;
    Iv dqI = (a.d1 + qI) / u.I;
    Iv d2qI = (a.d2 + Iv::from_int(2) * dqI) / u.I;
    Iv qI_t2 = qm + dqm * dt_c + Iv(0.5) * d2qI * sqr(dt_c);
    return Jet1(qm, dqm, Iv(std::max(qI.lo, qI_t2.lo), std::min(qI.hi, qI_t2.hi)), dqI, d2qI);
}

struct RadialEncl {
    Iv t, tm, u, dt;
    Iv p, pd1, F, Fp, Hw0, K0;
    Iv w0, w0_d1, w0_d2, u0_rad, u0_rad_p;
    Iv B0, B0p;
    Jet1 jt, ju, jp, jpd1, jF, jFp, jHw0, jK0, jw0, jw0_d1, jw0_d2, ju0_rad, ju0_rad_p, jB0, jB0p;
};

RadialEncl eval_radial_taylor1(const Constants3D& C, double ta, double tb) {
    static std::map<std::pair<double, double>, RadialEncl> cache;
    auto key = std::make_pair(ta, tb);
    auto it_c = cache.find(key);
    if (it_c != cache.end()) return it_c->second;
    double tm = 0.5 * (ta + tb);
    Iv It(ta, tb), Im(tm, tm);
    Iv dt = It - Im, dt2 = sqr(dt);
    RadialRaw Rm = eval_radial_raw(C, Im);
    RadialRaw RI = eval_radial_raw(C, It);
    auto t2_encl = [&](const Iv& fm, const Iv& dfm, const Iv& d2fI) -> Iv {
        return fm + dfm * dt + Iv(0.5) * d2fI * dt2;
    };
    auto t1_encl = [&](const Iv& fm, const Iv& dfI) -> Iv {
        return fm + dfI * dt;
    };
    auto mkj1 = [&](const Iv& fm, const Iv& dfm, const Iv& fI, const Iv& dfI, const Iv& d2fI) -> Jet1 {
        return Jet1(fm, dfm, fI, dfI, d2fI);
    };

    RadialEncl E;
    E.t = It; E.tm = Im; E.u = Iv(1.0) - It; E.dt = dt;
    E.p = t2_encl(Rm.p, Rm.pd1, RI.pd2);
    E.pd1 = t2_encl(Rm.pd1, Rm.pd2, RI.pd3);
    E.F = t2_encl(Rm.F, Rm.Fp, RI.Fpp);
    E.Fp = t2_encl(Rm.Fp, Rm.Fpp, RI.Fppp);
    E.Hw0 = t2_encl(Rm.Hw0, Rm.Hw0p, RI.Hw0pp);
    E.K0 = t2_encl(Rm.K0, Rm.K0p, RI.K0pp);
    E.w0 = t2_encl(Rm.w0, Rm.w0_d1, RI.w0_d2);
    E.w0_d1 = t2_encl(Rm.w0_d1, Rm.w0_d2, RI.w0_d3);
    E.w0_d2 = t2_encl(Rm.w0_d2, Rm.w0_d3, RI.w0_d4);
    E.u0_rad = t2_encl(Rm.u0_rad, Rm.u0_rad_p, RI.u0_rad_pp);
    E.u0_rad_p = t2_encl(Rm.u0_rad_p, Rm.u0_rad_pp, RI.u0_rad_ppp);
    E.B0 = t2_encl(Rm.B0, Rm.B0p, RI.B0pp);
    E.B0p = t2_encl(Rm.B0p, Rm.B0pp, RI.B0ppp);

    E.jt = Jet1(Im, Iv(1.0), It, Iv(1.0), Iv(0.0));
    E.ju = Jet1(Iv(1.0) - Im, Iv(-1.0), E.u, Iv(-1.0), Iv(0.0));
    E.jp = mkj1(Rm.p, Rm.pd1, E.p, E.pd1, RI.pd2);
    E.jpd1 = mkj1(Rm.pd1, Rm.pd2, E.pd1, t1_encl(Rm.pd2, RI.pd3), RI.pd3);
    E.jF = mkj1(Rm.F, Rm.Fp, E.F, E.Fp, RI.Fpp);
    E.jFp = mkj1(Rm.Fp, Rm.Fpp, E.Fp, t1_encl(Rm.Fpp, RI.Fppp), RI.Fppp);
    E.jHw0 = mkj1(Rm.Hw0, Rm.Hw0p, E.Hw0, t1_encl(Rm.Hw0p, RI.Hw0pp), RI.Hw0pp);
    E.jK0 = mkj1(Rm.K0, Rm.K0p, E.K0, t1_encl(Rm.K0p, RI.K0pp), RI.K0pp);
    E.jw0 = mkj1(Rm.w0, Rm.w0_d1, E.w0, E.w0_d1, RI.w0_d2);
    E.jw0_d1 = mkj1(Rm.w0_d1, Rm.w0_d2, E.w0_d1, E.w0_d2, RI.w0_d3);
    E.jw0_d2 = mkj1(Rm.w0_d2, Rm.w0_d3, E.w0_d2, t1_encl(Rm.w0_d3, RI.w0_d4), RI.w0_d4);
    E.ju0_rad = mkj1(Rm.u0_rad, Rm.u0_rad_p, E.u0_rad, E.u0_rad_p, RI.u0_rad_pp);
    E.ju0_rad_p = mkj1(Rm.u0_rad_p, Rm.u0_rad_pp, E.u0_rad_p, t1_encl(Rm.u0_rad_pp, RI.u0_rad_ppp), RI.u0_rad_ppp);
    E.jB0 = mkj1(Rm.B0, Rm.B0p, E.B0, E.B0p, RI.B0pp);
    E.jB0p = mkj1(Rm.B0p, Rm.B0pp, E.B0p, t1_encl(Rm.B0pp, RI.B0ppp), RI.B0ppp);
    cache[key] = E;
    return E;
}

// ============================================================================
// Homogeneous Barycentric Polynomials on Delta_2 = {u1 + u2 + u3 = 1, u_k >= 0}
// ============================================================================
inline bool is_zero_s(const Iv& v) { return v.lo == 0.0 && v.hi == 0.0; }
inline bool is_zero_s(const Jet1& v) { return is_zero_s(v.I) && is_zero_s(v.d1) && is_zero_s(v.d2); }

template <typename S>
struct PolyD2T {
    static constexpr int MAX_COEFFS = 91;
    int deg;
    int sz;
    std::array<S, MAX_COEFFS> c;

    static constexpr int n_coeffs(int d) { return (d + 1) * (d + 2) / 2; }
    static constexpr int idx_of(int d, int i, int j) {
        return (i * (2 * d + 3 - i)) / 2 + j;
    }

    explicit PolyD2T(int d = 0) : deg(d), sz(n_coeffs(d)) {
        for (int m = 0; m < sz; ++m) c[m] = S();
    }

    static PolyD2T constant(const S& v) {
        PolyD2T P(0); P.c[0] = v; return P;
    }
    static PolyD2T linear(const S& a0, const S& a1, const S& a2) {
        PolyD2T P(1);
        P.c[idx_of(1, 1, 0)] = a0;
        P.c[idx_of(1, 0, 1)] = a1;
        P.c[idx_of(1, 0, 0)] = a2;
        return P;
    }
    static PolyD2T coord(int axis) {
        S one(Iv(1.0)), zero{};
        if (axis == 0) return linear(one, zero, zero);
        if (axis == 1) return linear(zero, one, zero);
        return linear(zero, zero, one);
    }

    PolyD2T elevate_to(int target_deg) const {
        if (target_deg == deg) return *this;
        PolyD2T cur = *this;
        while (cur.deg < target_deg) {
            int d = cur.deg;
            PolyD2T nxt(d + 1);
            for (int i = 0; i <= d; ++i) {
                for (int j = 0; j <= d - i; ++j) {
                    const S& v = cur.c[idx_of(d, i, j)];
                    nxt.c[idx_of(d + 1, i + 1, j)] = nxt.c[idx_of(d + 1, i + 1, j)] + v;
                    nxt.c[idx_of(d + 1, i, j + 1)] = nxt.c[idx_of(d + 1, i, j + 1)] + v;
                    nxt.c[idx_of(d + 1, i, j)]     = nxt.c[idx_of(d + 1, i, j)] + v;
                }
            }
            cur = nxt;
        }
        return cur;
    }
};

using PolyD2 = PolyD2T<Iv>;
using PolyJ1 = PolyD2T<Jet1>;

template <typename S>
PolyD2T<S> operator+(const PolyD2T<S>& A, const PolyD2T<S>& B) {
    int d = std::max(A.deg, B.deg);
    PolyD2T<S> Ae = A.elevate_to(d), Be = B.elevate_to(d), C(d);
    for (int m = 0; m < C.sz; ++m) C.c[m] = Ae.c[m] + Be.c[m];
    return C;
}
template <typename S>
PolyD2T<S> operator-(const PolyD2T<S>& A) {
    PolyD2T<S> C(A.deg);
    for (int m = 0; m < A.sz; ++m) C.c[m] = -A.c[m];
    return C;
}
template <typename S>
PolyD2T<S> operator-(const PolyD2T<S>& A, const PolyD2T<S>& B) {
    int d = std::max(A.deg, B.deg);
    PolyD2T<S> Ae = A.elevate_to(d), Be = B.elevate_to(d), C(d);
    for (int m = 0; m < C.sz; ++m) C.c[m] = Ae.c[m] - Be.c[m];
    return C;
}
template <typename S>
PolyD2T<S> operator*(const S& s, const PolyD2T<S>& A) {
    PolyD2T<S> C(A.deg);
    for (int m = 0; m < A.sz; ++m) C.c[m] = s * A.c[m];
    return C;
}
template <typename S>
PolyD2T<S> operator*(const Iv& s, const PolyD2T<S>& A) {
    PolyD2T<S> C(A.deg);
    for (int m = 0; m < A.sz; ++m) C.c[m] = s * A.c[m];
    return C;
}
inline PolyD2 operator*(const Iv& s, const PolyD2& A) {
    PolyD2 C(A.deg);
    for (int m = 0; m < A.sz; ++m) C.c[m] = s * A.c[m];
    return C;
}
template <typename S>
PolyD2T<S> operator*(const PolyD2T<S>& A, const PolyD2T<S>& B) {
    int dA = A.deg, dB = B.deg, dC = dA + dB;
    PolyD2T<S> C(dC);
    for (int i1 = 0; i1 <= dA; ++i1) {
        for (int j1 = 0; j1 <= dA - i1; ++j1) {
            const S& vA = A.c[PolyD2T<S>::idx_of(dA, i1, j1)];
            if (is_zero_s(vA)) continue;
            for (int i2 = 0; i2 <= dB; ++i2) {
                for (int j2 = 0; j2 <= dB - i2; ++j2) {
                    const S& vB = B.c[PolyD2T<S>::idx_of(dB, i2, j2)];
                    int id = PolyD2T<S>::idx_of(dC, i1 + i2, j1 + j2);
                    C.c[id] = C.c[id] + vA * vB;
                }
            }
        }
    }
    return C;
}

inline PolyD2 enclose_poly_j1(const PolyJ1& PJ, const Iv& dt_c) {
    PolyD2 P(PJ.deg);
    for (int m = 0; m < PJ.sz; ++m) P.c[m] = PJ.c[m].enclose(dt_c);
    return P;
}
using BernArr = std::array<Iv, PolyD2::MAX_COEFFS>;

// Convert homogeneous monomials on Delta_2 -> barycentric Bernstein control net on Delta_2!
BernArr to_bernstein_d2(const PolyD2& P) {
    static int64_t fact[16] = {1};
    static bool init = false;
    if (!init) {
        for (int i = 1; i < 16; ++i) fact[i] = fact[i - 1] * i;
        init = true;
    }
    int d = P.deg;
    BernArr B;
    for (int i = 0; i <= d; ++i) {
        for (int j = 0; j <= d - i; ++j) {
            int k = d - i - j;
            int64_t mult = fact[d] / (fact[i] * fact[j] * fact[k]);
            int id = PolyD2::idx_of(d, i, j);
            B[id] = P.c[id] / Iv::from_int(mult);
        }
    }
    return B;
}

void split_bernstein_edge01(int d, const BernArr& B, BernArr& BL, BernArr& BR) {
    Iv half(0.5, 0.5);
    std::array<Iv, 16> row;
    for (int k = 0; k <= d; ++k) {
        int m = d - k;
        for (int j = 0; j <= m; ++j) {
            row[j] = B[PolyD2::idx_of(d, m - j, j)];
        }
        BL[PolyD2::idx_of(d, m, 0)] = row[0];
        BR[PolyD2::idx_of(d, 0, m)] = row[m];
        for (int step = 1; step <= m; ++step) {
            for (int j = 0; j <= m - step; ++j) {
                row[j] = half * (row[j] + row[j + 1]);
            }
            BL[PolyD2::idx_of(d, m - step, step)] = row[0];
            BR[PolyD2::idx_of(d, step, m - step)] = row[m - step];
        }
    }
}

// Newest-Vertex Bisection (NVB) on (V0, V1, V2) splitting edge (V0, V1) at M = (V0 + V1)/2:
//   Left child  (V0, M, V2) -> permuted to (V2, V0, M): old (i, j, k) -> new (k, i, j)
//   Right child (M, V1, V2) -> permuted to (V1, V2, M): old (i, j, k) -> new (j, k, i)
// Guarantees uniform shape regularity and O(2^{-splits/2}) diameter decay without needle triangles!
void split_bernstein_nvb(int d, const BernArr& B, BernArr& BL_nvb, BernArr& BR_nvb) {
    BernArr BL_raw, BR_raw;
    split_bernstein_edge01(d, B, BL_raw, BR_raw);
    for (int i = 0; i <= d; ++i) {
        for (int j = 0; j <= d - i; ++j) {
            int k = d - i - j;
            int id_old = PolyD2::idx_of(d, i, j);
            BL_nvb[PolyD2::idx_of(d, k, i)] = BL_raw[id_old];
            BR_nvb[PolyD2::idx_of(d, j, k)] = BR_raw[id_old];
        }
    }
}

bool certify_bernstein_pos_d2(int d, const BernArr& B, int max_splits = 14) {
    int sz = PolyD2::n_coeffs(d);
    double min_lo = 1e100;
    for (int m = 0; m < sz; ++m) min_lo = std::min(min_lo, B[m].lo);
    if (min_lo > 0.0) return true;
    // Vertex coefficients ARE exact interval values at the 3 corners; if any <= 0, subdividing Delta_2 can never make it > 0!
    if (B[PolyD2::idx_of(d, d, 0)].lo <= 0.0 ||
        B[PolyD2::idx_of(d, 0, d)].lo <= 0.0 ||
        B[PolyD2::idx_of(d, 0, 0)].lo <= 0.0) {
        return false;
    }
    if (max_splits <= 0) return false;
    BernArr BL, BR;
    split_bernstein_nvb(d, B, BL, BR);
    if (BL[PolyD2::idx_of(d, 0, 0)].lo <= 0.0) return false;
    return certify_bernstein_pos_d2(d, BL, max_splits - 1) &&
           certify_bernstein_pos_d2(d, BR, max_splits - 1);
}

// ============================================================================
// Minimal JSON Parser for Exact Integer Certificate Bundle (cert_data.json)
// ============================================================================
struct JsonVal {
    enum Type { NUM, STR, ARR, OBJ } type = NUM;
    int64_t num = 0;
    std::string str;
    std::vector<JsonVal> arr;
    std::vector<std::pair<std::string, JsonVal>> obj;

    const JsonVal& at(const std::string& key) const {
        for (const auto& kv : obj) if (kv.first == key) return kv.second;
        throw std::runtime_error("Missing JSON key: " + key);
    }
    bool has(const std::string& key) const {
        for (const auto& kv : obj) if (kv.first == key) return true;
        return false;
    }
};

struct JsonParser {
    const std::string& s;
    size_t p = 0;
    void ws() { while (p < s.size() && (s[p] == ' ' || s[p] == '\n' || s[p] == '\r' || s[p] == '\t')) ++p; }
    std::string parse_str() {
        ws(); if (s[p] != '"') throw std::runtime_error("Expected '\"'");
        ++p; std::string out;
        while (p < s.size() && s[p] != '"') out.push_back(s[p++]);
        ++p; return out;
    }
    JsonVal parse() {
        ws();
        JsonVal v;
        if (s[p] == '{') {
            v.type = JsonVal::OBJ; ++p; ws();
            if (s[p] == '}') { ++p; return v; }
            while (true) {
                std::string k = parse_str();
                ws(); if (s[p++] != ':') throw std::runtime_error("Expected ':'");
                v.obj.emplace_back(k, parse());
                ws(); if (s[p] == '}') { ++p; break; }
                if (s[p++] != ',') throw std::runtime_error("Expected ',' in obj");
            }
        } else if (s[p] == '[') {
            v.type = JsonVal::ARR; ++p; ws();
            if (s[p] == ']') { ++p; return v; }
            while (true) {
                v.arr.push_back(parse());
                ws(); if (s[p] == ']') { ++p; break; }
                if (s[p++] != ',') throw std::runtime_error("Expected ',' in arr");
            }
        } else if (s[p] == '"') {
            v.type = JsonVal::STR; v.str = parse_str();
        } else {
            v.type = JsonVal::NUM;
            size_t end = 0;
            v.num = std::stoll(s.substr(p, 32), &end);
            p += end;
        }
        return v;
    }
};

// Monomial enumeration matching Python enum_monomials_3d(3) (20 monomials)
struct Mon3 { int a, b, c; };
std::vector<Mon3> enum_mons_3d(int deg) {
    std::vector<Mon3> out;
    for (int d = 0; d <= deg; ++d)
        for (int a = d; a >= 0; --a)
            for (int b = d - a; b >= 0; --b)
                out.push_back({a, b, d - a - b});
    return out;
}

std::vector<std::vector<int64_t>> build_T_BM_int(int deg) {
    int64_t fact[8] = {1, 1, 2, 6, 24, 120, 720, 5040};
    auto mons = enum_mons_3d(deg);
    auto find_mon = [&](int a, int b, int c) -> int {
        for (size_t i = 0; i < mons.size(); ++i)
            if (mons[i].a == a && mons[i].b == b && mons[i].c == c) return int(i);
        throw std::runtime_error("Monomial lookup failed");
    };
    struct B4 { int d0, d1, d2, d3; };
    std::vector<B4> berns;
    for (int d0 = deg; d0 >= 0; --d0)
        for (int d1 = deg - d0; d1 >= 0; --d1)
            for (int d2 = deg - d0 - d1; d2 >= 0; --d2)
                berns.push_back({d0, d1, d2, deg - d0 - d1 - d2});
    std::vector<std::vector<int64_t>> T(mons.size(), std::vector<int64_t>(berns.size(), 0));
    for (size_t col = 0; col < berns.size(); ++col) {
        auto [d0, d1, d2, d3] = berns[col];
        int64_t md = fact[deg] / (fact[d0] * fact[d1] * fact[d2] * fact[d3]);
        for (int j1 = 0; j1 <= d0; ++j1)
            for (int j2 = 0; j2 <= d0 - j1; ++j2)
                for (int j3 = 0; j3 <= d0 - j1 - j2; ++j3) {
                    int j0 = d0 - j1 - j2 - j3;
                    int64_t mj = fact[d0] / (fact[j0] * fact[j1] * fact[j2] * fact[j3]);
                    int64_t sgn = ((j1 + j2 + j3) % 2 == 1) ? -1 : 1;
                    T[find_mon(d1 + j1, d2 + j2, d3 + j3)][col] += sgn * md * mj;
                }
    }
    return T;
}

// ============================================================================
// 1. Regime I Continuum Verification (0 <= h <= 1/8, 0 <= tau <= 1, t in [0, 1], u in Delta_2)
// ============================================================================
struct Regime1Data {
    int64_t denom;
    std::array<Iv, 5> P1, PAs;
    std::array<std::array<Iv, 5>, 5> P2;
    std::array<std::array<Iv, 5>, 10> Q2;
    Iv delta1, cq1, cq2;
};

std::array<Jet1, 4> eval_poly4_j1(const std::array<Iv, 5>& c, const Jet1& t) {
    Jet1 t2 = sqr_j1(t), t3 = t2 * t, t4 = sqr_j1(t2);
    Jet1 p = Jet1(c[0]) + c[1] * t + c[2] * t2 + c[3] * t3 + c[4] * t4;
    Jet1 dp = Jet1(c[1]) + Iv::from_int(2) * (c[2] * t) + Iv::from_int(3) * (c[3] * t2) + Iv::from_int(4) * (c[4] * t3);
    Jet1 d2p = Jet1(Iv::from_int(2) * c[2]) + Iv::from_int(6) * (c[3] * t) + Iv::from_int(12) * (c[4] * t2);
    Jet1 d3p = Jet1(Iv::from_int(6) * c[3]) + Iv::from_int(24) * (c[4] * t);
    return {p, dp, d2p, d3p};
}

Jet1 eval_KB_jet1_near1(const Constants3D& C, const Regime1Data& R1, double ta, double tb, const Jet1& Bp_slice, const Iv& dt_c) {
    RadialEncl E_tail = eval_radial_taylor1(C, ta, 1.0);
    Jet1 tt = E_tail.jt, ut = E_tail.ju, ut2 = sqr_j1(ut);
    auto P1t = eval_poly4_j1(R1.P1, tt);
    auto PAst = eval_poly4_j1(R1.PAs, tt);
    Jet1 g1pt = Iv::from_int(-2) * (ut * P1t[0]) + ut2 * P1t[1];
    Jet1 g1ppt = Iv::from_int(2) * P1t[0] - Iv::from_int(4) * (ut * P1t[1]) + ut2 * P1t[2];
    Jet1 g1pppt = Iv::from_int(6) * P1t[1] - Iv::from_int(6) * (ut * P1t[2]) + ut2 * P1t[3];
    Jet1 dPAt = ut * PAst[0], dPApt = -PAst[0] + ut * PAst[1], dPAppt = Iv::from_int(-2) * PAst[1] + ut * PAst[2];
    Jet1 dApt = -dPAt + ut * dPApt, dAppt = Iv::from_int(-2) * dPApt + ut * dPAppt;
    Jet1 Ft = E_tail.jF, Fpt = E_tail.jFp, F2t = sqr_j1(Ft);
    Jet1 Bp_add_t = (Iv(1.0) / Iv::from_int(3)) *
                    (C.pi2 * g1pt + Iv::from_int(9) * g1ppt + Iv::from_int(2) * (tt * g1pppt)
                     - Iv::from_int(4) * (F2t * P1t[0]) - Iv::from_int(8) * (tt * (Ft * (Fpt * P1t[0]))) - Iv::from_int(4) * (tt * (F2t * P1t[1]))
                     + Iv::from_int(7) * dApt + Iv::from_int(2) * (tt * dAppt)
                     + Iv::from_int(4) * (Ft * dPAt) + Iv::from_int(4) * (tt * (Fpt * dPAt)) + Iv::from_int(4) * (tt * (Ft * dPApt)));
    Jet1 Bp_d1_t = (Iv(1.0) / Iv::from_int(3)) *
                   (Iv::from_int(-2) * (E_tail.jp * E_tail.jpd1) - (Iv(1.0) / Iv::from_int(6)) * (Jet1(Iv::from_int(-7)) + Iv::from_int(4) * Ft + Iv::from_int(4) * (tt * Fpt)));
    Jet1 Bp_tail = E_tail.jB0p + R1.delta1 * Bp_d1_t + Bp_add_t;
    Iv Bpp_tail = Bp_tail.d1;
    Iv Bppp_tail = Bp_tail.d2;

    double tm = 0.5 * (ta + tb);
    Iv um = Iv(1.0) - Iv(tm, tm);
    Iv KB_m = -Bp_slice.m - Iv(0.5) * um * Bp_slice.dm - (Iv(1.0) / Iv::from_int(6)) * sqr(um) * Bppp_tail;
    Iv KB_dm = -Iv(0.5) * Bp_slice.dm - (Iv(1.0) / Iv::from_int(6)) * um * Bppp_tail;
    Iv KB_d1 = -Iv(0.5) * Bpp_tail;
    Iv KB_d2 = -(Iv(1.0) / Iv::from_int(3)) * Bppp_tail;
    Iv KB_I = KB_m + KB_dm * dt_c + Iv(0.5) * KB_d2 * sqr(dt_c);
    return Jet1(KB_m, KB_dm, KB_I, KB_d1, KB_d2);
}

// Exact polynomial in (h, tau, u in Delta_2) with Jet1(t) coefficients:
//   dh <= 3, dq <= 7, homogeneous degree du <= 5 on Delta_2.
struct PolyHTU {
    int dh = 0, dq = 0, du = 0;
    std::vector<PolyJ1> c;
    std::vector<uint8_t> nz;

    int idx(int a, int b) const { return a * (dq + 1) + b; }

    PolyHTU(int dh_ = 0, int dq_ = 0, int du_ = 0)
        : dh(dh_), dq(dq_), du(du_), c((dh_ + 1) * (dq_ + 1), PolyJ1(du_)), nz((dh_ + 1) * (dq_ + 1), 0) {}

    static PolyHTU scalar(const Jet1& v) {
        PolyHTU P(0, 0, 0);
        P.c[0] = PolyJ1::constant(v);
        P.nz[0] = !is_zero_s(v) ? 1 : 0;
        return P;
    }
    static PolyHTU var_h() {
        PolyHTU P(1, 0, 0);
        P.c[P.idx(1, 0)] = PolyJ1::constant(Jet1(Iv(1.0)));
        P.nz[P.idx(1, 0)] = 1;
        return P;
    }
    static PolyHTU var_tau() {
        PolyHTU P(0, 1, 0);
        P.c[P.idx(0, 1)] = PolyJ1::constant(Jet1(Iv(1.0)));
        P.nz[P.idx(0, 1)] = 1;
        return P;
    }
    static PolyHTU coord_u(int axis, const Jet1& scale) {
        PolyHTU P(0, 0, 1);
        P.c[0] = scale * PolyJ1::coord(axis);
        P.nz[0] = 1;
        return P;
    }
    PolyHTU elevate_u(int target_du) const {
        if (du == target_du) return *this;
        PolyHTU R(dh, dq, target_du);
        for (int a = 0; a <= dh; ++a)
            for (int b = 0; b <= dq; ++b) {
                int id = idx(a, b);
                if (nz[id]) { R.c[id] = c[id].elevate_to(target_du); R.nz[id] = 1; }
            }
        return R;
    }
};

inline PolyHTU operator+(const PolyHTU& A, const PolyHTU& B) {
    int du = std::max(A.du, B.du);
    PolyHTU Ae = A.elevate_u(du), Be = B.elevate_u(du);
    PolyHTU R(std::max(A.dh, B.dh), std::max(A.dq, B.dq), du);
    for (int a = 0; a <= Ae.dh; ++a)
        for (int b = 0; b <= Ae.dq; ++b)
            if (Ae.nz[Ae.idx(a, b)]) { R.c[R.idx(a, b)] = Ae.c[Ae.idx(a, b)]; R.nz[R.idx(a, b)] = 1; }
    for (int a = 0; a <= Be.dh; ++a)
        for (int b = 0; b <= Be.dq; ++b)
            if (Be.nz[Be.idx(a, b)]) {
                int rid = R.idx(a, b);
                R.c[rid] = R.nz[rid] ? (R.c[rid] + Be.c[Be.idx(a, b)]) : Be.c[Be.idx(a, b)];
                R.nz[rid] = 1;
            }
    return R;
}
inline PolyHTU operator-(const PolyHTU& A, const PolyHTU& B) {
    int du = std::max(A.du, B.du);
    PolyHTU Ae = A.elevate_u(du), Be = B.elevate_u(du);
    PolyHTU R(std::max(A.dh, B.dh), std::max(A.dq, B.dq), du);
    for (int a = 0; a <= Ae.dh; ++a)
        for (int b = 0; b <= Ae.dq; ++b)
            if (Ae.nz[Ae.idx(a, b)]) { R.c[R.idx(a, b)] = Ae.c[Ae.idx(a, b)]; R.nz[R.idx(a, b)] = 1; }
    for (int a = 0; a <= Be.dh; ++a)
        for (int b = 0; b <= Be.dq; ++b)
            if (Be.nz[Be.idx(a, b)]) {
                int rid = R.idx(a, b);
                R.c[rid] = R.nz[rid] ? (R.c[rid] - Be.c[Be.idx(a, b)]) : (-Be.c[Be.idx(a, b)]);
                R.nz[rid] = 1;
            }
    return R;
}
inline PolyHTU operator*(const Jet1& s, const PolyHTU& A) {
    PolyHTU R(A.dh, A.dq, A.du);
    if (is_zero_s(s)) return R;
    for (int a = 0; a <= A.dh; ++a)
        for (int b = 0; b <= A.dq; ++b) {
            int id = A.idx(a, b);
            if (A.nz[id]) { R.c[id] = s * A.c[id]; R.nz[id] = 1; }
        }
    return R;
}
inline PolyHTU operator*(const Iv& s, const PolyHTU& A) {
    return Jet1(s) * A;
}
inline PolyHTU operator*(const PolyHTU& A, const PolyHTU& B) {
    PolyHTU R(A.dh + B.dh, A.dq + B.dq, A.du + B.du);
    for (int a1 = 0; a1 <= A.dh; ++a1)
        for (int b1 = 0; b1 <= A.dq; ++b1) {
            int id1 = A.idx(a1, b1);
            if (!A.nz[id1]) continue;
            for (int a2 = 0; a2 <= B.dh; ++a2)
                for (int b2 = 0; b2 <= B.dq; ++b2) {
                    int id2 = B.idx(a2, b2);
                    if (!B.nz[id2]) continue;
                    int rid = R.idx(a1 + a2, b1 + b2);
                    PolyJ1 prod = A.c[id1] * B.c[id2];
                    R.c[rid] = R.nz[rid] ? (R.c[rid] + prod) : prod;
                    R.nz[rid] = 1;
                }
        }
    return R;
}

// Tensor-Bernstein net B[4][8][21] on [0, 1] x [0, 1] x Delta_2 (for h in [0, 1/8], tau in [0, 1], u in Delta_2)
using TensorBern = std::array<std::array<std::array<Iv, 21>, 8>, 4>;

void split_tensor_h(const TensorBern& B, TensorBern& BL, TensorBern& BR) {
    Iv half(0.5, 0.5);
    for (int j = 0; j < 8; ++j)
        for (int m = 0; m < 21; ++m) {
            Iv r[4] = {B[0][j][m], B[1][j][m], B[2][j][m], B[3][j][m]};
            BL[0][j][m] = r[0]; BR[3][j][m] = r[3];
            for (int s = 1; s <= 3; ++s) {
                for (int i = 0; i <= 3 - s; ++i) r[i] = half * (r[i] + r[i + 1]);
                BL[s][j][m] = r[0]; BR[3 - s][j][m] = r[3 - s];
            }
        }
}

void split_tensor_tau(const TensorBern& B, TensorBern& BL, TensorBern& BR) {
    Iv half(0.5, 0.5);
    for (int i = 0; i < 4; ++i)
        for (int m = 0; m < 21; ++m) {
            Iv r[8];
            for (int j = 0; j < 8; ++j) r[j] = B[i][j][m];
            BL[i][0][m] = r[0]; BR[i][7][m] = r[7];
            for (int s = 1; s <= 7; ++s) {
                for (int j = 0; j <= 7 - s; ++j) r[j] = half * (r[j] + r[j + 1]);
                BL[i][s][m] = r[0]; BR[i][7 - s][m] = r[7 - s];
            }
        }
}

void split_tensor_u_nvb(const TensorBern& B, TensorBern& BL, TensorBern& BR) {
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 8; ++j) {
            BernArr src, bl, br;
            for (int m = 0; m < 21; ++m) src[m] = B[i][j][m];
            split_bernstein_nvb(5, src, bl, br);
            for (int m = 0; m < 21; ++m) { BL[i][j][m] = bl[m]; BR[i][j][m] = br[m]; }
        }
}

bool certify_tensor_bern_pos(const TensorBern& B, int wh, int wq, int wu, int max_splits) {
    double min_lo = 1e100;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 8; ++j)
            for (int m = 0; m < 21; ++m)
                min_lo = std::min(min_lo, B[i][j][m].lo);
    if (min_lo > 0.0) return true;

    const int u_corners[3] = {PolyD2::idx_of(5, 5, 0), PolyD2::idx_of(5, 0, 5), PolyD2::idx_of(5, 0, 0)};
    for (int i : {0, 3})
        for (int j : {0, 7})
            for (int mc : u_corners) {
                if (B[i][j][mc].hi <= 0.0) throw std::runtime_error("Regime1: refuted at corner");
                if (B[i][j][mc].lo <= 0.0) return false;
            }
    if (max_splits <= 0) return false;

    // Choose axis with largest variation across control points (weighted by remaining scale)
    double var_h = 0.0, var_q = 0.0, var_u = 0.0;
    for (int j = 0; j < 8; ++j)
        for (int m = 0; m < 21; ++m)
            for (int i = 0; i < 3; ++i) var_h = std::max(var_h, std::abs(B[i + 1][j][m].mid() - B[i][j][m].mid()));
    for (int i = 0; i < 4; ++i)
        for (int m = 0; m < 21; ++m)
            for (int j = 0; j < 7; ++j) var_q = std::max(var_q, std::abs(B[i][j + 1][m].mid() - B[i][j][m].mid()));
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 8; ++j) {
            double lo_u = 1e100, hi_u = -1e100;
            for (int m = 0; m < 21; ++m) { lo_u = std::min(lo_u, B[i][j][m].mid()); hi_u = std::max(hi_u, B[i][j][m].mid()); }
            var_u = std::max(var_u, 0.5 * (hi_u - lo_u));
        }

    TensorBern BL, BR;
    if (var_q >= var_u && var_q >= var_h && wq < 10) {
        split_tensor_tau(B, BL, BR);
        return certify_tensor_bern_pos(BL, wh, wq + 1, wu, max_splits - 1) &&
               certify_tensor_bern_pos(BR, wh, wq + 1, wu, max_splits - 1);
    } else if (var_u >= var_h && wu < 14) {
        split_tensor_u_nvb(B, BL, BR);
        return certify_tensor_bern_pos(BL, wh, wq, wu + 1, max_splits - 1) &&
               certify_tensor_bern_pos(BR, wh, wq, wu + 1, max_splits - 1);
    } else {
        split_tensor_h(B, BL, BR);
        return certify_tensor_bern_pos(BL, wh + 1, wq, wu, max_splits - 1) &&
               certify_tensor_bern_pos(BR, wh + 1, wq, wu, max_splits - 1);
    }
}

TensorBern poly_htu_to_tensor_bern(const PolyHTU& P_raw, const Iv& dt_c) {
    static int64_t binom[8][8] = {};
    static bool init = false;
    if (!init) {
        for (int n = 0; n < 8; ++n) {
            binom[n][0] = binom[n][n] = 1;
            for (int k = 1; k < n; ++k) binom[n][k] = binom[n - 1][k - 1] + binom[n - 1][k];
        }
        init = true;
    }
    PolyHTU P = P_raw.elevate_u(5);
    // 1. Enclose Jet1 on I_t, rescale h = (1/8)*h_hat, and convert u -> Delta_2 Bernstein
    std::array<std::array<std::array<Iv, 21>, 8>, 4> M_uB;
    for (int a = 0; a < 4; ++a)
        for (int b = 0; b < 8; ++b)
            M_uB[a][b].fill(Iv(0.0));
    int64_t h_scale[4] = {1, 8, 64, 512};
    for (int a = 0; a <= P.dh; ++a) {
        Iv inv_hs = Iv::rat(1, h_scale[a]);
        for (int b = 0; b <= P.dq; ++b) {
            int id = P.idx(a, b);
            if (!P.nz[id]) continue;
            PolyD2 Pu = enclose_poly_j1(P.c[id], dt_c);
            BernArr Bu = to_bernstein_d2(Pu);
            for (int m = 0; m < 21; ++m) M_uB[a][b][m] = inv_hs * Bu[m];
        }
    }
    // 2. Convert h_hat (deg 3) and tau (deg 7) monomials -> [0, 1] Bernstein!
    std::array<std::array<std::array<Iv, 21>, 8>, 4> M_huB;
    for (int r = 0; r < 4; ++r)
        for (int b = 0; b < 8; ++b) {
            M_huB[r][b].fill(Iv(0.0));
            for (int a = 0; a <= r; ++a) {
                Iv w = Iv::rat(binom[r][a], binom[3][a]);
                for (int m = 0; m < 21; ++m) M_huB[r][b][m] = M_huB[r][b][m] + w * M_uB[a][b][m];
            }
        }
    TensorBern B;
    for (int r = 0; r < 4; ++r)
        for (int s_idx = 0; s_idx < 8; ++s_idx) {
            B[r][s_idx].fill(Iv(0.0));
            for (int b = 0; b <= s_idx; ++b) {
                Iv w = Iv::rat(binom[s_idx][b], binom[7][b]);
                for (int m = 0; m < 21; ++m) B[r][s_idx][m] = B[r][s_idx][m] + w * M_huB[r][b][m];
            }
        }
    return B;
}

bool check_regime1_It(const Constants3D& C, const Regime1Data& R1, double ta, double tb, int max_splits) {
    RadialEncl E = eval_radial_taylor1(C, ta, tb);
    Jet1 t = E.jt, u = E.ju, u2 = sqr_j1(u);
    auto P1 = eval_poly4_j1(R1.P1, t);
    auto PAs = eval_poly4_j1(R1.PAs, t);

    Jet1 g1 = u2 * P1[0];
    Jet1 g1p = Iv::from_int(-2) * (u * P1[0]) + u2 * P1[1];
    Jet1 g1pp = Iv::from_int(2) * P1[0] - Iv::from_int(4) * (u * P1[1]) + u2 * P1[2];
    Jet1 g1ppp = Iv::from_int(6) * P1[1] - Iv::from_int(6) * (u * P1[2]) + u2 * P1[3];

    Jet1 dPA = u * PAs[0], dPAp = -PAs[0] + u * PAs[1], dPApp = Iv::from_int(-2) * PAs[1] + u * PAs[2];
    Jet1 dA = u * dPA, dAp = -dPA + u * dPAp, dApp = Iv::from_int(-2) * dPAp + u * dPApp;

    Jet1 F = E.jF, Fp = E.jFp, F2 = sqr_j1(F);
    Jet1 B_add = (Iv(1.0) / Iv::from_int(3)) *
                 (C.pi2 * g1 + Iv::from_int(7) * g1p + Iv::from_int(2) * (t * g1pp)
                  - Iv::from_int(4) * (t * (F2 * P1[0]))
                  + Iv::from_int(5) * dA + Iv::from_int(2) * (t * dAp) + Iv::from_int(4) * (t * (F * dPA)));
    Jet1 Bp_add = (Iv(1.0) / Iv::from_int(3)) *
                  (C.pi2 * g1p + Iv::from_int(9) * g1pp + Iv::from_int(2) * (t * g1ppp)
                   - Iv::from_int(4) * (F2 * P1[0]) - Iv::from_int(8) * (t * (F * (Fp * P1[0]))) - Iv::from_int(4) * (t * (F2 * P1[1]))
                   + Iv::from_int(7) * dAp + Iv::from_int(2) * (t * dApp)
                   + Iv::from_int(4) * (F * dPA) + Iv::from_int(4) * (t * (Fp * dPA)) + Iv::from_int(4) * (t * (F * dPAp)));
    Jet1 p2 = sqr_j1(E.jp);
    Jet1 B_d1 = (Iv(1.0) / Iv::from_int(3)) * (-p2 - (Iv(1.0) / Iv::from_int(6)) * (Iv::from_int(5) * u - Iv::from_int(2) * t + Iv::from_int(4) * (t * F)));
    Jet1 Bp_d1 = (Iv(1.0) / Iv::from_int(3)) * (Iv::from_int(-2) * (E.jp * E.jpd1) - (Iv(1.0) / Iv::from_int(6)) * (Jet1(Iv::from_int(-7)) + Iv::from_int(4) * F + Iv::from_int(4) * (t * Fp)));

    Jet1 B = E.jB0 + R1.delta1 * B_d1 + B_add;
    Jet1 Bp = E.jB0p + R1.delta1 * Bp_d1 + Bp_add;
    Jet1 KB = (tb <= 0.999755859375) ? div_by_u_j1(B, u, E.dt) : eval_KB_jet1_near1(C, R1, ta, tb, Bp, E.dt);
    Jet1 PA = Jet1(Iv(-0.5) - R1.delta1 / Iv::from_int(6)) + dPA;
    Jet1 A = u * PA, Ap = -PA + u * dPAp;

    PolyHTU h = PolyHTU::var_h(), tau = PolyHTU::var_tau(), One = PolyHTU::scalar(Jet1(Iv(1.0)));
    PolyHTU e[3] = {
        PolyHTU::scalar(Jet1(Iv(-1.0))),
        PolyHTU::scalar(Jet1(Iv(0.5))) - Iv(1.5) * tau,
        PolyHTU::scalar(Jet1(Iv(0.5))) + Iv(1.5) * tau
    };
    PolyHTU a[3] = { One + h * e[0], One + h * e[1], One + h * e[2] };
    PolyHTU Sigma2 = PolyHTU::scalar(Jet1(Iv(1.5))) + Iv(4.5) * (tau * tau);

    PolyHTU Y[3] = { PolyHTU::coord_u(0, t), PolyHTU::coord_u(1, t), PolyHTU::coord_u(2, t) };
    PolyHTU H_poly = e[0] * Y[0] + e[1] * Y[1] + e[2] * Y[2];
    PolyHTU Q_poly = (e[0] * e[0]) * Y[0] + (e[1] * e[1]) * Y[1] + (e[2] * e[2]) * Y[2];

    PolyHTU I_p[5] = { Sigma2, Sigma2 * H_poly, Q_poly, H_poly * H_poly, H_poly * Q_poly };
    PolyHTU Hw1 = P1[0] * H_poly;
    PolyHTU Hw2(0, 0, 2);
    Jet1 P2_0[5], f2[5], f2p[5], f2pp[5];
    for (int m = 0; m < 5; ++m) {
        auto P2m = eval_poly4_j1(R1.P2[m], t);
        P2_0[m] = P2m[0];
        f2[m] = u2 * P2m[0];
        f2p[m] = Iv::from_int(-2) * (u * P2m[0]) + u2 * P2m[1];
        f2pp[m] = Iv::from_int(2) * P2m[0] - Iv::from_int(4) * (u * P2m[1]) + u2 * P2m[2];
        Hw2 = Hw2 + P2_0[m] * I_p[m];
    }
    PolyHTU Hw = PolyHTU::scalar(E.jHw0) + h * Hw1 + (h * h) * Hw2;
    if (!certify_tensor_bern_pos(poly_htu_to_tensor_bern(Hw, E.dt), 0, 0, 0, 6)) return false;

    PolyHTU W2 = p2 * (R1.cq1 * (Q_poly - ((Iv(1.0) / Iv::from_int(3)) * t) * Sigma2)
                       + R1.cq2 * (Sigma2 * H_poly) - (C.overclaim_delta * t) * One);
    PolyHTU P_pi2 = (C.pi2 * u2) * Hw2;

    PolyHTU P_w1_aniso(0, 0, 2);
    for (int k = 0; k < 3; ++k) {
        PolyHTU term = (Iv::from_int(2) * g1p) * H_poly + (Iv::from_int(4) * g1pp) * (Y[k] * H_poly)
                       + (Iv::from_int(8) * g1p) * (e[k] * Y[k]) + (Iv::from_int(2) * g1) * e[k];
        P_w1_aniso = P_w1_aniso + Iv(0.5) * (e[k] * term);
    }

    PolyHTU Zero0 = PolyHTU::scalar(Jet1(Iv(0.0)));
    PolyHTU P_w2(0, 0, 3);
    for (int k = 0; k < 3; ++k) {
        PolyHTU ek = e[k], ek2 = ek * ek;
        PolyHTU y_dkI[5] = {
            Zero0,
            Iv::from_int(2) * (Sigma2 * (ek * Y[k])),
            Iv::from_int(2) * (ek2 * Y[k]),
            Iv::from_int(4) * (ek * (H_poly * Y[k])),
            Iv::from_int(2) * (Y[k] * (ek * Q_poly + ek2 * H_poly))
        };
        PolyHTU dkkI[5] = {
            Zero0,
            Iv::from_int(2) * (Sigma2 * ek),
            Iv::from_int(2) * ek2,
            Iv::from_int(4) * (ek * H_poly) + Iv::from_int(8) * (ek2 * Y[k]),
            Iv::from_int(2) * (ek * Q_poly + ek2 * H_poly) + Iv::from_int(8) * ((ek * ek2) * Y[k])
        };
        PolyHTU acc(0, 0, 3);
        for (int m = 0; m < 5; ++m) {
            acc = acc + ((Iv::from_int(2) * f2p[m]) * One + (Iv::from_int(4) * f2pp[m]) * Y[k]) * I_p[m]
                      + (Iv::from_int(4) * f2p[m]) * y_dkI[m] + f2[m] * dkkI[m];
        }
        P_w2 = P_w2 + Iv(0.5) * (a[k] * acc);
    }

    PolyHTU P_dG1_aniso(0, 0, 2);
    for (int k = 0; k < 3; ++k) {
        PolyHTU ek = e[k];
        PolyHTU t1_p = (A - B) * H_poly + (t * B) * ek;
        PolyHTU t2_p = (Ap - Bp) * H_poly + (A + t * Bp) * ek;
        P_dG1_aniso = P_dG1_aniso + ek * (t1_p + Iv::from_int(2) * (Y[k] * t2_p));
    }

    Jet1 Q2_0[10], q2[10], q2p[10];
    for (int m = 0; m < 10; ++m) {
        auto Q2m = eval_poly4_j1(R1.Q2[m], t);
        Q2_0[m] = Q2m[0]; q2[m] = u * Q2m[0]; q2p[m] = -Q2m[0] + u * Q2m[1];
    }
    PolyHTU P_dG2(0, 0, 3), P_quot_lin(0, 0, 3), P_quot_sq(0, 0, 5);
    for (int k = 0; k < 3; ++k) {
        PolyHTU ek = e[k], ek2 = ek * ek, ak = a[k];
        PolyHTU Jmk[10] = {
            Sigma2, Sigma2 * ek, ek2, Q_poly, ek * H_poly,
            H_poly * H_poly, ek2 * Y[k], ek * (Y[k] * H_poly), ek * Q_poly, H_poly * Q_poly
        };
        PolyHTU y_dkJ[10] = {
            Zero0, Zero0, Zero0,
            Iv::from_int(2) * (ek2 * Y[k]), Iv::from_int(2) * (ek2 * Y[k]),
            Iv::from_int(4) * (ek * (H_poly * Y[k])), Iv::from_int(2) * (ek2 * Y[k]),
            Iv::from_int(2) * (ek * (Y[k] * H_poly)) + Iv::from_int(2) * (ek2 * (Y[k] * Y[k])),
            Iv::from_int(2) * ((ek * ek2) * Y[k]),
            Iv::from_int(2) * (Y[k] * (ek * Q_poly + ek2 * H_poly))
        };
        PolyHTU accG(0, 0, 3), KG2_yk(0, 0, 2);
        for (int m = 0; m < 10; ++m) {
            accG = accG + (q2[m] * One + (Iv::from_int(2) * q2p[m]) * Y[k]) * Jmk[m] + q2[m] * y_dkJ[m];
            KG2_yk = KG2_yk + Q2_0[m] * Jmk[m];
        }
        P_dG2 = P_dG2 + ak * accG;
        PolyHTU KG1_yk = (PA - KB) * H_poly + (t * KB) * ek;
        PolyHTU Nk_yk = (KG1_yk - (Iv::from_int(2) * F) * Hw1) + h * (KG2_yk - (Iv::from_int(2) * F) * Hw2);
        P_quot_lin = P_quot_lin + (Iv::from_int(4) * F) * (ek * (Y[k] * (KG1_yk - F * Hw1)))
                                + (Iv::from_int(4) * F) * (ak * (Y[k] * (KG2_yk - F * Hw2)));
        P_quot_sq = P_quot_sq + ak * (Y[k] * (Nk_yk * Nk_yk));
    }
    PolyHTU Lin = W2 - (P_pi2 + P_w1_aniso + P_w2 + P_dG1_aniso + P_dG2 + P_quot_lin);
    PolyHTU Num = Hw * Lin - P_quot_sq;
    return certify_tensor_bern_pos(poly_htu_to_tensor_bern(Num, E.dt), 0, 0, 0, max_splits);
}

void verify_regime1_It_recursive(const Constants3D& C, const Regime1Data& R1, double ta, double tb, int depth) {
    if (ta < 0.999755859375 && tb > 0.999755859375) {
        verify_regime1_It_recursive(C, R1, ta, 0.999755859375, depth);
        verify_regime1_It_recursive(C, R1, 0.999755859375, tb, depth);
        return;
    }
    if (check_regime1_It(C, R1, ta, tb, std::min(16, 6 + 2 * depth))) return;
    if (depth >= 20) {
        std::ostringstream oss;
        oss << "Regime I failed on t=[" << ta << "," << tb << "]";
        throw std::runtime_error(oss.str());
    }
    double tm = 0.5 * (ta + tb);
    verify_regime1_It_recursive(C, R1, ta, tm, depth + 1);
    verify_regime1_It_recursive(C, R1, tm, tb, depth + 1);
}

// ============================================================================
// 2. Trapezoid Triangles Verification (44 Unit-Ball + 28 Outer-Ellipsoid)
// ============================================================================
struct TriCert {
    std::string kind;
    int64_t pq_denom, R_den, denom;
    int deg;
    std::array<std::pair<int64_t, int64_t>, 3> verts_num;
    std::array<int64_t, 3> R_num;
    std::vector<int64_t> bw_int, cw_int;
    std::array<std::pair<int64_t, int64_t>, 3> g_int;
    std::array<std::array<std::vector<int64_t>, 3>, 3> flux_int; // [i][k], empty if a_k^(i) == 0
};

std::array<Iv, 3> pq_to_a_iv(int64_t p_num, int64_t q_num, int64_t d) {
    // a1 = 1 - (p+q)/d, a2 = 1 + (p - 2q)/(2d), a3 = 1 + (p + 4q)/(2d)
    return {
        Iv::rat(d - p_num - q_num, d),
        Iv::rat(2 * d + p_num - 2 * q_num, 2 * d),
        Iv::rat(2 * d + p_num + 4 * q_num, 2 * d)
    };
}

// Evaluate sum_{m=0}^{19} c_m e1^a e2^b e3^c where e_k = scale_k * u_k on Delta_2!
template <typename S>
PolyD2T<S> eval_poly3_on_d2(const std::vector<Mon3>& mons, const std::vector<Iv>& coeffs, int off,
                            const S& s0, const S& s1, const S& s2) {
    S s0p[4] = {S(Iv(1.0)), s0, s0 * s0, (s0 * s0) * s0};
    S s1p[4] = {S(Iv(1.0)), s1, s1 * s1, (s1 * s1) * s1};
    S s2p[4] = {S(Iv(1.0)), s2, s2 * s2, (s2 * s2) * s2};
    PolyD2T<S> acc[4] = {PolyD2T<S>(0), PolyD2T<S>(1), PolyD2T<S>(2), PolyD2T<S>(3)};
    for (size_t idx = 0; idx < mons.size(); ++idx) {
        auto [a, b, c] = mons[idx];
        int d = a + b + c;
        int id = PolyD2T<S>::idx_of(d, a, b);
        acc[d].c[id] = acc[d].c[id] + coeffs[off + idx] * ((s0p[a] * s1p[b]) * s2p[c]);
    }
    return acc[0].elevate_to(3) + acc[1].elevate_to(3) + acc[2].elevate_to(3) + acc[3];
}

inline void check_midpoint_not_refuted_j1(const PolyJ1& PJ, const char* label) {
    int d = PJ.deg;
    if (PJ.c[PolyJ1::idx_of(d, d, 0)].m.hi <= 0.0 ||
        PJ.c[PolyJ1::idx_of(d, 0, d)].m.hi <= 0.0 ||
        PJ.c[PolyJ1::idx_of(d, 0, 0)].m.hi <= 0.0) {
        throw std::runtime_error(std::string(label) + ": refuted at midpoint corner");
    }
    Iv s(0.0);
    for (int m = 0; m < PJ.sz; ++m) s = s + PJ.c[m].m;
    if (s.hi <= 0.0) {
        throw std::runtime_error(std::string(label) + ": refuted at midpoint centroid");
    }
}

// Ball triangle interior verification on I_t = [ta, tb] subset [0, 1] for vertex i:
bool check_ball_tri_It(const Constants3D& C, const std::vector<Mon3>& mons,
                       const TriCert& T, int vi, const std::array<Iv, 3>& ai,
                       const std::vector<Iv>& cw, const std::array<Iv, 3>& cmult,
                       const std::array<std::vector<Iv>, 3>& cJ, const RadialEncl& E, int max_u_splits) {
    Jet1 t = E.jt, u = E.ju, u2 = sqr_j1(u);
    PolyJ1 One = PolyJ1::constant(Jet1(Iv(1.0)));
    PolyJ1 U[3] = {PolyJ1::coord(0), PolyJ1::coord(1), PolyJ1::coord(2)};
    PolyJ1 Y[3] = {t * U[0], t * U[1], t * U[2]};

    PolyJ1 Pw = eval_poly3_on_d2<Jet1>(mons, cw, 1, t, t, t);
    PolyJ1 W_red = (cw[0] * E.jHw0) * One + Pw;
    PolyJ1 W_val = (cw[0] * E.jw0) * One + u2 * Pw;

    Jet1 tp[4] = {Jet1(Iv(1.0)), t, sqr_j1(t), sqr_j1(t) * t};
    PolyJ1 Lw = (-C.pi2) * W_val;
    for (int k = 0; k < 3; ++k) {
        PolyJ1 wkk = ((cw[0] * Iv::from_int(2)) * E.jw0_d1) * One + ((cw[0] * Iv::from_int(4)) * E.jw0_d2) * Y[k];
        PolyJ1 accM[4] = {PolyJ1(0), PolyJ1(1), PolyJ1(2), PolyJ1(3)};
        PolyJ1 accMk[3] = {PolyJ1(0), PolyJ1(1), PolyJ1(2)};
        PolyJ1 accMkk[2] = {PolyJ1(0), PolyJ1(1)};
        for (size_t idx = 0; idx < mons.size(); ++idx) {
            int ex[3] = {mons[idx].a, mons[idx].b, mons[idx].c};
            int d = ex[0] + ex[1] + ex[2];
            const Iv& cm = cw[1 + idx];
            accM[d].c[PolyJ1::idx_of(d, ex[0], ex[1])] = accM[d].c[PolyJ1::idx_of(d, ex[0], ex[1])] + cm * tp[d];
            if (ex[k] >= 1) {
                int e1[3] = {ex[0], ex[1], ex[2]}; e1[k] -= 1;
                accMk[d - 1].c[PolyJ1::idx_of(d - 1, e1[0], e1[1])] =
                    accMk[d - 1].c[PolyJ1::idx_of(d - 1, e1[0], e1[1])] + (cm * Iv::from_int(ex[k])) * tp[d - 1];
            }
            if (ex[k] >= 2) {
                int e2[3] = {ex[0], ex[1], ex[2]}; e2[k] -= 2;
                accMkk[d - 2].c[PolyJ1::idx_of(d - 2, e2[0], e2[1])] =
                    accMkk[d - 2].c[PolyJ1::idx_of(d - 2, e2[0], e2[1])] + (cm * Iv::from_int(ex[k] * (ex[k] - 1))) * tp[d - 2];
            }
        }
        PolyJ1 M = accM[0].elevate_to(3) + accM[1].elevate_to(3) + accM[2].elevate_to(3) + accM[3];
        PolyJ1 Mk = accMk[0].elevate_to(2) + accMk[1].elevate_to(2) + accMk[2];
        PolyJ1 Mkk = accMkk[0].elevate_to(1) + accMkk[1];
        PolyJ1 dg = (Iv::from_int(-2) * u) * M + u2 * Mk;
        PolyJ1 d2g = Iv::from_int(2) * M - (Iv::from_int(4) * u) * Mk + u2 * Mkk;
        wkk = wkk + Iv::from_int(2) * dg + Iv::from_int(4) * (Y[k] * d2g);
        Lw = Lw - (Iv(0.5) * ai[k]) * wkk;
    }

    Jet1 p2 = sqr_j1(E.jp);
    Jet1 W_iso = C.Delta3_claim * (t * p2) - (Iv::from_int(2) * p2 + sqr_j1(E.jp + Iv::from_int(2) * (t * E.jpd1)));
    Jet1 an_c = Iv::from_int(-4) * (E.jpd1 * (E.jp + t * E.jpd1));
    PolyJ1 Wpot = W_iso * One;
    for (int k = 0; k < 3; ++k) {
        Wpot = Wpot + ((ai[k] - Iv(1.0)) * an_c + cmult[k] * p2) * Y[k];
    }

    PolyJ1 dJ_sum(4), Jsq_sum(7);
    for (int k = 0; k < 3; ++k) {
        const auto& ck = cJ[k];
        PolyJ1 accM[4] = {PolyJ1(0), PolyJ1(1), PolyJ1(2), PolyJ1(3)};
        PolyJ1 accMk[3] = {PolyJ1(0), PolyJ1(1), PolyJ1(2)};
        for (size_t idx = 0; idx < mons.size(); ++idx) {
            int ex[3] = {mons[idx].a, mons[idx].b, mons[idx].c};
            int d = ex[0] + ex[1] + ex[2];
            const Iv& cv = ck[1 + idx];
            accM[d].c[PolyJ1::idx_of(d, ex[0], ex[1])] = accM[d].c[PolyJ1::idx_of(d, ex[0], ex[1])] + cv * tp[d];
            if (ex[k] >= 1) {
                int e1[3] = {ex[0], ex[1], ex[2]}; e1[k] -= 1;
                accMk[d - 1].c[PolyJ1::idx_of(d - 1, e1[0], e1[1])] =
                    accMk[d - 1].c[PolyJ1::idx_of(d - 1, e1[0], e1[1])] + (cv * Iv::from_int(ex[k])) * tp[d - 1];
            }
        }
        PolyJ1 M = accM[0].elevate_to(3) + accM[1].elevate_to(3) + accM[2].elevate_to(3) + accM[3];
        PolyJ1 Mk = accMk[0].elevate_to(2) + accMk[1].elevate_to(2) + accMk[2];
        PolyJ1 dJk = ((ck[0] * Iv::from_int(2)) * E.ju0_rad) * One + ((ck[0] * Iv::from_int(4)) * E.ju0_rad_p) * Y[k]
                     + u * M + Iv::from_int(2) * (Y[k] * ((-M) + u * Mk));
        dJ_sum = dJ_sum + dJk;
        PolyJ1 Gk_red = ((ck[0] * Iv::from_int(2)) * E.jK0) * One + M;
        Jsq_sum = Jsq_sum + (Iv(1.0) / ai[k]) * (Y[k] * (Gk_red * Gk_red));
    }
    (void)T; (void)vi;
    PolyJ1 Num_j = W_red * (Wpot + Lw - dJ_sum) - Jsq_sum;
    check_midpoint_not_refuted_j1(Num_j, "BallTri");
    PolyD2 Num = enclose_poly_j1(Num_j, E.dt);
    return certify_bernstein_pos_d2(Num.deg, to_bernstein_d2(Num), max_u_splits);
}

void verify_ball_tri_recursive(const Constants3D& C, const std::vector<Mon3>& mons,
                               const TriCert& T, int vi, const std::array<Iv, 3>& ai,
                               const std::vector<Iv>& cw, const std::array<Iv, 3>& cmult,
                               const std::array<std::vector<Iv>, 3>& cJ,
                               double ta, double tb, int depth) {
    RadialEncl E = eval_radial_taylor1(C, ta, tb);
    if (check_ball_tri_It(C, mons, T, vi, ai, cw, cmult, cJ, E, std::min(15, 8 + depth))) return;
    if (depth >= 22) {
        std::ostringstream oss;
        oss << "Ball tri failed at v" << vi << " t=[" << ta << "," << tb << "]";
        throw std::runtime_error(oss.str());
    }
    double tm = 0.5 * (ta + tb);
    verify_ball_tri_recursive(C, mons, T, vi, ai, cw, cmult, cJ, ta, tm, depth + 1);
    verify_ball_tri_recursive(C, mons, T, vi, ai, cw, cmult, cJ, tm, tb, depth + 1);
}

// Outer triangle Zone B ({t <= 1}, y_k^2 = t u_k, e_k = (t / R_k^2) u_k):
bool check_outer_zoneB_It(const Constants3D& C, const std::vector<Mon3>& mons,
                          const std::array<Iv, 3>& Rsq, const std::array<Iv, 3>& ai,
                          const std::array<bool, 3>& active_k,
                          const std::vector<Iv>& cw, const std::array<Iv, 3>& cmult,
                          const std::array<std::vector<Iv>, 3>& cJ, const RadialEncl& E, int max_u_splits) {
    Jet1 t = E.jt;
    Jet1 sc[3] = {(Iv(1.0) / Rsq[0]) * t, (Iv(1.0) / Rsq[1]) * t, (Iv(1.0) / Rsq[2]) * t};
    Jet1 scp[3][4];
    for (int k = 0; k < 3; ++k) {
        scp[k][0] = Jet1(Iv(1.0)); scp[k][1] = sc[k]; scp[k][2] = sqr_j1(sc[k]); scp[k][3] = scp[k][2] * sc[k];
    }
    PolyJ1 One = PolyJ1::constant(Jet1(Iv(1.0)));
    PolyJ1 U[3] = {PolyJ1::coord(0), PolyJ1::coord(1), PolyJ1::coord(2)};
    PolyJ1 Y[3] = {t * U[0], t * U[1], t * U[2]};
    PolyJ1 Ep[3] = {sc[0] * U[0], sc[1] * U[1], sc[2] * U[2]};
    PolyJ1 uE = One - (Ep[0] + Ep[1] + Ep[2]);
    PolyJ1 uE2 = uE * uE;
    PolyJ1 uE3 = uE2 * uE;

    PolyJ1 Pw = eval_poly3_on_d2<Jet1>(mons, cw, 1, sc[0], sc[1], sc[2]);
    PolyJ1 W_val = (cw[0] * E.jw0) * One + uE3 * Pw;

    PolyJ1 Lw = (-C.pi2) * W_val;
    for (int k = 0; k < 3; ++k) {
        PolyJ1 wkk = ((cw[0] * Iv::from_int(2)) * E.jw0_d1) * One + ((cw[0] * Iv::from_int(4)) * E.jw0_d2) * Y[k];
        PolyJ1 accM[4] = {PolyJ1(0), PolyJ1(1), PolyJ1(2), PolyJ1(3)};
        PolyJ1 accMk[3] = {PolyJ1(0), PolyJ1(1), PolyJ1(2)};
        PolyJ1 accMkk[2] = {PolyJ1(0), PolyJ1(1)};
        for (size_t idx = 0; idx < mons.size(); ++idx) {
            int ex[3] = {mons[idx].a, mons[idx].b, mons[idx].c};
            int d = ex[0] + ex[1] + ex[2];
            Jet1 c_sc = cw[1 + idx] * ((scp[0][ex[0]] * scp[1][ex[1]]) * scp[2][ex[2]]);
            accM[d].c[PolyJ1::idx_of(d, ex[0], ex[1])] = accM[d].c[PolyJ1::idx_of(d, ex[0], ex[1])] + c_sc;
            if (ex[k] >= 1) {
                int e1[3] = {ex[0], ex[1], ex[2]}; e1[k] -= 1;
                Jet1 c1 = (cw[1 + idx] * Iv::from_int(ex[k])) * ((scp[0][e1[0]] * scp[1][e1[1]]) * scp[2][e1[2]]);
                accMk[d - 1].c[PolyJ1::idx_of(d - 1, e1[0], e1[1])] = accMk[d - 1].c[PolyJ1::idx_of(d - 1, e1[0], e1[1])] + c1;
            }
            if (ex[k] >= 2) {
                int e2[3] = {ex[0], ex[1], ex[2]}; e2[k] -= 2;
                Jet1 c2 = (cw[1 + idx] * Iv::from_int(ex[k] * (ex[k] - 1))) * ((scp[0][e2[0]] * scp[1][e2[1]]) * scp[2][e2[2]]);
                accMkk[d - 2].c[PolyJ1::idx_of(d - 2, e2[0], e2[1])] = accMkk[d - 2].c[PolyJ1::idx_of(d - 2, e2[0], e2[1])] + c2;
            }
        }
        PolyJ1 M = accM[0].elevate_to(3) + accM[1].elevate_to(3) + accM[2].elevate_to(3) + accM[3];
        PolyJ1 Mk = accMk[0].elevate_to(2) + accMk[1].elevate_to(2) + accMk[2];
        PolyJ1 Mkk = accMkk[0].elevate_to(1) + accMkk[1];
        PolyJ1 dg = Iv::from_int(-3) * (uE2 * M) + uE3 * Mk;
        PolyJ1 d2g = Iv::from_int(6) * (uE * M) - Iv::from_int(6) * (uE2 * Mk) + uE3 * Mkk;
        wkk = wkk + (Iv(1.0) / Rsq[k]) * (Iv::from_int(2) * dg + Iv::from_int(4) * (Ep[k] * d2g));
        Lw = Lw - (Iv(0.5) * ai[k]) * wkk;
    }

    Jet1 p2 = sqr_j1(E.jp);
    Jet1 W_iso = C.Delta3_claim * (t * p2) - (Iv::from_int(2) * p2 + sqr_j1(E.jp + Iv::from_int(2) * (t * E.jpd1)));
    Jet1 an_c = Iv::from_int(-4) * (E.jpd1 * (E.jp + t * E.jpd1));
    PolyJ1 Wpot = W_iso * One;
    for (int k = 0; k < 3; ++k) Wpot = Wpot + ((ai[k] - Iv(1.0)) * an_c + cmult[k] * p2) * Y[k];

    PolyJ1 dJ_sum(5), Jsq_sum(11);
    for (int k = 0; k < 3; ++k) {
        if (!active_k[k]) continue;
        const auto& ck = cJ[k];
        PolyJ1 accM[4] = {PolyJ1(0), PolyJ1(1), PolyJ1(2), PolyJ1(3)};
        PolyJ1 accMk[3] = {PolyJ1(0), PolyJ1(1), PolyJ1(2)};
        for (size_t idx = 0; idx < mons.size(); ++idx) {
            int ex[3] = {mons[idx].a, mons[idx].b, mons[idx].c};
            int d = ex[0] + ex[1] + ex[2];
            Jet1 c_sc = ck[1 + idx] * ((scp[0][ex[0]] * scp[1][ex[1]]) * scp[2][ex[2]]);
            accM[d].c[PolyJ1::idx_of(d, ex[0], ex[1])] = accM[d].c[PolyJ1::idx_of(d, ex[0], ex[1])] + c_sc;
            if (ex[k] >= 1) {
                int e1[3] = {ex[0], ex[1], ex[2]}; e1[k] -= 1;
                Jet1 c1 = (ck[1 + idx] * Iv::from_int(ex[k])) * ((scp[0][e1[0]] * scp[1][e1[1]]) * scp[2][e1[2]]);
                accMk[d - 1].c[PolyJ1::idx_of(d - 1, e1[0], e1[1])] = accMk[d - 1].c[PolyJ1::idx_of(d - 1, e1[0], e1[1])] + c1;
            }
        }
        PolyJ1 M = accM[0].elevate_to(3) + accM[1].elevate_to(3) + accM[2].elevate_to(3) + accM[3];
        PolyJ1 Mk = accMk[0].elevate_to(2) + accMk[1].elevate_to(2) + accMk[2];
        PolyJ1 Gp = uE2 * M;
        PolyJ1 dJk = ((ck[0] * Iv::from_int(2)) * E.ju0_rad) * One + ((ck[0] * Iv::from_int(4)) * E.ju0_rad_p) * Y[k]
                     + Gp + Iv::from_int(2) * (Ep[k] * (Iv::from_int(-2) * (uE * M) + uE2 * Mk));
        dJ_sum = dJ_sum + dJk;
        PolyJ1 Gk_tot = ((ck[0] * Iv::from_int(2)) * E.ju0_rad) * One + Gp;
        Jsq_sum = Jsq_sum + (Iv(1.0) / ai[k]) * (Y[k] * (Gk_tot * Gk_tot));
    }
    PolyJ1 Num_j = W_val * (Wpot + Lw - dJ_sum) - Jsq_sum;
    check_midpoint_not_refuted_j1(Num_j, "OuterZoneB");
    PolyD2 Num = enclose_poly_j1(Num_j, E.dt);
    return certify_bernstein_pos_d2(Num.deg, to_bernstein_d2(Num), max_u_splits);
}

void verify_outer_zoneB_recursive(const Constants3D& C, const std::vector<Mon3>& mons,
                                  const std::array<Iv, 3>& Rsq, const std::array<Iv, 3>& ai,
                                  const std::array<bool, 3>& active_k,
                                  const std::vector<Iv>& cw, const std::array<Iv, 3>& cmult,
                                  const std::array<std::vector<Iv>, 3>& cJ,
                                  double ta, double tb, int depth) {
    RadialEncl E = eval_radial_taylor1(C, ta, tb);
    if (check_outer_zoneB_It(C, mons, Rsq, ai, active_k, cw, cmult, cJ, E, std::min(15, 8 + depth))) return;
    if (depth >= 22) throw std::runtime_error("Outer Zone B failed");
    double tm = 0.5 * (ta + tb);
    verify_outer_zoneB_recursive(C, mons, Rsq, ai, active_k, cw, cmult, cJ, ta, tm, depth + 1);
    verify_outer_zoneB_recursive(C, mons, Rsq, ai, active_k, cw, cmult, cJ, tm, tb, depth + 1);
}

// Outer triangle Zone A ({t >= 1 and s = E(y) <= 1}, e_k = s * eh_k for eh in Delta_2):
// Builds the exact degree-9 polynomial Num_A(s, eh) = Pw * (t^2 W + t^2 Lw - t^2 dJ) - t^2 (1-s) sum J_red^2 / a_k
// AND simultaneously tracks the linear Bernstein net T_net(eh) = s.hi * sum R_k^2 eh_k on sub-triangles of Delta_2
// so sub-triangles with max(T_net) < 1.0 (strictly inside {t < 1}) are pruned cleanly!
bool certify_zoneA_subtri(int d, const BernArr& B_num,
                          const std::array<double, 3>& t_lo_verts,
                          const std::array<double, 3>& t_hi_verts, int max_splits) {
    if (t_hi_verts[0] < 1.0 && t_hi_verts[1] < 1.0 && t_hi_verts[2] < 1.0) return true;
    int sz = PolyD2::n_coeffs(d);
    double min_lo = 1e100;
    for (int m = 0; m < sz; ++m) min_lo = std::min(min_lo, B_num[m].lo);
    if (min_lo > 0.0) return true;
    // If a corner is definitely in Zone A (t_lo >= 1.0) and its exact corner interval .lo <= 0, abort immediately so s splits!
    if ((t_lo_verts[0] >= 1.0 && B_num[PolyD2::idx_of(d, d, 0)].lo <= 0.0) ||
        (t_lo_verts[1] >= 1.0 && B_num[PolyD2::idx_of(d, 0, d)].lo <= 0.0) ||
        (t_lo_verts[2] >= 1.0 && B_num[PolyD2::idx_of(d, 0, 0)].lo <= 0.0)) {
        return false;
    }
    if (max_splits <= 0) return false;
    BernArr BL, BR;
    split_bernstein_nvb(d, B_num, BL, BR);
    double t_lo_mid = 0.5 * (t_lo_verts[0] + t_lo_verts[1]);
    double t_hi_mid = 0.5 * (t_hi_verts[0] + t_hi_verts[1]);
    if (t_lo_mid >= 1.0 && BL[PolyD2::idx_of(d, 0, 0)].lo <= 0.0) return false;
    return certify_zoneA_subtri(d, BL, {t_lo_verts[2], t_lo_verts[0], t_lo_mid}, {t_hi_verts[2], t_hi_verts[0], t_hi_mid}, max_splits - 1) &&
           certify_zoneA_subtri(d, BR, {t_lo_verts[1], t_lo_verts[2], t_lo_mid}, {t_hi_verts[1], t_hi_verts[2], t_hi_mid}, max_splits - 1);
}

bool check_outer_zoneA_Is(const Constants3D& C, const std::vector<Mon3>& mons,
                          const std::array<Iv, 3>& Rsq, const std::array<Iv, 3>& ai,
                          const std::array<bool, 3>& active_k,
                          const std::vector<Iv>& cw, const std::array<Iv, 3>& cmult,
                          const std::array<std::vector<Iv>, 3>& cJ, double sa, double sb, int max_u_splits) {
    double max_R2 = std::max({Rsq[0].hi, Rsq[1].hi, Rsq[2].hi});
    if (sb * max_R2 < 1.0) return true;

    double sm = 0.5 * (sa + sb);
    Iv Is(sa, sb), Ism(sm, sm), ds_c = Is - Ism;
    Jet1 s(Ism, Iv(1.0), Is, Iv(1.0), Iv(0.0));
    Jet1 uE = Jet1(Iv(1.0)) - s, uE2 = sqr_j1(uE), uE3 = uE2 * uE;
    Jet1 sp[4] = {Jet1(Iv(1.0)), s, sqr_j1(s), sqr_j1(s) * s};
    PolyJ1 EH[3] = {PolyJ1::coord(0), PolyJ1::coord(1), PolyJ1::coord(2)};
    PolyJ1 Ep[3] = {s * EH[0], s * EH[1], s * EH[2]};
    PolyJ1 Y[3] = {Rsq[0] * Ep[0], Rsq[1] * Ep[1], Rsq[2] * Ep[2]};
    PolyJ1 T_poly = Y[0] + Y[1] + Y[2];
    PolyJ1 T2_poly = T_poly * T_poly;

    PolyJ1 Pw = eval_poly3_on_d2<Jet1>(mons, cw, 1, s, s, s);
    PolyJ1 Lw = (-C.pi2) * (uE3 * Pw);
    for (int k = 0; k < 3; ++k) {
        PolyJ1 accM[4] = {PolyJ1(0), PolyJ1(1), PolyJ1(2), PolyJ1(3)};
        PolyJ1 accMk[3] = {PolyJ1(0), PolyJ1(1), PolyJ1(2)};
        PolyJ1 accMkk[2] = {PolyJ1(0), PolyJ1(1)};
        for (size_t idx = 0; idx < mons.size(); ++idx) {
            int ex[3] = {mons[idx].a, mons[idx].b, mons[idx].c};
            int d = ex[0] + ex[1] + ex[2];
            const Iv& cm = cw[1 + idx];
            accM[d].c[PolyJ1::idx_of(d, ex[0], ex[1])] = accM[d].c[PolyJ1::idx_of(d, ex[0], ex[1])] + cm * sp[d];
            if (ex[k] >= 1) {
                int e1[3] = {ex[0], ex[1], ex[2]}; e1[k] -= 1;
                accMk[d - 1].c[PolyJ1::idx_of(d - 1, e1[0], e1[1])] =
                    accMk[d - 1].c[PolyJ1::idx_of(d - 1, e1[0], e1[1])] + (cm * Iv::from_int(ex[k])) * sp[d - 1];
            }
            if (ex[k] >= 2) {
                int e2[3] = {ex[0], ex[1], ex[2]}; e2[k] -= 2;
                accMkk[d - 2].c[PolyJ1::idx_of(d - 2, e2[0], e2[1])] =
                    accMkk[d - 2].c[PolyJ1::idx_of(d - 2, e2[0], e2[1])] + (cm * Iv::from_int(ex[k] * (ex[k] - 1))) * sp[d - 2];
            }
        }
        PolyJ1 M = accM[0].elevate_to(3) + accM[1].elevate_to(3) + accM[2].elevate_to(3) + accM[3];
        PolyJ1 Mk = accMk[0].elevate_to(2) + accMk[1].elevate_to(2) + accMk[2];
        PolyJ1 Mkk = accMkk[0].elevate_to(1) + accMkk[1];
        PolyJ1 dg = (Iv::from_int(-3) * uE2) * M + uE3 * Mk;
        PolyJ1 d2g = (Iv::from_int(6) * uE) * M - (Iv::from_int(6) * uE2) * Mk + uE3 * Mkk;
        PolyJ1 wkk = (Iv(1.0) / Rsq[k]) * (Iv::from_int(2) * dg + Iv::from_int(4) * (Ep[k] * d2g));
        Lw = Lw - (Iv(0.5) * ai[k]) * wkk;
    }

    PolyJ1 T2_W(2);
    for (int k = 0; k < 3; ++k) {
        T2_W = T2_W + (C.Delta3_claim + cmult[k]) * (T_poly * Y[k]) + (ai[k] - Iv::from_int(3)) * Y[k];
    }

    PolyJ1 dJ_sum(4), Jred_sq_sum(7);
    for (int k = 0; k < 3; ++k) {
        if (!active_k[k]) continue;
        const auto& ck = cJ[k];
        PolyJ1 accM[4] = {PolyJ1(0), PolyJ1(1), PolyJ1(2), PolyJ1(3)};
        PolyJ1 accMk[3] = {PolyJ1(0), PolyJ1(1), PolyJ1(2)};
        for (size_t idx = 0; idx < mons.size(); ++idx) {
            int ex[3] = {mons[idx].a, mons[idx].b, mons[idx].c};
            int d = ex[0] + ex[1] + ex[2];
            const Iv& cv = ck[1 + idx];
            accM[d].c[PolyJ1::idx_of(d, ex[0], ex[1])] = accM[d].c[PolyJ1::idx_of(d, ex[0], ex[1])] + cv * sp[d];
            if (ex[k] >= 1) {
                int e1[3] = {ex[0], ex[1], ex[2]}; e1[k] -= 1;
                accMk[d - 1].c[PolyJ1::idx_of(d - 1, e1[0], e1[1])] =
                    accMk[d - 1].c[PolyJ1::idx_of(d - 1, e1[0], e1[1])] + (cv * Iv::from_int(ex[k])) * sp[d - 1];
            }
        }
        PolyJ1 M = accM[0].elevate_to(3) + accM[1].elevate_to(3) + accM[2].elevate_to(3) + accM[3];
        PolyJ1 Mk = accMk[0].elevate_to(2) + accMk[1].elevate_to(2) + accMk[2];
        PolyJ1 dJk = uE2 * M + Iv::from_int(2) * (Ep[k] * ((Iv::from_int(-2) * uE) * M + uE2 * Mk));
        dJ_sum = dJ_sum + dJk;
        Jred_sq_sum = Jred_sq_sum + (Iv(1.0) / ai[k]) * (Y[k] * (M * M));
    }

    PolyJ1 NumA_j = Pw * (T2_W + T2_poly * (Lw - dJ_sum)) - (uE * (T2_poly * Jred_sq_sum));
    PolyD2 NumA = enclose_poly_j1(NumA_j, ds_c);
    std::array<double, 3> t_lo_v = {-(keep_f64(-sa) * Rsq[0].lo), -(keep_f64(-sa) * Rsq[1].lo), -(keep_f64(-sa) * Rsq[2].lo)};
    std::array<double, 3> t_hi_v = {sb * Rsq[0].hi, sb * Rsq[1].hi, sb * Rsq[2].hi};
    return certify_zoneA_subtri(NumA.deg, to_bernstein_d2(NumA), t_lo_v, t_hi_v, max_u_splits);
}

void verify_outer_zoneA_recursive(const Constants3D& C, const std::vector<Mon3>& mons,
                                  const std::array<Iv, 3>& Rsq, const std::array<Iv, 3>& ai,
                                  const std::array<bool, 3>& active_k,
                                  const std::vector<Iv>& cw, const std::array<Iv, 3>& cmult,
                                  const std::array<std::vector<Iv>, 3>& cJ,
                                  double sa, double sb, int depth) {
    if (check_outer_zoneA_Is(C, mons, Rsq, ai, active_k, cw, cmult, cJ, sa, sb, std::min(15, 8 + depth))) return;
    if (depth >= 20) throw std::runtime_error("Outer Zone A failed");
    double sm = 0.5 * (sa + sb);
    verify_outer_zoneA_recursive(C, mons, Rsq, ai, active_k, cw, cmult, cJ, sa, sm, depth + 1);
    verify_outer_zoneA_recursive(C, mons, Rsq, ai, active_k, cw, cmult, cJ, sm, sb, depth + 1);
}

int run_verifier(int argc, char** argv) {
    if (std::fesetround(FE_UPWARD) != 0) {
        throw std::runtime_error("Failed to set FE_UPWARD rounding mode");
    }
    {
        Iv third = Iv::rat(1, 3);
        Iv bump = Iv(1.0) + Iv(1e-18);
        if (!(third.lo < third.hi && bump.hi > 1.0 && bump.lo == 1.0)) {
            throw std::runtime_error("FE_UPWARD runtime self-test failed");
        }
    }
    std::string json_path;
    int64_t overclaim_num = 0, overclaim_den = 1;
    int drop_tri_idx = -1;
    std::string zero_flux_target;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--tamper-overclaim-delta") {
            if (i + 1 >= argc) throw std::runtime_error("Missing argument for --tamper-overclaim-delta");
            std::string val = argv[++i];
            auto slash = val.find('/');
            if (slash == std::string::npos) {
                overclaim_num = std::stoll(val);
                overclaim_den = 1;
            } else {
                overclaim_num = std::stoll(val.substr(0, slash));
                overclaim_den = std::stoll(val.substr(slash + 1));
            }
            if (overclaim_num <= 0 || overclaim_den <= 0) throw std::runtime_error("Invalid overclaim fraction");
        } else if (arg == "--tamper-drop-triangle") {
            if (i + 1 >= argc) throw std::runtime_error("Missing argument for --tamper-drop-triangle");
            drop_tri_idx = std::stoi(argv[++i]);
        } else if (arg == "--tamper-zero-flux") {
            if (i + 1 >= argc) throw std::runtime_error("Missing argument for --tamper-zero-flux");
            zero_flux_target = argv[++i];
        } else if (!arg.empty() && arg[0] != '-' && json_path.empty()) {
            json_path = arg;
        } else {
            throw std::runtime_error("Unknown CLI argument: " + arg);
        }
    }
    if (json_path.empty()) json_path = "certificate_data.json";
    std::ifstream ifs(json_path);
    if (!ifs) {
        throw std::runtime_error("Cannot open " + json_path);
    }
    std::string content((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
    JsonVal root = JsonParser{content, 0}.parse();

    Constants3D C = init_constants();
    if (overclaim_num > 0) {
        C.overclaim_delta = Iv::rat(overclaim_num, overclaim_den);
        C.Delta3_claim = C.Delta3 - C.overclaim_delta;
    }
    std::cout << std::unitbuf << std::setprecision(16);
    std::cout << "[1/5] Self-certified constants (FE_UPWARD):\n"
              << "  pi      in [" << C.pi.lo << ", " << C.pi.hi << "]\n"
              << "  j_{3/2} in [" << C.j32.lo << ", " << C.j32.hi << "]\n"
              << "  Delta_3 in [" << C.Delta3.lo << ", " << C.Delta3.hi << "]\n";

    // Certify Hw0'(t) < 0 on [0, 1] -> Hw0(t) >= Hw0(1) = (Delta_3 - 2)/12 everywhere on [0, 1]!
    for (int b = 0; b < 256; ++b) {
        RadialEncl Eb = eval_radial_taylor1(C, double(b) / 256.0, double(b + 1) / 256.0);
        if (!(Eb.Hw0.lo > Iv::rat(693, 1000).hi)) {
            throw std::runtime_error("Hw0 > 693/1000 failed at b=" + std::to_string(b) + " [" + std::to_string(Eb.Hw0.lo) + "," + std::to_string(Eb.Hw0.hi) + "]");
        }
    }
    std::cout << "  Certified Hw0(t) > 0.693 on all of [0, 1].\n";

    // Parse Regime I
    const JsonVal& jr1 = root.at("regime1");
    if (jr1.at("h1_num").num != 1 || jr1.at("h1_den").num != 8) {
        throw std::runtime_error("Regime I h1 must be 1/8");
    }
    Regime1Data R1;
    R1.denom = jr1.at("denom").num;
    for (int k = 0; k < 5; ++k) {
        R1.P1[k] = Iv::rat(jr1.at("c_P1").arr[k].num, R1.denom);
        R1.PAs[k] = Iv::rat(jr1.at("c_PAs").arr[k].num, R1.denom);
    }
    for (int m = 0; m < 5; ++m)
        for (int k = 0; k < 5; ++k)
            R1.P2[m][k] = Iv::rat(jr1.at("c_P2").arr[m].arr[k].num, R1.denom);
    for (int m = 0; m < 10; ++m)
        for (int k = 0; k < 5; ++k)
            R1.Q2[m][k] = Iv::rat(jr1.at("c_Q2").arr[m].arr[k].num, R1.denom);
    R1.delta1 = Iv::rat(jr1.at("delta1").num, R1.denom);
    R1.cq1 = Iv::rat(jr1.at("c_quad1").num, R1.denom);
    R1.cq2 = Iv::rat(jr1.at("c_quad2").num, R1.denom);
    if (zero_flux_target == "regime1") {
        R1.PAs.fill(Iv(0.0));
        for (auto& row : R1.Q2) row.fill(Iv(0.0));
    }

    // Parse & verify exact topological cover of trapezoid 1/8 <= p + q <= 1
    const auto& jtris = root.at("triangles").arr;
    std::vector<TriCert> tris;
    tris.reserve(jtris.size());
    auto norm_tri_key = [](int64_t dg, std::array<std::pair<int64_t, int64_t>, 3> v) {
        // Normalize to denom 16 and sort vertices lexicographically
        int64_t mul = 16 / dg;
        if (dg * mul != 16) throw std::runtime_error("Unsupported pq_denom");
        for (auto& pt : v) { pt.first *= mul; pt.second *= mul; }
        std::sort(v.begin(), v.end());
        std::ostringstream oss;
        oss << v[0].first << "," << v[0].second << ";" << v[1].first << "," << v[1].second << ";" << v[2].first << "," << v[2].second;
        return oss.str();
    };

    std::vector<std::string> present_keys;
    auto T_BM3 = build_T_BM_int(3);
    auto mons3 = enum_mons_3d(3);

    int zero_flux_tri = (!zero_flux_target.empty() && zero_flux_target != "regime1") ? std::stoi(zero_flux_target) : -1;
    for (size_t raw_ti = 0; raw_ti < jtris.size(); ++raw_ti) {
        if (int(raw_ti) == drop_tri_idx) continue;
        const auto& jt = jtris[raw_ti];
        TriCert T;
        T.kind = jt.at("kind").str;
        T.pq_denom = jt.at("pq_denom").num;
        T.R_den = jt.at("R_den").num;
        T.denom = jt.at("denom").num;
        T.deg = int(jt.at("deg").num);
        if (T.deg != 3) throw std::runtime_error("Expected deg == 3");
        for (int i = 0; i < 3; ++i) {
            T.verts_num[i] = {jt.at("verts_num").arr[i].arr[0].num, jt.at("verts_num").arr[i].arr[1].num};
            T.R_num[i] = jt.at("R_num").arr[i].num;
            T.g_int[i] = {jt.at("g_int").arr[i].arr[0].num, jt.at("g_int").arr[i].arr[1].num};
            auto ai_chk = pq_to_a_iv(T.verts_num[i].first, T.verts_num[i].second, T.pq_denom);
            for (int k = 0; k < 3; ++k) {
                std::string fk = std::to_string(i) + "_" + std::to_string(k);
                if (jt.at("flux_int").has(fk)) {
                    for (const auto& x : jt.at("flux_int").at(fk).arr) T.flux_int[i][k].push_back(x.num);
                    if (T.flux_int[i][k].size() != 21) throw std::runtime_error("Expected 21 flux coeffs");
                } else {
                    // Must correspond to exact boundary a_k == 0!
                    if (!(T.verts_num[i].first + T.verts_num[i].second == T.pq_denom &&
                          (k == 0 || (k == 1 && T.verts_num[i].first == 0)))) {
                        throw std::runtime_error("Missing active flux block");
                    }
                }
            }
            (void)ai_chk;
        }
        for (const auto& x : jt.at("bw_int").arr) T.bw_int.push_back(x.num);
        for (const auto& x : jt.at("cw_int").arr) T.cw_int.push_back(x.num);
        if (T.bw_int.size() != 21 || T.cw_int.size() != 21) throw std::runtime_error("Expected 21 weight coeffs");

        // Exact int64 identity check: cw_int[0] == bw_int[0] and cw_int[1..] == T_BM3 * bw_int[1..]!
        if (T.cw_int[0] != T.bw_int[0]) throw std::runtime_error("cw_int[0] != bw_int[0]");
        for (size_t r = 0; r < 20; ++r) {
            int64_t s = 0;
            for (size_t c = 0; c < 20; ++c) s += T_BM3[r][c] * T.bw_int[1 + c];
            if (s != T.cw_int[1 + r]) throw std::runtime_error("Bernstein-to-monomial integer identity failed");
        }
        if (int(raw_ti) == zero_flux_tri) {
            for (int i = 0; i < 3; ++i)
                for (int k = 0; k < 3; ++k)
                    if (!T.flux_int[i][k].empty())
                        std::fill(T.flux_int[i][k].begin(), T.flux_int[i][k].end(), 0);
        }
        present_keys.push_back(norm_tri_key(T.pq_denom, T.verts_num));
        tris.push_back(std::move(T));
    }

    // Check exact topological cover of 1/8 <= p + q <= 1:
    // Strips [2/16, 4/16] at denom 16 (12 tris) + strips [2/8, 8/8] at denom 8 (60 tris) = 72 tris!
    std::vector<std::string> required_keys;
    auto add_req = [&](int64_t dg, int m_lo, int m_hi) {
        for (int m = m_lo; m < m_hi; ++m) {
            for (int i = 0; i <= m; ++i)
                required_keys.push_back(norm_tri_key(dg, {{{i, m - i}, {i + 1, m - i}, {i, m - i + 1}}}));
            for (int i = 0; i < m; ++i)
                required_keys.push_back(norm_tri_key(dg, {{{i + 1, m - i}, {i + 1, m - 1 - i}, {i, m - i}}}));
        }
    };
    add_req(16, 2, 4);
    add_req(8, 2, 8);
    std::sort(present_keys.begin(), present_keys.end());
    std::sort(required_keys.begin(), required_keys.end());
    if (present_keys != required_keys) {
        throw std::runtime_error("Trapezoid mesh partition failed exact coverage check");
    }
    std::cout << "[2/5] Verified exact 72-triangle partition of trapezoid {1/8 <= p + q <= 1} and exact Bernstein integer identities.\n";

    // Verify Regime I over [0, 1/8] x [0, 1] x [0, 1] x Delta_2
    std::cout << "[3/5] Verifying Regime I corner triangle (0 <= p + q <= 1/8)...\n";
    for (int it = 0; it < 63; ++it) {
        verify_regime1_It_recursive(C, R1, double(it) / 64.0, double(it + 1) / 64.0, 0);
    }
    verify_regime1_It_recursive(C, R1, 63.0 / 64.0, 0.99609375, 0);
    verify_regime1_It_recursive(C, R1, 0.99609375, 0.9990234375, 0);
    verify_regime1_It_recursive(C, R1, 0.9990234375, 0.999755859375, 0);
    verify_regime1_It_recursive(C, R1, 0.999755859375, 1.0, 0);
    std::cout << "  Regime I PASSED continuum verification!\n";

    // Verify all 72 triangles: weight positivity, exterior algebraic positivity, and continuum interior positivity!
    std::cout << "[4/5] Verifying all 72 trapezoid triangles (algebraic weight + algebraic exterior + continuum interior)...\n";
    int n_ball_ok = 0, n_outer_ok = 0;
    for (size_t ti = 0; ti < tris.size(); ++ti) {
        const auto& T = tris[ti];
        std::array<Iv, 3> R_iv = {Iv::rat(T.R_num[0], T.R_den), Iv::rat(T.R_num[1], T.R_den), Iv::rat(T.R_num[2], T.R_den)};
        std::array<Iv, 3> Rsq = {sqr(R_iv[0]), sqr(R_iv[1]), sqr(R_iv[2])};

        // 1. Continuum weight positivity check
        if (T.kind == "ball") {
            if (!(T.R_num[0] == T.R_den && T.R_num[1] == T.R_den && T.R_num[2] == T.R_den))
                throw std::runtime_error("Ball cert must have R == (1, 1, 1)");
            if (!(T.bw_int[0] > 0)) throw std::runtime_error("Ball bw_int[0] <= 0");
            Iv bw0 = Iv::rat(T.bw_int[0], T.denom);
            for (int j = 1; j <= 20; ++j) {
                if (!((bw0 * Iv::rat(693, 1000) + Iv::rat(T.bw_int[j], T.denom)).lo > 0.0))
                    throw std::runtime_error("Ball Bernstein weight positivity failed");
            }
        } else if (T.kind == "outer") {
            if (!(T.R_num[0] > T.R_den && T.R_num[1] > T.R_den && T.R_num[2] > T.R_den))
                throw std::runtime_error("Outer cert must have R_k > 1");
            if (!(T.bw_int[0] >= 0)) throw std::runtime_error("Outer bw_int[0] < 0");
            for (int j = 1; j <= 20; ++j) {
                if (!(T.bw_int[j] > 0)) throw std::runtime_error("Outer Bernstein weight positivity failed");
            }
        } else {
            throw std::runtime_error("Unknown triangle kind");
        }

        std::vector<Iv> cw(21);
        for (int m = 0; m < 21; ++m) cw[m] = Iv::rat(T.cw_int[m], T.denom);

        // 2. Exterior + Interior per vertex i = 0, 1, 2
        for (int vi = 0; vi < 3; ++vi) {
            auto ai = pq_to_a_iv(T.verts_num[vi].first, T.verts_num[vi].second, T.pq_denom);
            // Verify ordered simplex 0 <= a1 <= a2 <= a3
            if (!(T.verts_num[vi].first >= 0 && T.verts_num[vi].second >= 0 &&
                  T.verts_num[vi].first + T.verts_num[vi].second <= T.pq_denom))
                throw std::runtime_error("Vertex outside ordered simplex");

            Iv g1 = Iv::rat(T.g_int[vi].first, T.denom);
            Iv g2 = Iv::rat(T.g_int[vi].second, T.denom);
            std::array<Iv, 3> cmult = {g1, g2, -(g1 + g2)};

            // 6-entry algebraic exterior positivity on {E(y) >= 1}
            for (int j = 0; j < 3; ++j) {
                for (int k = j; k < 3; ++k) {
                    Iv M_ext = ((C.Delta3_claim + cmult[k]) * Rsq[j] + (ai[k] - Iv::from_int(3))) * Rsq[k]
                             + ((C.Delta3 + cmult[j]) * Rsq[k] + (ai[j] - Iv::from_int(3))) * Rsq[j];
                    if (!(M_ext.lo > 0.0)) {
                        throw std::runtime_error("Algebraic exterior positivity failed on tri " + std::to_string(ti));
                    }
                }
            }

            std::array<bool, 3> active_k = {!T.flux_int[vi][0].empty(), !T.flux_int[vi][1].empty(), !T.flux_int[vi][2].empty()};
            std::array<std::vector<Iv>, 3> cJ;
            for (int k = 0; k < 3; ++k) {
                if (active_k[k]) {
                    cJ[k].resize(21);
                    for (int m = 0; m < 21; ++m) cJ[k][m] = Iv::rat(T.flux_int[vi][k][m], T.denom);
                }
            }

            if (T.kind == "ball") {
                for (int it = 0; it < 32; ++it) {
                    verify_ball_tri_recursive(C, mons3, T, vi, ai, cw, cmult, cJ, double(it) / 32.0, double(it + 1) / 32.0, 0);
                }
            } else {
                // Zone B: {t <= 1}
                for (int it = 0; it < 32; ++it) {
                    verify_outer_zoneB_recursive(C, mons3, Rsq, ai, active_k, cw, cmult, cJ, double(it) / 32.0, double(it + 1) / 32.0, 0);
                }
                // Zone A: {t >= 1 and E <= 1}
                for (int is = 0; is < 32; ++is) {
                    verify_outer_zoneA_recursive(C, mons3, Rsq, ai, active_k, cw, cmult, cJ, double(is) / 32.0, double(is + 1) / 32.0, 0);
                }
            }
        }
        if (T.kind == "ball") ++n_ball_ok; else ++n_outer_ok;
    }
    std::cout << "[5/5] ALL CERTIFICATES PASSED CONTINUUM VERIFICATION! ("
              << "1 Regime I corner + " << n_ball_ok << " Unit-Ball triangles + "
              << n_outer_ok << " Outer-Ellipsoid triangles = 73/73 verified)\n"
              << "CPP_IEEE754_CERTIFIED: ThreeDimPPW <= 3*j_{3/2,1}^2/pi^2 (regions=73)\n";
    return 0;
}

int main(int argc, char** argv) {
    try {
        return run_verifier(argc, argv);
    } catch (const std::exception& e) {
        std::cerr << "VERIFICATION FAILED: " << e.what() << "\n";
        return 1;
    }
}
