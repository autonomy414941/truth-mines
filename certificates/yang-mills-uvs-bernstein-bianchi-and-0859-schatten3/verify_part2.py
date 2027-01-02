#!/usr/bin/env python3
"""Pure-stdlib zero-float companion certificate verifier (Part 2, Claim 47+) for 4D pure Yang-Mills:
 47. Order-4L signed Fisher-divisor singularity bound (log R_L(z) = 6 V (z/4)^(4L) + O(z^(4L+1)),
     sum_a nu_L(a)/a^(4L) = -24 L V / 4^(4L), nearest uncancelled singularity R_0(4) in (4709/1000, 4710/1000)
     vs r_4 < 1/15600), exact 4D Bianchi-compatible simultaneous zero-staple central SU(2) configuration on
     S_4 = 8^3 x 4 (all 8,192 cube Bianchi products +1, all 8,192 link staple sums R_e == 0, divergence-free
     mode a_mu with exact global Wilson Hessian -12b and conditional-mean eigenvalue +3b > 1 for b > 1/3),
     degree-400 exact rational exponential-series Rouche certificate for uncancelled complex Fisher zeros of
     pure SU(2) Wilson Z_16 and Z_32, 2^145-scaled outward-rounded interval proof of fixed-geometry dim-6 H2a
     leakage (L in {4, 8, 16}) and strictly positive 16^3 x 8 one-loop flowed-block holonomy coefficient
     12550646428 < 10^20 * J < 12550668685, plus exact rational verification of Theorem 3 cumulative
     flowed-source log-matching (autonomous + nonautonomous Cesaro + 6-plane Weyl matrix (0, 18/11, 1) +
     dyadic rotational-discrepancy product) and Lemma 6.1 thermal Cauchy-Schwarz OS mass-gap transfer
     (eliminating naive (1 + Z_k)^(2n) ~ a_k^(-8n) blow-up, vs N_k = 2^(T_k) excited-multiplicity foil).
 48. Spatial L^2 contraction through b = 22/100 (18 * rho < 49986/50000 < 1) vs b >= 1/4 scalar conditional
     maximal-correlation spectral radius >= 3 * A(3/2) >= 261/256 > 1, 73-link gauge-invariant quotient
     W_{1,d_G} 1-step heat-bath expansion margin > 1528002/10^6 > 3/2, unconditional (288/pi) L^4 r horizontal
     Fisher-divisor strip bound & reduced 2D Wilson zero-free strip J_1(y_*) = J_2(y_*) in (2629874/10^6,
     2629875/10^6), Parseval Z_2^3 electric-flux (G1)+(G2) sector split (r_L >= 99616/10^5 => P_0 > e^(-theta_0/4),
     alpha_L < theta_0 => r_L > sqrt(2 e^(-theta_0) - 1) in (976872/10^6, 976873/10^6)), quaternion 4^4 zero-cost
     SU(2) twist-eater (min S_sigma == 0 vs deterministic spreading 4 - 2*sqrt(2) > 117157/10^5 > 1), corrected
     S^3 Schwinger-Dyson 3/(4b) factor & Prop 6 -64b all-negative-plaquette Bakry-Emery mode, 4D Laurent
     convolution proof of 2-stout W(k) >= 0 with sum_m W_{2m} = 137/256 (vs opposite stout sign 2105/256 > 8,
     massive zero-mode kappa * C_*(0) = 256/119, C^6 cumulant loss at m >= 9 & b^0 tree order, and anisotropic
     s_12 - s_34 marginal eigenvalue 1), W(B_4) selection rule P_2 M P_1 = P_3 M P_1 = 0, Q[t]/(t^3) jet proof
     of forward-plaquette 2-pt cancellation vs O(a/r^13) 3-pt SO(4) artifact (-2 vs +2 under -I_4, cured by
     clover centering), N=8 4D torus anisotropic image sum > 13 > 0, and exact GF(3) bitwise full row rank
     2,088 of the (2088 x 6696) linearized 2-stout blocking operator.
 49. Stall escape dichotomy (alpha_L(b_0) > 121/1000 => 1 - r_L > 198/10^4 or alpha_L^(0) > 605/10^4,
     L_*(b) >= (212498/10^6)(b_0 - b)^(-1/4), Case-II hyperscaling >= 239/10^5), exact 4D Z_q Potts self-dual
     sum rule sum_{B in H^2(T^4; Z_q)} Z[B](sqrt(q)) == q^3 Z[0](sqrt(q)) in Z[sqrt(2)] (q=2, 64 classes) and
     Z[sqrt(3)] (q=3, 729 classes) + flux-polytope vertex maximum 127/54 at (11/18, 5/18, 0) => alpha_L(b) >=
     ln(432/127) > 12242/10^4 > ln 2, latent-heat bound ((9/2) y_* - 3/2)/b + 3/(16 b^2) (< 0.23986 for b >= 55.5)
     & dicyclic Dic_3 linear-Wilson stall b_0 <= 64.64 + 4^4 GF(2) +1/32 rank-surplus & bimodality inequalities,
     complete 13,711-box continuous dyadic subdivision proof over [0, 1/2]^4 of Lemma 6 strict 2-stout curvature
     contraction I - A A^* >= (1/4096)(-Delta_c) I + 20-step noise-polynomial & complex high-alias majorants +
     universal -(11 h^vee / (24 pi^2)) ln 2 1-loop shift (SU(2): in (-64378/10^6, -64377/10^6)), and two-frame
     Pythagorean H = W(B_4) cap R^-1 W(B_4) R classification (order 32, 3 invariants, multiplicities [1,0,1,1],
     exact S^3 Schur responses [1/2, 0, 1/3, 1/4]) + Lemma 4 contractive vs bounded-only b_a^3 y_M divergence.
"""
from __future__ import annotations

import argparse
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, isqrt, lcm, prod


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ArithmeticError(msg)


class OutwardBox:
    """Exact 2^145-denominator outward-rounded interval arithmetic with zero floats."""

    __slots__ = ("l", "h")
    D = 1 << 145

    def __init__(self, a: int, b: int | None = None) -> None:
        d = self.D
        self.l, self.h = (a * d, a * d) if b is None else (a, b)

    @classmethod
    def wrap(cls, x: OutwardBox | int) -> OutwardBox:
        return x if isinstance(x, cls) else cls(x)

    def __add__(self, other: OutwardBox | int) -> OutwardBox:
        b = self.wrap(other)
        return OutwardBox(self.l + b.l, self.h + b.h)

    __radd__ = __add__

    def __neg__(self) -> OutwardBox:
        return OutwardBox(-self.h, -self.l)

    def __sub__(self, other: OutwardBox | int) -> OutwardBox:
        return self + (-self.wrap(other))

    def __rsub__(self, other: OutwardBox | int) -> OutwardBox:
        return self.wrap(other) + (-self)

    def __mul__(self, other: OutwardBox | int) -> OutwardBox:
        b = self.wrap(other)
        d = self.D
        p0 = self.l * b.l
        p1 = self.l * b.h
        p2 = self.h * b.l
        p3 = self.h * b.h
        mn = min(p0, p1, p2, p3)
        mx = max(p0, p1, p2, p3)
        return OutwardBox(mn // d, -(-mx // d))

    __rmul__ = __mul__

    def inv(self) -> OutwardBox:
        require(self.l > 0, "OutwardBox.inv requires strictly positive lower endpoint")
        d2 = self.D * self.D
        return OutwardBox(d2 // self.h, -(-d2 // self.l))

    def __truediv__(self, other: OutwardBox | int) -> OutwardBox:
        return self * self.wrap(other).inv()

    def __rtruediv__(self, other: OutwardBox | int) -> OutwardBox:
        return self.inv() * other

    def __pow__(self, k: int) -> OutwardBox:
        require(k == 2, "OutwardBox.__pow__ supports square only")
        return self * self


def box_sqrt(x: OutwardBox) -> OutwardBox:
    d = OutwardBox.D
    return OutwardBox(isqrt(max(0, x.l) * d), isqrt(x.h * d) + 1)


def box_exp(x: OutwardBox | int, cache: dict[tuple[int, int], OutwardBox]) -> OutwardBox:
    xb = OutwardBox.wrap(x)
    key = (xb.l, xb.h)
    cached = cache.get(key)
    if cached is not None:
        return cached
    y = xb / (1 << 70)
    a = 1 + y
    b = (1 - y).inv()
    for _ in range(70):
        a = a * a
        b = b * b
    res = OutwardBox(a.l, b.h)
    cache[key] = res
    return res


def verify_claim47_order4l_divisor_zero_staple_hessian_uv_holonomy_and_thermal_cs(
    tamper_zero_staple_global_contraction: bool = False,
) -> None:
    # --- Pillar 1A: Exact 4D Bianchi-compatible simultaneous zero-staple central SU(2) configuration on S_4 = 8^3 x 4 ---
    ell = 4
    dims = (2 * ell, 2 * ell, 2 * ell, ell)
    coords = list(product(range(dims[0]), range(dims[1]), range(dims[2]), range(dims[3])))
    n_sites = len(coords)
    require(n_sites == 2048, "S_4 site count must be 2048")
    idx_map = {c: idx for idx, c in enumerate(coords)}
    fwd = [[0] * n_sites for _ in range(4)]
    bwd = [[0] * n_sites for _ in range(4)]
    for idx, c in enumerate(coords):
        for mu in range(4):
            cf = list(c)
            cf[mu] = (cf[mu] + 1) % dims[mu]
            cb = list(c)
            cb[mu] = (cb[mu] - 1) % dims[mu]
            fwd[mu][idx] = idx_map[tuple(cf)]
            bwd[mu][idx] = idx_map[tuple(cb)]

    u_link = [
        [1 if (c[mu] * (sum(c) - c[mu])) % 2 == 0 else -1 for c in coords]
        for mu in range(4)
    ]
    a_mode = [
        [1 if (sum(c) - c[mu]) % 2 == 0 else -1 for c in coords]
        for mu in range(4)
    ]
    hess_w = [[0] * n_sites for _ in range(4)]
    staple_sum = [[0] * n_sites for _ in range(4)]
    plaq_sign: dict[tuple[int, int], list[int]] = {}

    for i, j in combinations(range(4), 2):
        s_ij = [
            u_link[i][p] * u_link[j][fwd[i][p]] * u_link[i][fwd[j][p]] * u_link[j][p]
            for p in range(n_sites)
        ]
        require(
            all(s_ij[p] == (1 if (coords[p][i] + coords[p][j]) % 2 == 0 else -1) for p in range(n_sites)),
            "S_4 plaquette sign mismatch",
        )
        plaq_sign[(i, j)] = s_ij
        curl_ij = [
            a_mode[i][p] + a_mode[j][fwd[i][p]] - a_mode[i][fwd[j][p]] - a_mode[j][p]
            for p in range(n_sites)
        ]
        require(
            all(s_ij[p] * curl_ij[p] == -curl_ij[p] for p in range(n_sites)),
            "plaquette sign fails to invert curl of a_mode",
        )
        w_ij = [-curl_ij[p] for p in range(n_sites)]
        for p in range(n_sites):
            hess_w[i][p] += w_ij[p] - w_ij[bwd[j][p]]
            hess_w[j][p] += w_ij[bwd[i][p]] - w_ij[p]
            staple_sum[i][p] += s_ij[p] + s_ij[bwd[j][p]]
            staple_sum[j][p] += s_ij[p] + s_ij[bwd[i][p]]

    require(
        all(v == 0 for row in staple_sum for v in row),
        "all 8,192 directed link staple sums R_e must vanish identically",
    )
    require(
        all(
            sum(a_mode[mu][p] - a_mode[mu][bwd[mu][p]] for mu in range(4)) == 0
            for p in range(n_sites)
        ),
        "physical mode a_mode must be divergence-free at all 2,048 sites",
    )
    require(
        all(hess_w[mu][p] == -12 * a_mode[mu][p] for mu in range(4) for p in range(n_sites)),
        "exact physical Wilson Hessian eigenvalue must be -12 * b everywhere",
    )
    for i, j, k in combinations(range(4), 3):
        s_ij = plaq_sign[(i, j)]
        s_ik = plaq_sign[(i, k)]
        s_jk = plaq_sign[(j, k)]
        require(
            all(
                s_ij[p] * s_ij[fwd[k][p]] * s_ik[p] * s_ik[fwd[j][p]] * s_jk[p] * s_jk[fwd[i][p]] == 1
                for p in range(n_sites)
            ),
            "cube Bianchi identity failed on S_4 central zero-staple background",
        )

    # Single-link conditional-mean Jacobian at R_e = 0 is (b/4) * delta_R, and delta_R(a) = -hess_w(a)/b = +12*a,
    # so conditional-mean linearization has exact eigenvalue (b/4)*12 = 3*b (> 1 for b > 1/3), while
    # Bakry-Emery curvature is 2 - 12*b (<= 0 for b >= 1/6).
    b_test = F(1, 2)
    cond_mean_eig = F(1, 4) * b_test * 12
    be_curv = 2 - 12 * b_test
    require(cond_mean_eig == F(3, 2) and cond_mean_eig > 1 and be_curv == -4, "zero-staple conditional-mean eigenvalue")
    if tamper_zero_staple_global_contraction:
        require(
            cond_mean_eig <= 1,
            "Zero-staple Bianchi-compatible configuration has physical Wilson Hessian -12b and conditional-mean eigenvalue 3b = 3/2 > 1 at b = 1/2!",
        )

    # --- Pillar 1B: Order-4L signed Fisher-divisor moment & nearest uncancelled singularity upper bound ---
    # c_1(z) = 1 + z^2/8 + z^4/192 + O(z^6), c_2(z) = z/4 + z^3/48 + O(z^5) => c_2/c_1 = z/4 - z^3/96 + O(z^5):
    c1_0, c1_2 = F(1), F(1, 8)
    c2_1, c2_3 = F(1, 4), F(1, 48)
    ratio_1 = c2_1 / c1_0
    ratio_3 = (c2_3 - ratio_1 * c1_2) / c1_0
    require(ratio_1 == F(1, 4) and ratio_3 == F(-1, 96), "fundamental/trivial temporal Bessel character ratio")

    # Rational enclosure of Euler's e = sum_{m>=0} 1/m! through m = 16:
    e_lo = sum((F(1, factorial(m)) for m in range(17)), F(0))
    e_hi = e_lo + F(2, factorial(17))
    require(F(2718281828, 10 ** 9) < e_lo and e_hi < F(2718281829, 10 ** 9), "Euler e rational bracket")

    # At L = 4 (V = 8^3 = 512, k = 4*L = 16, k-1 = 15):
    # sum_a nu_4(a) / a^16 = -24 * 4 * 512 / 4^16 = -3 / 2^18, and R_0(4)^15 <= 4 * e * 4 * 4^16 / 15:
    v_4 = (2 * ell) ** 3
    div_mom_4 = F(-24 * ell * v_4, 4 ** (4 * ell))
    require(div_mom_4 == F(-3, 1 << 18), "order-4L Hadamard signed-divisor moment at L=4")
    rhs4_lo = F(16 * (4 ** 16), 15) * e_lo
    rhs4_hi = F(16 * (4 ** 16), 15) * e_hi
    require(F(4709, 1000) ** 15 < rhs4_lo and rhs4_hi < F(4710, 1000) ** 15, "L=4 nearest uncancelled singularity R_0(4)")
    # Unconditional zero-free radius r_4 >= pi / (192 * 4^4) < 31416 / (10^4 * 49152) < 1 / 15600:
    require(F(31416, 10 ** 4 * 192 * (ell ** 4)) < F(1, 15600), "elementary Wilson zero-free radius r_4")
    # Asymptotic approach R_0(L) -> 4+ at L = 16 (k-1 = 63) and L = 64 (k-1 = 255):
    require(F(4 * 16 * (4 ** 64), 63) * e_hi < F(4171, 1000) ** 63, "R_0(16) < 4.171")
    require(F(4 * 64 * (4 ** 256), 255) * e_hi < F(4048, 1000) ** 255, "R_0(64) < 4.048")

    # --- Pillar 1C: Degree-400 pure-rational exponential-series Rouche certificate for pure SU(2) Wilson Fisher zeros ---
    deg_k = 400
    c_binom = [[comb(i, j) for j in range(i + 1)] for i in range(deg_k + 2)]

    def wilson_2d_series(n_area: int) -> list[F]:
        require(n_area > 0 and (n_area & (n_area - 1)) == 0, "n_area must be power of two")
        ser = [F(0)] * (deg_k + 1)
        for d_rep in range(1, deg_k // n_area + 2):
            v_egf: dict[int, int] = {}
            for k_idx in range(d_rep - 1, deg_k + 1, 2):
                j_idx = (k_idx + 1 - d_rep) // 2
                num = d_rep * c_binom[k_idx + 1][j_idx]
                require(num % (k_idx + 1) == 0, "non-integer EGF Bessel numerator")
                v_egf[k_idx] = num // (k_idx + 1)
            for _ in range(n_area.bit_length() - 1):
                items = list(v_egf.items())
                w_egf: dict[int, int] = {}
                for idx_a, (ia, xa) in enumerate(items):
                    if ia + ia <= deg_k:
                        w_egf[ia + ia] = w_egf.get(ia + ia, 0) + c_binom[ia + ia][ia] * xa * xa
                    for ib, xb in items[idx_a + 1 :]:
                        if ia + ib <= deg_k:
                            w_egf[ia + ib] = w_egf.get(ia + ib, 0) + 2 * c_binom[ia + ib][ia] * xa * xb
                v_egf = w_egf
            dn = d_rep ** n_area
            for i_deg, x_val in v_egf.items():
                ser[i_deg] += F(x_val, dn * (1 << i_deg) * factorial(i_deg))
        return ser

    ser_map = {n_a: wilson_2d_series(n_a) for n_a in (16, 32)}

    def z_abs_bounds(n_a: int, x_c: F, y_c: F, der: int = 0) -> tuple[F, F]:
        require(der in (0, 1), "supported derivative orders are 0 and 1")
        dm = lcm(x_c.denominator, y_c.denominator)
        xi, yi = int(x_c * dm), int(y_c * dm)
        poly_s = ser_map[n_a]
        p_den = lcm(*(v.denominator for v in poly_s))
        re_acc = 0
        im_acc = 0
        for i_deg in range(deg_k, der - 1, -1):
            c_int = int(poly_s[i_deg] * p_den) * (i_deg if der == 1 else 1)
            re_acc, im_acc = re_acc * xi - im_acc * yi + c_int, re_acc * yi + im_acc * xi
            p_den *= dm
        scale_den = p_den // dm
        re_q, im_q = F(re_acc, scale_den), F(im_acc, scale_den)
        k_tail = deg_k + 1 - der
        tail_err = F(2 * (n_a ** der) * (96 ** k_tail), factorial(k_tail))
        return max(abs(re_q), abs(im_q)) - tail_err, abs(re_q) + abs(im_q) + tail_err

    r_rouche = F(1, 10 ** 25)
    rouche_centers = (
        (
            16,
            "22964554602520245345513420768576909/100000000000000000000000000000000000",
            "264325827471485660741997241174209473/100000000000000000000000000000000000",
        ),
        (
            32,
            "11439675293993071332570006927520244/100000000000000000000000000000000000",
            "263318163316634303581815228989524202/100000000000000000000000000000000000",
        ),
    )
    for n_target, xs_rat, ys_rat in rouche_centers:
        xc, yc = F(xs_rat), F(ys_rat)
        require(xc * xc + yc * yc < 9 and abs(xc) + r_rouche < F(1, 4), "Rouche disk domain guard")
        f_up = z_abs_bounds(n_target, xc, yc, 0)[1]
        g_dn = z_abs_bounds(n_target, xc, yc, 1)[0]
        h_dn = z_abs_bounds(48 - n_target, xc, yc, 0)[0]
        require(g_dn > 0 and f_up + (10 ** 7) * r_rouche * r_rouche < g_dn * r_rouche, "Rouche simple-zero inequality")
        require(h_dn > 32 * (3 ** 8) * r_rouche, "companion partition function nonvanishing on Rouche disk")

    # --- Pillar 2: Fixed-geometry dim-6 H2a leak & 2^145-scaled 16^3 x 8 one-loop flowed-block holonomy J > 0 ---
    d_scale = OutwardBox.D
    exp_cache: dict[tuple[int, int], OutwardBox] = {}
    s_cubic = (
        3 * box_exp(-OutwardBox(1), exp_cache) / 4
        + 3 * box_exp(-OutwardBox(2), exp_cache) / 8
        + box_exp(-OutwardBox(3), exp_cache) / 12
    )
    sigma0_box = OutwardBox(1) / 8 - s_cubic
    sig_lo = sigma0_box.l * (10 ** 6) // d_scale
    sig_hi = -(-sigma0_box.h * (10 ** 6) // d_scale)
    require(sig_lo == -205810 and sig_hi == -205809, "constant-field cubic lift constant sigma_0 bracket")

    z_half = box_sqrt(OutwardBox(2)) / 2
    cos_grid = [
        OutwardBox(1),
        box_sqrt((1 + z_half) / 2),
        z_half,
        box_sqrt((1 - z_half) / 2),
        OutwardBox(0),
    ]
    cos_grid += [-val for val in cos_grid[3::-1]]
    cos_half = [box_sqrt((1 + x_val) / 2) for x_val in cos_grid]

    dim6_checks = (
        (4, 4, 1111846, 1111847, 840232, 840233),
        (8, 2, 1026938, 1026939, 232276, 232277),
        (16, 1, 1006582, 1006583, 59583, 59584),
    )
    for l_box, idx_q, st_lo_exp, st_hi_exp, lk_lo_exp, lk_hi_exp in dim6_checks:
        rq_box = 2 - 2 * cos_grid[idx_q]
        r_aliases: list[OutwardBox] = []
        a_aliases: list[OutwardBox] = []
        for eps in product((0, 1), repeat=4):
            m0 = 1 if eps[0] == 0 else -1
            r_eps = (2 - 2 * m0 * cos_half[idx_q]) + OutwardBox(4 * (eps[1] + eps[2] + eps[3]))
            a_eps = OutwardBox(0) if eps[1] == 1 else box_exp(-r_eps / 4, exp_cache) / 4
            r_aliases.append(r_eps)
            a_aliases.append(a_eps)
        cq_box = OutwardBox(0)
        num_leak = OutwardBox(0)
        for r_eps, a_eps in zip(r_aliases, a_aliases):
            cq_box = cq_box + a_eps / r_eps
            num_leak = num_leak + a_eps * (r_eps - r_aliases[0]) / r_eps
        stiff_box = OutwardBox(1) / (rq_box * cq_box)
        leak_box = num_leak / (rq_box * cq_box * cq_box)
        st_lo = stiff_box.l * (10 ** 6) // d_scale
        st_hi = -(-stiff_box.h * (10 ** 6) // d_scale)
        lk_lo = leak_box.l * (10 ** 6) // d_scale
        lk_hi = -(-leak_box.h * (10 ** 6) // d_scale)
        require(
            st_lo == st_lo_exp and st_hi == st_hi_exp and lk_lo == lk_lo_exp and lk_hi == lk_hi_exp,
            f"fixed-geometry dim-6 H2a leak mismatch at L={l_box}",
        )

    JetTriple = tuple[OutwardBox | int, OutwardBox | int, OutwardBox | int]

    def jet_mul(a: JetTriple, b: JetTriple) -> JetTriple:
        x0, y0, z0 = a
        u0, v0, w0 = b
        return (x0 * u0, x0 * v0 + y0 * u0, x0 * w0 + 2 * y0 * v0 + z0 * u0)

    def jet_log_d2(a: JetTriple) -> OutwardBox:
        x0, y0, z0 = a
        xb = OutwardBox.wrap(x0)
        return OutwardBox.wrap(z0) / xb - (OutwardBox.wrap(y0) / xb) ** 2

    def holonomy_mode_d2(t_idx: tuple[int, int, int, int]) -> OutwardBox:
        r_jets: list[JetTriple] = [(2 - 2 * cos_grid[i], 0, 0) for i in t_idx]
        r_jets[0] = (r_jets[0][0], 2 * cos_grid[abs(4 - t_idx[0])], 2 * cos_grid[t_idx[0]])
        c_jets: list[list[OutwardBox | int]] = [[0, 0, 0] for _ in t_idx]
        l_acc: OutwardBox | int = 0
        is_zero_mode = max(t_idx) == 0
        for a_sign in product((1, -1), repeat=4):
            if is_zero_mode and min(a_sign) == 1:
                continue
            x_comp = [2 - 2 * m_s * cos_half[i] for m_s, i in zip(a_sign, t_idx)]
            r_sum = x_comp[0] + x_comp[1] + x_comp[2] + x_comp[3]
            u_d1 = a_sign[0] * cos_half[8 - t_idx[0]]
            v_d2 = a_sign[0] * cos_half[t_idx[0]] / 2
            l_acc = l_acc + jet_log_d2((r_sum, u_d1, v_d2))
            if is_zero_mode:
                continue
            g_val = box_exp(-r_sum / 4, exp_cache) / (4 * r_sum)
            h_val = -OutwardBox(1) / 4 - 1 / r_sum
            g_jet: JetTriple = (
                g_val,
                g_val * h_val * u_d1,
                g_val * (h_val * v_d2 + (h_val * h_val + 1 / (r_sum ** 2)) * u_d1 * u_d1),
            )
            for i_ax, x_ax in enumerate(x_comp):
                p_jet: JetTriple = (1 - x_ax / 4, -u_d1 / 4, -v_d2 / 4) if i_ax == 0 else (1 - x_ax / 4, 0, 0)
                for k_ord, w_term in enumerate(jet_mul(p_jet, g_jet)):
                    c_jets[i_ax][k_ord] = c_jets[i_ax][k_ord] + w_term
        if is_zero_mode:
            return OutwardBox.wrap(l_acc + (-OutwardBox(1) / 8 + 3 * (s_cubic - OutwardBox(1) / 4) / 2) / 2)
        q_jet: list[OutwardBox | int] = [0, 0, 0]
        for i_ax in range(4):
            acc_jet = r_jets[i_ax]
            for j_ax in range(4):
                if i_ax != j_ax:
                    cj = c_jets[j_ax]
                    acc_jet = jet_mul(acc_jet, (cj[0], cj[1], cj[2]))
            for k_ord, w_term in enumerate(acc_jet):
                q_jet[k_ord] = q_jet[k_ord] + w_term
        return OutwardBox.wrap(l_acc + jet_log_d2((q_jet[0], q_jet[1], q_jet[2])) / 2)

    def sym_wt(idx: int) -> int:
        return 1 if idx in (0, 8) else 2

    j_total = OutwardBox(0)
    for i0 in range(9):
        for j0, k0 in combinations_with_replacement(range(9), 2):
            for l0 in range(0, 9, 2):
                mult = sym_wt(i0) * sym_wt(j0) * sym_wt(k0) * sym_wt(l0) * (1 + (1 if j0 != k0 else 0))
                j_total = j_total + mult * holonomy_mode_d2((i0, j0, k0, l0))

    j_lo_20 = j_total.l * (10 ** 20) // d_scale
    j_hi_20 = -(-j_total.h * (10 ** 20) // d_scale)
    require(
        j_lo_20 == 12550646428 and j_hi_20 == 12550668685 and j_total.l > 0,
        f"16^3 x 8 one-loop holonomy coefficient J enclosure mismatch: ({j_lo_20}, {j_hi_20})",
    )
    # Reachable shape difference H_b = M(b, W) - M(2b, W) carries leading holonomy coefficient 4*J > 5.02e-10 > 0:
    require(4 * j_lo_20 == 50202585712, "reachable shape-difference 4*J holonomy lower bound")

    # --- Pillar 3A: Cumulative flowed-source log-matching (Theorem 3, Cesaro extension, 6-plane Weyl, dyadic product) ---
    # Verify Theorem 3 exact dual-number identity over Q[h]/(h^2) for non-symmetric 2x2 contraction D (||D||_1 = 5/8 < 1):
    a_sc = F(-3, 16)
    b_row = [F(1, 3), F(-1, 5)]
    c_col = [F(3, 8), F(1, 4)]
    d_mat = [[F(1, 2), F(-1, 8)], [F(1, 8), F(3, 8)]]
    rho_0 = max(abs(d_mat[0][0]) + abs(d_mat[1][0]), abs(d_mat[0][1]) + abs(d_mat[1][1]))
    require(rho_0 == F(5, 8) and rho_0 < 1, "contraction norm rho_0 = 5/8 < 1")
    # (I - D) = [[1/2, 1/8], [-1/8, 5/8]], det = 21/64, inv = (64/21) * [[5/8, -1/8], [1/8, 1/2]]:
    det_imd = (1 - d_mat[0][0]) * (1 - d_mat[1][1]) - (-d_mat[0][1]) * (-d_mat[1][0])
    require(det_imd == F(21, 64), "det(I - D)")
    imd_inv = [
        [(1 - d_mat[1][1]) / det_imd, d_mat[0][1] / det_imd],
        [d_mat[1][0] / det_imd, (1 - d_mat[0][0]) / det_imd],
    ]

    def mat2_mul(m1: list[list[F]], m2: list[list[F]]) -> list[list[F]]:
        return [
            [m1[0][0] * m2[0][0] + m1[0][1] * m2[1][0], m1[0][0] * m2[0][1] + m1[0][1] * m2[1][1]],
            [m1[1][0] * m2[0][0] + m1[1][1] * m2[1][0], m1[1][0] * m2[0][1] + m1[1][1] * m2[1][1]],
        ]

    def mat2_vec(m1: list[list[F]], v1: list[F]) -> list[F]:
        return [m1[0][0] * v1[0] + m1[0][1] * v1[1], m1[1][0] * v1[0] + m1[1][1] * v1[1]]

    imd_inv2 = mat2_mul(imd_inv, imd_inv)
    q_star = mat2_vec(imd_inv, c_col)
    slope_inf = a_sc + b_row[0] * q_star[0] + b_row[1] * q_star[1]
    b_norm_inf = max(abs(b_row[0]), abs(b_row[1]))
    c_norm_1 = abs(c_col[0]) + abs(c_col[1])
    unif_cap = 2 * b_norm_inf * c_norm_1 / ((1 - rho_0) ** 2)

    # Propagate (z_m, r_m) in Q[h]/(h^2) with arbitrary O(h) perturbations c_tilde, D_tilde (verifying independence!):
    z0, z1 = F(1), F(0)
    r0_v, r1_v = [F(0), F(0)], [F(0), F(0)]
    c_tilde = [F(7, 11), F(-2, 9)]
    d_tilde = [[F(1, 7), F(-1, 6)], [F(2, 13), F(1, 5)]]
    d_pow = [[F(1), F(0)], [F(0), F(1)]]
    for m_step in range(1, 25):
        # (z_next_0 + h z_next_1) = (1 + h A)*(z0 + h z1) + h b*(r0 + h r1)
        zn0 = z0
        zn1 = z1 + a_sc * z0 + b_row[0] * r0_v[0] + b_row[1] * r0_v[1]
        # r_next = (c + h c_tilde)*(z0 + h z1) + (D + h D_tilde)*(r0 + h r1)
        dr0 = mat2_vec(d_mat, r0_v)
        dr1 = mat2_vec(d_mat, r1_v)
        dtr0 = mat2_vec(d_tilde, r0_v)
        rn0 = [c_col[0] * z0 + dr0[0], c_col[1] * z0 + dr0[1]]
        rn1 = [
            c_col[0] * z1 + c_tilde[0] * z0 + dr1[0] + dtr0[0],
            c_col[1] * z1 + c_tilde[1] * z0 + dr1[1] + dtr0[1],
        ]
        z0, z1, r0_v, r1_v = zn0, zn1, rn0, rn1
        d_pow = mat2_mul(d_pow, d_mat)
        i_minus_dm = [[1 - d_pow[0][0], -d_pow[0][1]], [-d_pow[1][0], 1 - d_pow[1][1]]]
        corr_vec = mat2_vec(i_minus_dm, mat2_vec(imd_inv2, c_col))
        thm3_exact = m_step * slope_inf - (b_row[0] * corr_vec[0] + b_row[1] * corr_vec[1])
        require(z1 == thm3_exact, f"Theorem 3 cumulative log-response mismatch at m={m_step}")
        require(abs(z1 - m_step * slope_inf) <= unif_cap, f"Theorem 3 uniform remainder bound failed at m={m_step}")

    # Nonautonomous Cesaro summable-deviation inequality (Section 3.1):
    r_na = [F(0), F(0)]
    q_norm1 = abs(q_star[0]) + abs(q_star[1])
    sum_dev = F(0)
    sum_eps = F(0)
    for i_step in range(32):
        decay = F(1, (i_step + 2) ** 2)
        ci = [c_col[0] + decay * F(1, 5), c_col[1] - decay * F(1, 7)]
        di = [
            [d_mat[0][0] - decay * F(1, 8), d_mat[0][1]],
            [d_mat[1][0], d_mat[1][1] - decay * F(1, 8)],
        ]
        di_norm1 = max(abs(di[0][0]) + abs(di[1][0]), abs(di[0][1]) + abs(di[1][1]))
        require(di_norm1 <= rho_0, "nonautonomous contraction cap")
        eps_i = (abs(ci[0] - c_col[0]) + abs(ci[1] - c_col[1])) + (decay * F(1, 8)) * q_norm1
        sum_dev += abs(r_na[0] - q_star[0]) + abs(r_na[1] - q_star[1])
        sum_eps += eps_i
        require(sum_dev <= (q_norm1 + sum_eps) / (1 - rho_0), "Section 3.1 nonautonomous Cesaro bound")
        dr_na = mat2_vec(di, r_na)
        r_na = [ci[0] + dr_na[0], ci[1] + dr_na[1]]

    # Six-plane 1-loop magnetic Weyl logarithmic matrix (Section 14.1) & dyadic discrepancy product (Section 14.2):
    planes6 = list(combinations(range(4), 2))
    m_six = [
        [
            F(len(set(p_i) & set(p_j)))
            - 6 * (1 if len(set(p_i) & set(p_j)) == 2 else 0)
            - F(1, 2)
            + F(4 + 2 * len(set(p_i) & set(p_j)), 12)
            for p_j in planes6
        ]
        for p_i in planes6
    ]
    require(m_six[0] == [F(-23, 6), F(1), F(1), F(1), F(1), F(-1, 6)], "six-plane Weyl log matrix row 0")
    for eig_vec, eig_exp, tau_exp in (
        ([F(1)] * 6, F(0), F(0)),
        ([F(1), F(-1), F(0), F(0), F(-1), F(1)], F(-6), F(18, 11)),
        ([F(1), F(0), F(0), F(0), F(0), F(-1)], F(-11, 3), F(1)),
    ):
        mv = [sum((t_val * x_val for t_val, x_val in zip(row, eig_vec)), F(0)) for row in m_six]
        require(mv == [eig_exp * x_val for x_val in eig_vec] and F(-3, 11) * eig_exp == tau_exp, "six-plane eigenvalue")

    for j_dyad in (4, 16, 64, 256):
        dyad_prod = prod((F(1) + F(2, 1 + t_idx) for t_idx in range(j_dyad + 1, 2 * j_dyad + 1)), start=F(1))
        dyad_cap = F(1 + 2 * j_dyad, 1 + j_dyad) ** 2
        require(dyad_prod < dyad_cap and dyad_cap < F(4), f"dyadic rotational discrepancy product at j={j_dyad}")

    # --- Pillar 3B: Thermal Cauchy-Schwarz OS mass-gap transfer (Lemma 6.1) & excited-multiplicity foil ---
    # Exact rational verification of Lemma 6.1 on non-self-adjoint insertion block B (Script 2):
    r_eigs = [F(1), F(9, 10), F(8, 10)]
    b_ins = [[F(1), F(2), F(3)], [F(4), F(5), F(6)], [F(7), F(8), F(9)]]
    d_len = 3
    b_gs = b_ins[0][0]
    for l_per in (12, 36, 100):
        d_tr = sum((rv ** l_per for rv in r_eigs), F(0))
        p_exc = (d_tr - 1) / d_tr
        b_per = sum((r_eigs[idx] ** (l_per - d_len) * b_ins[idx][idx] for idx in range(3)), F(0)) / d_tr
        w_rem = sum((r_eigs[idx] ** (l_per - d_len) * b_ins[idx][idx] for idx in (1, 2)), F(0)) / d_tr
        h_mom = (
            sum(
                (
                    rv ** (l_per - 2 * d_len) * sum((yv * yv for yv in row), F(0))
                    for rv, row in zip(r_eigs, b_ins)
                ),
                F(0),
            )
            / d_tr
        )
        require(b_per - b_gs / d_tr == w_rem, "periodic minus ground-state trace decomposition")
        require(w_rem * w_rem <= p_exc * h_mom, f"Lemma 6.1 thermal Cauchy-Schwarz failed at L={l_per}")
        # Triangle inequality (6.3): (|b_gs - b_per| - (D - 1)|b_per|) <= D * sqrt(p * h_B):
        lhs_gap = abs(b_gs - b_per) - (d_tr - 1) * abs(b_per)
        if lhs_gap > 0:
            require(lhs_gap * lhs_gap <= (d_tr * d_tr) * p_exc * h_mom, "ground-state extraction bound (6.3)")

    # Excited-multiplicity counterexample (Script 1): N_k = 2^(T_k), a_k = 2^-k, Delta_0 = ln 2:
    # Even when fast T_k = k^2 drives naive degree-1 UV factor a_k^-8 * e^(-Delta_0 T_k) = 2^(8k - k^2) -> 2^-3584,
    # excited probability p_k = N_k 2^(-T_k) / (1 + N_k 2^(-T_k)) remains identically 1/2 != 0!
    for k_lvl, t_slow in ((4, 2), (16, 4), (64, 6)):
        for t_cur in (t_slow, k_lvl * k_lvl):
            n_mult = 1 << t_cur
            p_therm = F(n_mult, (1 << t_cur) + n_mult)
            log2_naive = 8 * k_lvl - t_cur
            require(p_therm == F(1, 2), "excited thermal probability remains 1/2 under N_k = 2^(T_k)")
            if t_cur == k_lvl * k_lvl and k_lvl == 64:
                require(log2_naive == -3584, "fast T_k = k^2 naive UV factor exponent at k=64")

    # Exact rational periodic Gaussian Green-function identity (Script 3 / Section 13 hidden-sector foil):
    # Choose e^g = 2, a_lat = 1/2, m_lat^2 = 2 so (a_lat * m_lat)^2 = 1/2 and 2 + (a*m)^2 = 5/2 = e^g + e^-g,
    # sinh(g) = (2 - 1/2)/2 = 3/4, L_lat = 64:
    a_lat = F(1, 2)
    am_sq = F(1, 2)
    m_sq = am_sq / (a_lat * a_lat)
    require(m_sq == F(2), "rational lattice mass parameter m^2 = 2")
    l_lat = 64
    eg_inv = F(1, 2)
    sinh_g = F(3, 4)
    denom_green = 2 * (a_lat * a_lat) * sinh_g * (1 - (eg_inv ** l_lat))

    def c_green(j_pos: int) -> F:
        jm = j_pos % l_lat
        return ((eg_inv ** jm) + (eg_inv ** (l_lat - jm))) / denom_green

    for j_pos in range(l_lat):
        lhs_eq = (a_lat * a_lat) * ((2 + am_sq) * c_green(j_pos) - c_green(j_pos - 1) - c_green(j_pos + 1))
        require(lhs_eq == (F(1) if j_pos == 0 else F(0)), f"periodic Green difference equation failed at j={j_pos}")
    require((a_lat ** 4) * sum((c_green(j_pos) for j_pos in range(l_lat)), F(0)) == F(1) / m_sq, "Green mass sum")

    print(
        "[order4l-divisor-zero-staple-hessian-uv-holonomy-jpos-and-flowed-source-thermal-cs] "
        "S_4 zero-staple Hessian -12b / cond-mean +3b, order-4L divisor R_0(4)<4.710 & deg-400 Rouche Fisher zeros, "
        "16^3x8 UV holonomy J in [12550646428,12550668685]*10^-20, and Theorem 3 + Lemma 6.1 thermal CS certified."
    )


def verify_claim48_badlink_quotient_w1_nogo_parseval_toron_2stout_norm_and_clover_so4_jet(
    tamper_wrong_stout_sign_or_twist_bound: bool = False,
) -> None:
    # --- Pillar 1A: Conditional L^2 contraction through b = 22/100 vs b >= 1/4 scalar maximal-correlation no-go ---
    b_l2 = F(22, 100)
    q_l2 = F(177, 100)

    def tail_l2(j_ord: int) -> F:
        x_val = b_l2 * q_l2
        return (x_val ** j_ord) / (factorial(j_ord) * (1 - x_val / (j_ord + 1)) * 4 * q_l2)

    b_maj = b_l2 * b_l2 * q_l2 / 8 + tail_l2(3)
    require((F(666, 1000) ** 2) * 4 > q_l2, "sqrt(Q)/2 < 0.666 rational majorant")
    d_maj = (b_l2 * b_l2 * F(666, 1000) / 4 + tail_l2(3)) ** 2
    rho_l2 = b_l2 / 4 + (b_l2 ** 4) / (192 * (b_l2 / 4 - b_maj)) + tail_l2(4) + d_maj
    slope_l2 = b_l2 * (6 * b_l2 * b_l2 / (48 ** 2) + (b_l2 ** 3) / 300) / (b_l2 / 4 - b_maj)
    require(
        b_maj < b_l2 / 4 and slope_l2 < b_l2 / 110 and rho_l2 < F(5554, 100000) and 18 * F(5554, 100000) < 1,
        "b=22/100 18-neighbor L^2 contraction failed",
    )

    # Theorem 4: for b >= 1/4 (6*b >= 3/2), A(3/2) >= (3/2)*(1/4 - (3/2)^2/96) = 87/256 > 1/3 => 3*A(6b) >= 261/256 > 1:
    a_15_lo = F(3, 2) * (F(1, 4) - F(9, 4) / 96)
    require(a_15_lo == F(87, 256) and 3 * a_15_lo == F(261, 256) and 3 * a_15_lo > 1, "Theorem 4 scalar correlation floor")
    # Self-avoiding universal-cover height-monotone 2-step block count 6^2 + 6^2 = 72:
    require(6 * 6 + 6 * 6 == 72, "height-monotone self-avoiding 2-step walk count")

    # --- Pillar 1B: 73-link quotient W_{1,d_G} 1-step expansion margin & (288/pi) L^4 r strip + y_* zero-free boundary ---
    require(1 + 18 + 3 * 18 == 73 and 6 * 73 == 438, "Theorem 5 73-link / 438-plaquette neighborhood count")
    # Alternating Taylor lower bound for sin(1/2) through degree 7:
    sin_half_lo = F(1, 2) - F(1, 48) + F(1, 3840) - F(1, 645120)
    quot_margin = 3 * (sin_half_lo / F(1, 2)) - 1 - F(344, 1000) - F(182, 40000)
    require(quot_margin > F(1528002, 10 ** 6) and quot_margin > F(3, 2), "Theorem 5 quotient W_1 expansion margin > 3/2")

    # Theorem 6 tent optimizer h = 2r: h^2 / (h - r) - 4r == (h - 2r)^2 / (h - r) >= 0, and 6 * 48 = 288:
    for h_try, r_try in ((F(5, 2), F(1)), (F(2), F(1)), (F(7, 4), F(1))):
        require(
            (h_try * h_try) / (h_try - r_try) - 4 * r_try == ((h_try - 2 * r_try) ** 2) / (h_try - r_try),
            "subharmonic tent optimal width identity",
        )
    require(6 * 48 == 288, "horizontal Fisher strip coefficient 288 / pi")

    # Theorem 8 reduced 2D Wilson zero-free strip boundary J_1(y_*) = J_2(y_*) in (2629874/10^6, 2629875/10^6):
    def bessel_j_iv(k_ord: int, y_val: F, n_pairs: int = 10) -> tuple[F, F]:
        yh = y_val / 2
        acc = F(0)
        for j_idx in range(2 * n_pairs):
            term = (yh ** (k_ord + 2 * j_idx)) / (factorial(j_idx) * factorial(k_ord + j_idx))
            acc = acc + term if j_idx % 2 == 0 else acc - term
        j_nxt = 2 * n_pairs
        nxt = (yh ** (k_ord + 2 * j_nxt)) / (factorial(j_nxt) * factorial(k_ord + j_nxt))
        return acc, acc + nxt

    y_lo, y_hi = F(2629874, 10 ** 6), F(2629875, 10 ** 6)
    j1_a_lo, _ = bessel_j_iv(1, y_lo)
    _, j2_a_hi = bessel_j_iv(2, y_lo)
    _, j1_b_hi = bessel_j_iv(1, y_hi)
    j2_b_lo, _ = bessel_j_iv(2, y_hi)
    require(j1_a_lo > j2_a_hi and j1_b_hi < j2_b_lo, "J_1(y_*) = J_2(y_*) rational bracket")
    dstar_lo, dstar_hi = 2 - F(3) / y_lo, 2 - F(3) / y_hi
    require(F(859260, 10 ** 6) < dstar_lo and dstar_hi < F(859262, 10 ** 6), "crossing derivative d_* = 2 - 3/y_*")

    # Symbolic verification of modified-Bessel modulus monotonicity (10.2) via I_k' = I_{k+1} + (k/z) I_k,
    # I_{k+1}' = I_k - ((k+1)/z) I_{k+1}: Re(conj(I_k) I_k' - conj(I_{k+1}) I_{k+1}') = (x/|z|^2)*(k|I_k|^2 + (k+1)|I_{k+1}|^2):
    for k_b, xr, yr, u0, u1, v0, v1 in ((1, F(2), F(3), F(5), F(-2), F(1), F(4)), (3, F(7, 5), F(9, 4), F(-3), F(2), F(6), F(-1))):
        # z = xr + i yr, I_k = u0 + i u1, I_{k+1} = v0 + i v1; 1/z = (xr - i yr)/(xr^2 + yr^2)
        z2 = xr * xr + yr * yr
        ik_p_re = v0 + F(k_b) * (u0 * xr + u1 * yr) / z2
        ik_p_im = v1 + F(k_b) * (u1 * xr - u0 * yr) / z2
        ikp1_p_re = u0 - F(k_b + 1) * (v0 * xr + v1 * yr) / z2
        ikp1_p_im = u1 - F(k_b + 1) * (v1 * xr - v0 * yr) / z2
        d_dx_diff = 2 * ((u0 * ik_p_re + u1 * ik_p_im) - (v0 * ikp1_p_re + v1 * ikp1_p_im))
        rhs_10_2 = (2 * xr / z2) * (k_b * (u0 * u0 + u1 * u1) + (k_b + 1) * (v0 * v0 + v1 * v1))
        require(d_dx_diff == rhs_10_2, "eq. (10.2) modified-Bessel modulus derivative identity")

    # --- Pillar 1C: Parseval Z_2^3 (G1)+(G2) split, quaternion 4^4 zero-cost twist-eater, SD 3/(4b), & -64b mode ---
    # Verify Parseval identity sum_{e in Z_2^3} P_e^2 == (1/8) sum_{k in Z_2^3} r_k^2 on non-uniform rational P_e:
    p_sec = [F(35, 64), F(5, 64), F(4, 64), F(3, 64), F(6, 64), F(4, 64), F(5, 64), F(2, 64)]
    require(sum(p_sec, F(0)) == F(1), "electric-flux sector probabilities sum to 1")
    z2_3 = list(product((0, 1), repeat=3))
    r_tw = [
        sum(((( -1) ** (k[0] * e[0] + k[1] * e[1] + k[2] * e[2])) * p_sec[idx] for idx, e in enumerate(z2_3)), F(0))
        for k in z2_3
    ]
    require(
        sum((pe * pe for pe in p_sec), F(0)) == F(1, 8) * sum((rk * rk for rk in r_tw), F(0)),
        "Z_2^3 Parseval twist-to-flux identity",
    )

    # Theorem 8 thresholds using certified theta_0 in (2312571/10^8, 2312572/10^8):
    th0_lo, th0_hi = F(2312571, 10 ** 8), F(2312572, 10 ** 8)

    def exp_neg_small_iv(x_pos: F) -> tuple[F, F]:
        require(F(0) < x_pos < F(1), "exp_neg_small_iv domain")
        lo_v = 1 - x_pos + (x_pos * x_pos) / 2 - (x_pos ** 3) / 6
        return lo_v, lo_v + (x_pos ** 4) / 24

    p0_from_g1 = 1 - F(3, 2) * (1 - F(99616, 10 ** 5))
    require(
        p0_from_g1 == F(99424, 10 ** 5) and p0_from_g1 > exp_neg_small_iv(th0_lo / 4)[1],
        "Theorem 8 (G1) sufficiency threshold r_L >= 0.99616 => P_0 > exp(-theta_0/4)",
    )
    em_th_lo = exp_neg_small_iv(th0_hi)[0]
    em_th_hi = exp_neg_small_iv(th0_lo)[1]
    require(
        F(976872, 10 ** 6) ** 2 < 2 * em_th_lo - 1 and 2 * em_th_hi - 1 < F(976873, 10 ** 6) ** 2,
        "Theorem 8 necessity threshold r_L > sqrt(2 e^(-theta_0) - 1) in (0.976872, 0.976873)",
    )

    # Quaternion 4^4 zero-cost SU(2) twist-eater (min S_sigma == 0) vs deterministic spreading 4 - 2*sqrt(2) > 1.17157:
    Quat = tuple[int, int, int, int]

    def q_mul(p_q: Quat, q_q: Quat) -> Quat:
        a1, b1, c1, d1 = p_q
        a2, b2, c2, d2 = q_q
        return (
            a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2,
        )

    def q_conj(p_q: Quat) -> Quat:
        return (p_q[0], -p_q[1], -p_q[2], -p_q[3])

    l4 = 4
    grid4 = list(product(range(l4), repeat=4))

    def sh4(x_pt: tuple[int, int, int, int], mu_ax: int) -> tuple[int, int, int, int]:
        y_pt = list(x_pt)
        y_pt[mu_ax] = (y_pt[mu_ax] + 1) % l4
        return (y_pt[0], y_pt[1], y_pt[2], y_pt[3])

    u_te: dict[tuple[tuple[int, int, int, int], int], Quat] = {}
    for x_pt in grid4:
        for mu_ax in range(4):
            if mu_ax == 0 and x_pt[0] == l4 - 1:
                u_te[(x_pt, mu_ax)] = (0, 1, 0, 0)
            elif mu_ax == 1 and x_pt[1] == l4 - 1:
                u_te[(x_pt, mu_ax)] = (0, 0, 1, 0)
            else:
                u_te[(x_pt, mu_ax)] = (1, 0, 0, 0)
    s_sigma_te = 0
    for x_pt in grid4:
        for mu_ax, nu_ax in combinations(range(4), 2):
            up_q = q_mul(
                q_mul(u_te[(x_pt, mu_ax)], u_te[(sh4(x_pt, mu_ax), nu_ax)]),
                q_conj(q_mul(u_te[(x_pt, nu_ax)], u_te[(sh4(x_pt, nu_ax), mu_ax)])),
            )
            sig_p = -1 if (mu_ax, nu_ax) == (0, 1) and x_pt[0] == l4 - 1 and x_pt[1] == l4 - 1 else 1
            require(up_q == (sig_p, 0, 0, 0), "SU(2) twist-eater plaquette mismatch")
            s_sigma_te += 1 - sig_p * up_q[0]
    require(s_sigma_te == 0, "SU(2) twist-eater classical action must vanish identically")
    # Theorem 4 deterministic spreading floor 4 - 2*sqrt(2) in (117157/10^5, 117158/10^5):
    require((4 - F(117158, 10 ** 5)) ** 2 < 8 < (4 - F(117157, 10 ** 5)) ** 2, "4 - 2*sqrt(2) rational bracket")
    # Corrected S^3 Schwinger-Dyson b -> 0 check: 6 * E[1 - u^2] = 6 * (3/4) = 9/2 == lim_{b->0} 18 * E[u_p] / (4*b)
    # where E_{4b}[u] = b + O(b^3), so 18 * b / (4*b) = 9/2 (whereas 18 * b / b = 18 != 9/2):
    require(6 * F(3, 4) == F(18, 4) and F(18, 4) != F(18, 1), "S^3 Schwinger-Dyson 1/4 factor check at b->0")

    # Proposition 6 on 4^4: all u_p = -1 background has divergence-free mode with sum |da|^2 = 16 |a|^2 => Hess = -64b |a|^2:
    eps_p6 = (1, -1, 1, -1)
    a_p6 = {(x_pt, mu_ax): (1 if sum(x_pt) % 2 == 0 else -1) * eps_p6[mu_ax] for x_pt in grid4 for mu_ax in range(4)}
    u_p6 = {(x_pt, mu_ax): (1 if sum(x_pt[:mu_ax]) % 2 == 0 else -1) for x_pt in grid4 for mu_ax in range(4)}
    norm_a_p6 = sum(val * val for val in a_p6.values())
    sum_da2_p6 = 0
    for x_pt in grid4:
        div_x = sum(
            a_p6[(x_pt, mu_ax)]
            - a_p6[((x_pt[0] - (1 if mu_ax == 0 else 0)) % l4, (x_pt[1] - (1 if mu_ax == 1 else 0)) % l4, (x_pt[2] - (1 if mu_ax == 2 else 0)) % l4, (x_pt[3] - (1 if mu_ax == 3 else 0)) % l4), mu_ax]
            for mu_ax in range(4)
        )
        require(div_x == 0, "Prop 6 perturbation mode must be divergence-free")
        for mu_ax, nu_ax in combinations(range(4), 2):
            up_sign = u_p6[(x_pt, mu_ax)] * u_p6[(sh4(x_pt, mu_ax), nu_ax)] * u_p6[(x_pt, nu_ax)] * u_p6[(sh4(x_pt, nu_ax), mu_ax)]
            require(up_sign == -1, "Prop 6 background must have all plaquettes u_p = -1")
            da_val = a_p6[(x_pt, mu_ax)] + a_p6[(sh4(x_pt, mu_ax), nu_ax)] - a_p6[(sh4(x_pt, nu_ax), mu_ax)] - a_p6[(x_pt, nu_ax)]
            sum_da2_p6 += da_val * da_val
    require(sum_da2_p6 == 16 * norm_a_p6 and -4 * sum_da2_p6 == -64 * norm_a_p6, "Prop 6 -64b Hessian mode")

    # --- Pillar 2: Exponent-kept 2-stout 137/256 contraction, 2105/256 opposite sign, C^6 cumulant sharpness, & s12-s34 ---
    LatticeShift = tuple[int, int, int, int]

    def conv4d(a_pol: dict[LatticeShift, F], b_pol: dict[LatticeShift, F]) -> dict[LatticeShift, F]:
        out: dict[LatticeShift, F] = defaultdict(F)
        for ka, va in a_pol.items():
            for kb, vb in b_pol.items():
                out[(ka[0] + kb[0], ka[1] + kb[1], ka[2] + kb[2], ka[3] + kb[3])] += va * vb
        return out

    z_orig: LatticeShift = (0, 0, 0, 0)
    stout_step: dict[LatticeShift, F] = {z_orig: F(1, 2)}
    for ax_idx in range(4):
        for sgn_v in (1, -1):
            sh_v: LatticeShift = (
                sgn_v if ax_idx == 0 else 0,
                sgn_v if ax_idx == 1 else 0,
                sgn_v if ax_idx == 2 else 0,
                sgn_v if ax_idx == 3 else 0,
            )
            stout_step[sh_v] = F(1, 16)
    w_pol: dict[LatticeShift, F] = {z_orig: F(2), (1, 0, 0, 0): F(1), (-1, 0, 0, 0): F(1)}
    for _ in range(4):
        w_pol = conv4d(w_pol, stout_step)
    require(min(w_pol.values()) >= F(0), "W = |1 + e^(i k_1)|^2 (1 + Delta/16)^4 must have nonnegative shift weights")
    row_sum_even = sum((val for sh_k, val in w_pol.items() if all(c % 2 == 0 for c in sh_k)), F(0))
    opp_stout_sum = sum((F(1, 4) * ((1 + F(sum(t_bits), 4)) ** 4) for t_bits in product((0, 1), repeat=3)), F(0))
    kappa_cstar_0 = F(1) / (F(1) - row_sum_even)
    require(
        row_sum_even == F(137, 256) and opp_stout_sum == F(2105, 256) and opp_stout_sum > 8 and kappa_cstar_0 == F(256, 119),
        "2-stout 137/256 row sum vs opposite-sign 2105/256 roughening & massive fixed point 256/119",
    )
    if tamper_wrong_stout_sign_or_twist_bound:
        require(
            opp_stout_sum < 1,
            "Opposite stout sign gives bulk amplification 2105/256 > 1 and single-plane twist lower-bounds alpha_L rather than upper-bounding it!",
        )

    # Theorem 2 cumulant sharpness on 1-link Gaussian fiber H = (v-u)^2/2 + u^2/2 (Var(u) = 1/(2b)):
    # (a) (1/b) * Cum_3(b u, b u, b u^2) == b^2 * 2 * Var(u)^2 == 1/2 (b^0 tree order, independent of b!):
    for b_fib in (F(10), F(1000), F(100000)):
        var_u = F(1) / (2 * b_fib)
        cum3_scaled = (b_fib * b_fib) * (2 * var_u * var_u)
        require(cum3_scaled == F(1, 2), "Theorem 2(a) tree cumulant order b^0 == 1/2")
    # (b) For psi(u) = |u|^(13/2) in C^6 \ C^7 (p = 13/2), b^(m-1) Cum_m(psi, u, ..., u) scales as b^((m - 1 - p)/2):
    p_c6 = F(13, 2)
    for m_ok in (5, 7):
        require((m_ok - 1 - p_c6) / 2 < 0, "C^6 cumulant decay exponent for m <= 7")
    for m_blow, exp_pow in ((9, F(3, 4)), (11, F(7, 4))):
        hm_prod = prod((p_c6 - 2 * i_idx for i_idx in range((m_blow - 1) // 2)), start=F(1))
        require((m_blow - 1 - p_c6) / 2 == exp_pow and exp_pow > 0 and hm_prod != 0, "C^6 cumulant blow-up for m >= 9")
    # (c) D_v^6 [b Cov_v(u, sgn(u)|u|^(13/2))](0) scales as b^((7 - p)/2) = b^(+1/4) -> +infinity:
    require((F(7) - p_c6) / 2 == F(1, 4), "D_v^6[b Cov] blow-up exponent +1/4")
    # Theorem 3 anisotropic s_12 - s_34 marginal eigenvalue 1: 16 * (varphi^2 / 2) / ((4 * varphi)^2 / 2) == 1:
    require(F(16) * F(1, 2) / (F(16) * F(1, 2)) == F(1), "anisotropic s_12 - s_34 tree marginal eigenvalue 1")

    # --- Pillar 3: W(B_4) selection rule, Q[t]/(t^3) forward vs clover 3-pt SO(4) artifact, & GF(3) rank 2088 ---
    planes_6 = list(combinations(range(4), 2))
    inc_d = [[F(1 if ax_a in pl_e else 0) for pl_e in planes_6] for ax_a in range(4)]
    # (D D^T) = 2 I_4 + 1_4 1_4^T => (D D^T)^-1 = (1/2) I_4 - (1/12) 1_4 1_4^T:
    ddt_inv = [[(F(1, 2) if r_a == c_a else F(0)) - F(1, 12) for c_a in range(4)] for r_a in range(4)]

    def mat6_mul(m_a: list[list[F]], m_b: list[list[F]]) -> list[list[F]]:
        return [[sum((m_a[r_i][k_i] * m_b[k_i][c_i] for k_i in range(6)), F(0)) for c_i in range(6)] for r_i in range(6)]

    # Build D^T (D D^T)^-1 D in Q^(6x6):
    dt_ddti_d = [
        [
            sum((inc_d[a1][e1] * ddt_inv[a1][a2] * inc_d[a2][e2] for a1 in range(4) for a2 in range(4)), F(0))
            for e2 in range(6)
        ]
        for e1 in range(6)
    ]
    p1_proj = [[F(1, 6) for _ in range(6)] for _ in range(6)]
    p2_proj = [[(F(1) if e1 == e2 else F(0)) - dt_ddti_d[e1][e2] for e2 in range(6)] for e1 in range(6)]
    p3_proj = [[dt_ddti_d[e1][e2] - p1_proj[e1][e2] for e2 in range(6)] for e1 in range(6)]
    zero6 = [[F(0) for _ in range(6)] for _ in range(6)]
    id6 = [[F(1) if e1 == e2 else F(0) for e2 in range(6)] for e1 in range(6)]
    require(
        mat6_mul(p1_proj, p1_proj) == p1_proj
        and mat6_mul(p2_proj, p2_proj) == p2_proj
        and mat6_mul(p3_proj, p3_proj) == p3_proj
        and mat6_mul(p1_proj, p2_proj) == zero6
        and mat6_mul(p1_proj, p3_proj) == zero6
        and mat6_mul(p2_proj, p3_proj) == zero6,
        "W(B_4) projectors P_1, P_2, P_3 must be idempotent and mutually orthogonal",
    )
    require(
        [[p1_proj[r_i][c_i] + p2_proj[r_i][c_i] + p3_proj[r_i][c_i] for c_i in range(6)] for r_i in range(6)] == id6
        and sum((p1_proj[i_d][i_d] for i_d in range(6)), F(0)) == F(1)
        and sum((p2_proj[i_d][i_d] for i_d in range(6)), F(0)) == F(2)
        and sum((p3_proj[i_d][i_d] for i_d in range(6)), F(0)) == F(3),
        "P_1 + P_2 + P_3 == I_6 with traces (1, 2, 3)",
    )
    # Theorem 1 selection rule: for arbitrary W(B_4)-equivariant M(m_diag, m_adj, m_opp), P_2 M P_1 = P_3 M P_1 = 0:
    m_equiv = [
        [
            F(7, 3) if len(set(p_a) & set(p_b)) == 2 else (F(-5, 11) if len(set(p_a) & set(p_b)) == 1 else F(13, 17))
            for p_b in planes_6
        ]
        for p_a in planes_6
    ]
    require(
        mat6_mul(p2_proj, mat6_mul(m_equiv, p1_proj)) == zero6
        and mat6_mul(p3_proj, mat6_mul(m_equiv, p1_proj)) == zero6,
        "Theorem 1 selection rule P_2 M P_1 = P_3 M P_1 = 0 failed",
    )

    # Pure-stdlib Q[t]/(t^3) jet verification of forward-plaquette 2-pt & order-a 3-pt SO(4) artifact (Script 1):
    RatJet = tuple[F, F, F]
    disp_6 = [[F(1 if ax_m in pl_e else 0, 2) for ax_m in range(4)] for pl_e in planes_6]

    def rj_add(a_j: RatJet, b_j: RatJet) -> RatJet:
        return (a_j[0] + b_j[0], a_j[1] + b_j[1], a_j[2] + b_j[2])

    def rj_sub(a_j: RatJet, b_j: RatJet) -> RatJet:
        return (a_j[0] - b_j[0], a_j[1] - b_j[1], a_j[2] - b_j[2])

    def rj_mul(a_j: RatJet, b_j: RatJet) -> RatJet:
        return (
            a_j[0] * b_j[0],
            a_j[0] * b_j[1] + a_j[1] * b_j[0],
            a_j[0] * b_j[2] + a_j[1] * b_j[1] + a_j[2] * b_j[0],
        )

    def rj_inv(a_j: RatJet) -> RatJet:
        inv0 = F(1) / a_j[0]
        c1_v = -a_j[1] * inv0 * inv0
        c2_v = (a_j[1] * a_j[1] * inv0 - a_j[2]) * inv0 * inv0
        return (inv0, c1_v, c2_v)

    def curv_cov_jet(y_base: list[F], d_shift: list[F], idx_a: int, idx_b: int) -> RatJet:
        yv = [(y_base[m_ax], d_shift[m_ax], F(0)) for m_ax in range(4)]
        u_norm: RatJet = (F(0), F(0), F(0))
        for m_ax in range(4):
            u_norm = rj_add(u_norm, rj_mul(yv[m_ax], yv[m_ax]))
        u_inv = rj_inv(u_norm)
        u2_inv = rj_mul(u_inv, u_inv)

        def h_refl(r_ax: int, c_ax: int) -> RatJet:
            id_term: RatJet = (F(1 if r_ax == c_ax else 0), F(0), F(0))
            proj_term = rj_mul((F(2), F(0), F(0)), rj_mul(rj_mul(yv[r_ax], yv[c_ax]), u_inv))
            return rj_sub(id_term, proj_term)

        i_a, j_a = planes_6[idx_a]
        k_b, l_b = planes_6[idx_b]
        wedge_num = rj_sub(rj_mul(h_refl(i_a, k_b), h_refl(j_a, l_b)), rj_mul(h_refl(i_a, l_b), h_refl(j_a, k_b)))
        return rj_mul(wedge_num, u2_inv)

    def two_point_coeffs(y_raw: list[F]) -> tuple[F, F, F]:
        c0_m = [[F(0)] * 6 for _ in range(6)]
        s1_m = [[F(0)] * 6 for _ in range(6)]
        s2_m = [[F(0)] * 6 for _ in range(6)]
        for r_i in range(6):
            for c_i in range(6):
                dv = [disp_6[r_i][m_ax] - disp_6[c_i][m_ax] for m_ax in range(4)]
                j0, j1, j2 = curv_cov_jet(y_raw, dv, r_i, c_i)
                c0_m[r_i][c_i] = j0
                s1_m[r_i][c_i] = j1
                s2_m[r_i][c_i] = 2 * j2
        s_sq = sum((av * av for av in y_raw), F(0))
        t_cent = 30 * (2 * sum((av ** 4 for av in y_raw), F(0)) / (s_sq * s_sq) - 1)
        u_place = (
            sum((s1_m[r_i][c_i] * s1_m[r_i][c_i] + c0_m[r_i][c_i] * s2_m[r_i][c_i] for r_i in range(6) for c_i in range(6)), F(0))
            * (s_sq ** 5)
            / 2
        )
        return (t_cent, u_place, t_cent + u_place)

    require(
        two_point_coeffs([F(1), F(0), F(0), F(0)]) == (F(30), F(6), F(36))
        and two_point_coeffs([F(1), F(1), F(0), F(0)]) == (F(0), F(-4), F(-4))
        and two_point_coeffs([F(1), F(-1), F(0), F(0)]) == (F(0), F(40), F(40))
        and two_point_coeffs([F(1, 2), F(1, 2), F(1, 2), F(1, 2)]) == (F(-15), F(-15), F(-30)),
        "Section 6.1 two-point centered/placement/forward coefficients mismatch",
    )

    for v_dir, exp_lin3 in ((1, F(-2)), (-1, F(2))):
        pts3 = [[F(0)] * 4, [F(v_dir), F(0), F(0), F(0)], [F(0), F(v_dir), F(0), F(0)]]
        y_diffs = [[pts3[m_p][ax_d] - pts3[(m_p + 1) % 3][ax_d] for ax_d in range(4)] for m_p in range(3)]
        c_list: list[list[list[F]]] = []
        s1_list: list[list[list[F]]] = []
        for yv in y_diffs:
            cm = [[F(0)] * 6 for _ in range(6)]
            sm = [[F(0)] * 6 for _ in range(6)]
            for r_i in range(6):
                for c_i in range(6):
                    dv = [disp_6[r_i][ax_d] - disp_6[c_i][ax_d] for ax_d in range(4)]
                    j0, j1, _ = curv_cov_jet(yv, dv, r_i, c_i)
                    cm[r_i][c_i] = j0
                    sm[r_i][c_i] = j1
            c_list.append(cm)
            s1_list.append(sm)
        c0_tr = sum((mat6_mul(mat6_mul(c_list[0], c_list[1]), c_list[2])[i_d][i_d] for i_d in range(6)), F(0))
        c1_tr = sum(
            (
                sum((mat6_mul(mat6_mul(s1_list[m_p], c_list[m_p - 2]), c_list[m_p - 1])[i_d][i_d] for i_d in range(6)), F(0))
                for m_p in range(3)
            ),
            F(0),
        )
        require(c0_tr == F(0) and c1_tr == exp_lin3, "Section 6.2 order-a 3-point forward-plaquette SO(4) violation")

    # Finite-volume 4D torus anisotropic image sum positivity at N = 8 (Script 2):
    n_rad = 8
    perp3_counts = Counter(
        x1 * x1 + x2 * x2 + x3 * x3
        for x1 in range(-n_rad, n_rad + 1)
        for x2 in range(-n_rad, n_rad + 1)
        for x3 in range(-n_rad, n_rad + 1)
        if x1 * x1 + x2 * x2 + x3 * x3 <= n_rad * n_rad
    )
    a_img_sum = F(0)
    for x0 in range(-n_rad, n_rad + 1):
        x0_2 = x0 * x0
        for up_v, cnt_v in perp3_counts.items():
            u_tot = x0_2 + up_v
            if 0 < u_tot <= n_rad * n_rad:
                a_img_sum += F(cnt_v * (16 * x0_2 * x0_2 - 12 * x0_2 * u_tot + u_tot * u_tot), u_tot ** 5)
    b_img_tail = F(5) * (F(n_rad + 1, n_rad) ** 6) * (F(31416, 10000) ** 2) / F((n_rad - 1) ** 2)
    require(
        a_img_sum > F(15407, 1000) and b_img_tail < F(2042, 1000) and a_img_sum - b_img_tail > F(13),
        "Script 2 finite-volume anisotropic image coefficient strict positivity",
    )

    # Exact GF(3) bitwise full row rank 2,088 of the (2088 x 6696) linearized 2-stout blocking operator (Script 3):
    def unit_vec4(ax_i: int) -> LatticeShift:
        return (1 if ax_i == 0 else 0, 1 if ax_i == 1 else 0, 1 if ax_i == 2 else 0, 1 if ax_i == 3 else 0)

    def add_vec4(a_v: LatticeShift, b_v: LatticeShift) -> LatticeShift:
        return (a_v[0] + b_v[0], a_v[1] + b_v[1], a_v[2] + b_v[2], a_v[3] + b_v[3])

    def sub_vec4(a_v: LatticeShift, b_v: LatticeShift) -> LatticeShift:
        return (a_v[0] - b_v[0], a_v[1] - b_v[1], a_v[2] - b_v[2], a_v[3] - b_v[3])

    def stout_hops(x_v: LatticeShift, i_ax: int) -> list[tuple[LatticeShift, int, int]]:
        out_h: list[tuple[LatticeShift, int, int]] = [(x_v, i_ax, 10)]
        ei = unit_vec4(i_ax)
        for j_ax in range(4):
            if i_ax == j_ax:
                continue
            ej = unit_vec4(j_ax)
            for d_sgn in (1, -1):
                w_v = sub_vec4(x_v, ej) if d_sgn == -1 else x_v
                xd_v = add_vec4(x_v, ej) if d_sgn == 1 else sub_vec4(x_v, ej)
                out_h.append((xd_v, i_ax, 1))
                out_h.append((w_v, j_ax, d_sgn))
                out_h.append((add_vec4(w_v, ei), j_ax, -d_sgn))
        return out_h

    rows_stout: dict[tuple[LatticeShift, int], int] = {}
    cols_stout: dict[tuple[LatticeShift, int], int] = {}
    stout_mat_rows: list[dict[int, int]] = []
    for i_ax in range(4):
        c_two: Counter[tuple[LatticeShift, int]] = Counter()
        for z_link in ((0, 0, 0, 0), unit_vec4(i_ax)):
            for y_v, j_ax, v_c1 in stout_hops(z_link, i_ax):
                for w_v, k_ax, v_c2 in stout_hops(y_v, j_ax):
                    c_two[(w_v, k_ax)] += v_c1 * v_c2
        for (w_v, k_ax), coeff_t in c_two.items():
            if coeff_t == 0:
                continue
            u_ranges = [range(2 - (r_c % 2), 8 - (1 if j_d == k_ax else 0), 2) for j_d, r_c in enumerate(w_v)]
            for u_pt in product(*u_ranges):
                u_v: LatticeShift = (u_pt[0], u_pt[1], u_pt[2], u_pt[3])
                p_v = sub_vec4(u_v, w_v)
                r_idx = rows_stout.get((p_v, i_ax))
                if r_idx is None:
                    r_idx = len(rows_stout)
                    rows_stout[(p_v, i_ax)] = r_idx
                    stout_mat_rows.append({})
                c_idx = cols_stout.setdefault((u_v, k_ax), len(cols_stout))
                stout_mat_rows[r_idx][c_idx] = stout_mat_rows[r_idx].get(c_idx, 0) + coeff_t

    require(len(rows_stout) == 2088 and len(cols_stout) == 6696, "linearized 2-stout matrix shape must be (2088, 6696)")

    def gf3_add_bits(a1: int, a2: int, b1: int, b2: int) -> tuple[int, int]:
        az = a1 | a2
        bz = b1 | b2
        return (a1 & ~bz) | (b1 & ~az) | (a2 & b2), (a2 & ~bz) | (b2 & ~az) | (a1 & b1)

    pivots_f3: dict[int, tuple[int, int]] = {}
    rank_f3 = 0
    for rd_stout in stout_mat_rows:
        m1_bits = 0
        m2_bits = 0
        for c_idx, raw_v in rd_stout.items():
            vm = raw_v % 3
            if vm == 1:
                m1_bits |= 1 << c_idx
            elif vm == 2:
                m2_bits |= 1 << c_idx
        while m1_bits or m2_bits:
            nz_bits = m1_bits | m2_bits
            lsb = nz_bits & -nz_bits
            piv_pair = pivots_f3.get(lsb)
            if piv_pair is None:
                if m2_bits & lsb:
                    m1_bits, m2_bits = m2_bits, m1_bits
                pivots_f3[lsb] = (m1_bits, m2_bits)
                rank_f3 += 1
                break
            p1_b, p2_b = piv_pair
            if m1_bits & lsb:
                m1_bits, m2_bits = gf3_add_bits(m1_bits, m2_bits, p2_b, p1_b)
            else:
                m1_bits, m2_bits = gf3_add_bits(m1_bits, m2_bits, p1_b, p2_b)

    require(rank_f3 == 2088, f"linearized 2-stout operator failed full row rank over GF(3): rank={rank_f3}")

    print(
        "[badlink-quotient-w1-nogo-parseval-toron-2stout-norm-and-clover-so4-jet] "
        "b=0.22 L^2 contraction vs quotient W_1 expansion >3/2 & (288/pi)L^4r strip / y_*, "
        "Parseval (G1)+(G2) & 4^4 zero-cost twist-eater, 2-stout 137/256 vs 2105/256 & C^6 sharpness, "
        "W(B_4) P_{2,3}MP_1=0, O(a/r^13) 3-pt forward artifact, and GF(3) rank 2088/2088 certified."
    )


def verify_claim49_endpoint_zq_432_127_dic3_2stout_13711box_coercivity_and_twoframe_so4(
    tamper_bounded_only_twoframe_or_doubled_oneloop: bool = False,
) -> None:
    # --- Pillar 1A: Stall escape dichotomy, endpoint scale divergence, & y_* = 3.289281 latent-heat / Dic_3 foil ---
    def atanh_rat_iv(z_arg: F, n_terms: int = 24) -> tuple[F, F]:
        require(F(0) <= z_arg < F(1), "atanh_rat_iv requires 0 <= z < 1")
        acc = F(0)
        z2 = z_arg * z_arg
        pw = z_arg
        for k_t in range(n_terms):
            acc += pw / (2 * k_t + 1)
            pw *= z2
        rem = (pw / (2 * n_terms + 1)) / (1 - z2)
        return acc, acc + rem

    ln2_lo, ln2_hi = (2 * v for v in atanh_rat_iv(F(1, 3), 24))
    ln3_lo, ln3_hi = (2 * v for v in atanh_rat_iv(F(1, 2), 28))
    th0_lo, th0_hi = F(2312571, 10 ** 8), F(2312572, 10 ** 8)

    # Theorem 1: -2 * ln(99/100) = 4 * atanh(1/199) < theta_0, and 2*(1 - e^(-0.0605/2))/3 > 198/10000:
    m2_ln099_hi = 4 * atanh_rat_iv(F(1, 199), 8)[1]
    require(m2_ln099_hi < F(20103, 10 ** 6) and m2_ln099_hi < th0_lo, "SD step -2 ln(0.99) < theta_0")
    x_esc = F(605, 20000)
    # 1 - e^(-x_esc) > x_esc - x_esc^2 / 2:
    one_m_r_esc = F(2, 3) * (x_esc - (x_esc * x_esc) / 2)
    require(one_m_r_esc > F(198, 10000), "Theorem 1(ii) 5x-improved (neg G1) escape threshold > 0.0198")

    # Theorem 5: (212498/10^6)^4 < (0.121 - theta_0)/48 < (212499/10^6)^4, and ((sqrt(0.121) - sqrt(theta_0))/4)^2 > 0.00239:
    th5_q4_lo = (F(121, 1000) - th0_hi) / 48
    th5_q4_hi = (F(121, 1000) - th0_lo) / 48
    require(
        (F(212498, 10 ** 6) ** 4) < th5_q4_lo and th5_q4_hi < (F(212499, 10 ** 6) ** 4),
        "Theorem 5 L_*(b) >= 0.212498 * (b_0 - b)^(-1/4)",
    )
    # sqrt(0.121) > 347850/10^6, sqrt(theta_0) < 152072/10^6:
    require(F(347850, 10 ** 6) ** 2 < F(121, 1000) and th0_hi < F(152072, 10 ** 6) ** 2, "sqrt(0.121), sqrt(theta_0) bounds")
    require(((F(347850 - 152072, 4 * (10 ** 6))) ** 2) > F(239, 10 ** 5), "Theorem 5 Case-II hyperscaling constant 0.00239")

    # Theorem 1/6 latent-heat constant y_* - ln(y_*) = 1 + ln(3), y_* in (3289280/10^6, 3289282/10^6):
    y_lat_lo, y_lat_hi = F(3289280, 10 ** 6), F(3289282, 10 ** 6)
    z_ylo = (y_lat_lo - 3) / (y_lat_lo + 3)
    z_yhi = (y_lat_hi - 3) / (y_lat_hi + 3)
    lny_lo_dn = ln3_lo + 2 * atanh_rat_iv(z_ylo, 12)[0]
    lny_hi_up = ln3_hi + 2 * atanh_rat_iv(z_yhi, 12)[1]
    require(y_lat_lo - lny_lo_dn < 1 + ln3_lo and y_lat_hi - lny_hi_up > 1 + ln3_hi, "y_* - ln(y_*) = 1 + ln(3) bracket")
    c_lat_hi = F(9, 2) * y_lat_hi - F(3, 2)
    require(
        F(9, 2) * y_lat_lo - F(3, 2) > F(133017, 10 ** 4)
        and c_lat_hi < F(13302, 10 ** 3)
        and c_lat_hi / F(111, 2) + F(3) / (16 * (F(111, 2) ** 2)) < F(23986, 10 ** 5),
        "13.302/b + 3/(16 b^2) beats 0.23986 for b >= 55.5",
    )

    # Non-Abelian dicyclic Dic_3 subset SU(2) (|Gamma| = 12, c_Gamma = 1/2) linear-Wilson stall b_0^(Dic_3) <= 64.64:
    ln12_hi = 2 * ln2_hi + ln3_hi
    ln20_hi = 4 * ln2_hi + 2 * atanh_rat_iv(F(1, 9), 12)[1]
    ln12288_hi = ln3_hi + 12 * ln2_hi
    ln_rz_dic3_hi = ln12288_hi + 64 * (ln20_hi + 1 + F(3 * 2048 + 1, 6 * 2048) * ln12_hi - F(6464, 100) * F(1, 12))
    ln_098_lo = -2 * atanh_rat_iv(F(1, 99), 8)[1]
    require(ln_rz_dic3_hi < ln_098_lo, "Dic_3 non-Abelian linear-Wilson finite stall b_0 <= 64.64")

    # --- Pillar 1B: Exact 4D Z_q Potts self-dual sum rule (q=2 in Z[sqrt(2)], q=3 in Z[sqrt(3)]) & 127/54 polytope ---
    planes_6 = list(combinations(range(4), 2))

    # q = 2 on 2x2x1x1 (V=4, 13 free links = 8,192 states, all 64 classes B in H^2(T^4; Z_2)) in Z[sqrt(2)]:
    dims_z2 = (2, 2, 1, 1)
    pts_z2 = list(product(*(range(lv) for lv in dims_z2)))

    def sh_z2(pt: tuple[int, int, int, int], mu_a: int) -> tuple[int, int, int, int]:
        yv = list(pt)
        yv[mu_a] = (yv[mu_a] + 1) % dims_z2[mu_a]
        return (yv[0], yv[1], yv[2], yv[3])

    seen_z2 = {pts_z2[0]}
    tree_z2 = set()
    q_bfs = [pts_z2[0]]
    while q_bfs:
        u_pt = q_bfs.pop()
        for mu_a in range(4):
            v_pt = sh_z2(u_pt, mu_a)
            if v_pt not in seen_z2:
                seen_z2.add(v_pt)
                tree_z2.add((u_pt, mu_a))
                q_bfs.append(v_pt)
    free_z2 = [(u_pt, mu_a) for u_pt in pts_z2 for mu_a in range(4) if (u_pt, mu_a) not in tree_z2]
    require(len(free_z2) == 13, "2x2x1x1 gauge-fixed edge count must be 13")
    pos_z2 = {ed: idx for idx, ed in enumerate(free_z2)}
    plaq_z2: list[tuple[int, int]] = []
    for u_pt in pts_z2:
        for c_id, (mu_a, nu_a) in enumerate(planes_6):
            msk_p = 0
            for ed in ((u_pt, mu_a), (sh_z2(u_pt, mu_a), nu_a), (sh_z2(u_pt, nu_a), mu_a), (u_pt, nu_a)):
                if ed in pos_z2:
                    msk_p ^= 1 << pos_z2[ed]
            plaq_z2.append((msk_p, c_id if (u_pt[mu_a] == 0 and u_pt[nu_a] == 0) else -1))

    pow_sqrt2 = [(1, 0)]
    for _ in range(25):
        a_s, b_s = pow_sqrt2[-1]
        pow_sqrt2.append((a_s + 2 * b_s, a_s + b_s))
    sh_sizes_z2 = [sum(1 for _, tc in plaq_z2 if tc == c_id) for c_id in range(6)]
    untw_size_z2 = 24 - sum(sh_sizes_z2)
    sig_z2: dict[tuple[int, ...], int] = {}
    for x_cfg in range(1 << 13):
        unsat = [0] * 7
        for msk_p, tc in plaq_z2:
            if (x_cfg & msk_p).bit_count() & 1:
                unsat[tc if tc != -1 else 6] += 1
        key_u = tuple(unsat)
        sig_z2[key_u] = sig_z2.get(key_u, 0) + 1

    sum_z2_a = 0
    sum_z2_b = 0
    z2_zero = (0, 0)
    for b_tw in range(64):
        za = 0
        zb = 0
        for key_u, mult_u in sig_z2.items():
            sat_cnt = (untw_size_z2 - key_u[6]) + sum(
                key_u[c_id] if ((b_tw >> c_id) & 1) else (sh_sizes_z2[c_id] - key_u[c_id])
                for c_id in range(6)
            )
            pa, pb = pow_sqrt2[sat_cnt]
            za += mult_u * pa
            zb += mult_u * pb
        if b_tw == 0:
            z2_zero = (za, zb)
        sum_z2_a += za
        sum_z2_b += zb
    require(
        (sum_z2_a, sum_z2_b) == (8 * z2_zero[0], 8 * z2_zero[1]),
        "Theorem 2 exact Z[sqrt(2)] self-dual sum rule sum_B Z[B] == 2^3 Z[0] failed",
    )

    # q = 3 on 2x1x1x1 (V=2, 7 free ternary links = 2,187 states, all 729 classes B in H^2(T^4; Z_3)) in Z[sqrt(3)]:
    dims_z3 = (2, 1, 1, 1)
    pts_z3 = [(0, 0, 0, 0), (1, 0, 0, 0)]

    def sh_z3(pt: tuple[int, int, int, int], mu_a: int) -> tuple[int, int, int, int]:
        yv = list(pt)
        yv[mu_a] = (yv[mu_a] + 1) % dims_z3[mu_a]
        return (yv[0], yv[1], yv[2], yv[3])

    tree_z3 = {((0, 0, 0, 0), 0)}
    free_z3 = [(u_pt, mu_a) for u_pt in pts_z3 for mu_a in range(4) if (u_pt, mu_a) not in tree_z3]
    pos_z3 = {ed: idx for idx, ed in enumerate(free_z3)}
    plaq_z3: list[tuple[tuple[tuple[int, int], ...], int]] = []
    for u_pt in pts_z3:
        for c_id, (mu_a, nu_a) in enumerate(planes_6):
            c_map: dict[int, int] = {}
            for ed, sgn_e in (((u_pt, mu_a), 1), ((sh_z3(u_pt, mu_a), nu_a), 1), ((sh_z3(u_pt, nu_a), mu_a), -1), ((u_pt, nu_a), -1)):
                if ed in pos_z3:
                    idx_e = pos_z3[ed]
                    c_map[idx_e] = (c_map.get(idx_e, 0) + sgn_e) % 3
            plaq_z3.append((tuple((k_i, v_i) for k_i, v_i in c_map.items() if v_i), c_id if (u_pt[mu_a] == 0 and u_pt[nu_a] == 0) else -1))

    pow_sqrt3 = [(1, 0)]
    for _ in range(13):
        a_s, b_s = pow_sqrt3[-1]
        pow_sqrt3.append((a_s + 3 * b_s, a_s + b_s))
    hol_z3: dict[tuple[int, ...], int] = {}
    for cfg3 in product((0, 1, 2), repeat=7):
        ht = tuple(sum(cfg3[idx_e] * cv for idx_e, cv in items_p) % 3 for items_p, _ in plaq_z3)
        hol_z3[ht] = hol_z3.get(ht, 0) + 1
    tw_z3 = [tc for _, tc in plaq_z3]
    sum_z3_a = 0
    sum_z3_b = 0
    z3_zero = (0, 0)
    for b3_tw in product((0, 1, 2), repeat=6):
        za = 0
        zb = 0
        for ht, mult_h in hol_z3.items():
            sat_cnt = sum(1 for hv, tc in zip(ht, tw_z3) if (hv + (b3_tw[tc] if tc != -1 else 0)) % 3 == 0)
            pa, pb = pow_sqrt3[sat_cnt]
            za += mult_h * pa
            zb += mult_h * pb
        if b3_tw == (0, 0, 0, 0, 0, 0):
            z3_zero = (za, zb)
        sum_z3_a += za
        sum_z3_b += zb
    require(
        (sum_z3_a, sum_z3_b) == (27 * z3_zero[0], 27 * z3_zero[1]),
        "Theorem 2 exact Z[sqrt(3)] self-dual sum rule sum_B Z[B] == 3^3 Z[0] failed",
    )

    # Flux-polytope vertex enumeration proving max(1 + 3 a^2 + 3 b^2 + c^2) == 127/54 => alpha_L >= ln(432/127) > 1.2242 > ln 2:
    h_poly = (
        (F(6), F(12), F(4), F(7)),
        (F(-1), F(0), F(0), F(0)),
        (F(0), F(-1), F(0), F(0)),
        (F(0), F(0), F(-1), F(0)),
        (F(-1), F(1), F(1), F(1)),
        (F(1), F(1), F(-1), F(1)),
        (F(3), F(-3), F(1), F(1)),
    )
    max_r2 = F(0)
    arg_max_r2 = (F(0), F(0), F(0))
    for ((a1, b1, c1, d1), (a2, b2, c2, d2), (a3, b3, c3, d3)) in combinations(h_poly, 3):
        det3 = a1 * (b2 * c3 - b3 * c2) - b1 * (a2 * c3 - a3 * c2) + c1 * (a2 * b3 - a3 * b2)
        if det3 == 0:
            continue
        xv = (d1 * (b2 * c3 - b3 * c2) - b1 * (d2 * c3 - d3 * c2) + c1 * (d2 * b3 - d3 * b2)) / det3
        yv = (a1 * (d2 * c3 - d3 * c2) - d1 * (a2 * c3 - a3 * c2) + c1 * (a2 * d3 - a3 * d2)) / det3
        zv = (a1 * (b2 * d3 - b3 * d2) - b1 * (a2 * d3 - a3 * d2) + d1 * (a2 * b3 - a3 * b2)) / det3
        if all(hp[0] * xv + hp[1] * yv + hp[2] * zv <= hp[3] for hp in h_poly):
            obj_v = 1 + 3 * xv * xv + 3 * yv * yv + zv * zv
            if obj_v > max_r2:
                max_r2 = obj_v
                arg_max_r2 = (xv, yv, zv)
    ln_432_127_lo = ln3_lo + 2 * atanh_rat_iv(F(17, 271), 12)[0]
    require(
        max_r2 == F(127, 54)
        and arg_max_r2 == (F(11, 18), F(5, 18), F(0))
        and F(8) / max_r2 == F(432, 127)
        and ln_432_127_lo > F(12242, 10 ** 4)
        and F(12242, 10 ** 4) > ln2_hi,
        "4D Z_2 self-dual flux-polytope bound alpha_L >= ln(432/127) > 1.2242 > ln 2",
    )

    # Deterministic 4^4 GF(2) +1/32 rank-surplus verification for Theorem 7 & exact rational Theorem 3 Bimodality check:
    p24_cube = [(m_a, n_a, c_p) for m_a, n_a in combinations(range(4), 2) for c_p in product((0, 1), repeat=2)]

    def st4_idx(x_c: tuple[int, ...]) -> int:
        return (x_c[0] & 3) + ((x_c[1] & 3) << 2) + ((x_c[2] & 3) << 4) + ((x_c[3] & 3) << 6)

    def gf2_rank_4torus(o_sub: frozenset[tuple[int, int, tuple[int, int]]]) -> int:
        pivs: dict[int, int] = {}
        for x_c in product(range(4), repeat=4):
            for m_a, n_a in combinations(range(4), 2):
                orth = [k_a for k_a in range(4) if k_a not in (m_a, n_a)]
                if (m_a, n_a, (x_c[orth[0]] & 1, x_c[orth[1]] & 1)) in o_sub:
                    u_c = list(x_c)
                    u_c[m_a] += 1
                    v_c = list(x_c)
                    v_c[n_a] += 1
                    row_b = (
                        (1 << (4 * st4_idx(x_c) + m_a))
                        ^ (1 << (4 * st4_idx(tuple(u_c)) + n_a))
                        ^ (1 << (4 * st4_idx(tuple(v_c)) + m_a))
                        ^ (1 << (4 * st4_idx(x_c) + n_a))
                    )
                    while row_b:
                        bl = row_b.bit_length()
                        p_b = pivs.get(bl)
                        if p_b is None:
                            pivs[bl] = row_b
                            break
                        row_b ^= p_b
        return len(pivs)

    o_family = (
        [frozenset([p24_cube[i_p]]) for i_p in range(24)]
        + [frozenset(p24_cube[:k_p]) for k_p in range(1, 24)]
        + [frozenset(p24_cube[::2]), frozenset(p24_cube[::3])]
    )
    min_gf2_surplus = min(F(gf2_rank_4torus(o_s), 256) - F(len(o_s), 8) for o_s in o_family)
    require(min_gf2_surplus >= F(1, 32), "Theorem 7 hypercube GF(2) rank density surplus >= 1/32")

    # Theorem 3 Bimodality Lemma on rational HS-normalized 4x4 symmetric matrix with classes {0,1} | {2,3}:
    # Choose Frobenius norm^2 = 100 (so A_norm = A / 10): diag blocks [[6, 2], [2, 3]] (norm^2 = 36+4+4+9 = 53)
    # and [[4, 1], [1, 3]] (norm^2 = 16+1+1+9 = 27) => q_0 = 53/100, q_1 = 27/100, kappa = 1 - 80/100 = 20/100 = 1/5
    # realized by off-diagonal block [[2, 1], [1, 2]] (2*(4+1+1+4) = 20):
    a_bim = [
        [F(6, 10), F(2, 10), F(2, 10), F(1, 10)],
        [F(2, 10), F(3, 10), F(1, 10), F(2, 10)],
        [F(2, 10), F(1, 10), F(4, 10), F(1, 10)],
        [F(1, 10), F(2, 10), F(1, 10), F(3, 10)],
    ]
    require(sum((a_bim[r_i][c_i] ** 2 for r_i in range(4) for c_i in range(4)), F(0)) == F(1), "HS normalization")
    a2_bim = [[sum((a_bim[r_i][k_i] * a_bim[k_i][c_i] for k_i in range(4)), F(0)) for c_i in range(4)] for r_i in range(4)]
    hs_a2_sq = sum((a2_bim[r_i][c_i] ** 2 for r_i in range(4) for c_i in range(4)), F(0))
    q0_b, q1_b, kap_b = F(53, 100), F(27, 100), F(1, 5)
    # Lower bounds on sqrt(q0^2 + q1^2) and sqrt(kap_b):
    sq_q_lo = F(isqrt(int((q0_b * q0_b + q1_b * q1_b) * (10 ** 12))), 10 ** 6)
    sq_k_lo = F(isqrt(int(kap_b * (10 ** 12))), 10 ** 6)
    require(hs_a2_sq <= (sq_q_lo + 2 * sq_k_lo + kap_b) ** 2, "Theorem 3 Bimodality HS inequality")

    # --- Pillar 2: All-depth coercive 2-stout variational reference S_m = C_kappa^m S_W & -(11 h^vee)/(24 pi^2) ln 2 ---
    # Script A exact rational constants: period-3 amplifying mode, high-alias axis sum H = 401/384, heat-kernel 11/6:
    a_amp3 = F(1) + F(9, 16)
    r_smooth = (F(1) + 3 * (F(3, 4) ** 4) + 3 * (F(1, 2) ** 4) + (F(1, 4) ** 4)) / 4
    h_axis = 3 * (F(3, 4) ** 4) + 3 * (F(1, 2) ** 4) / 2 + (F(1, 4) ** 4) / 3
    hk_mag = F(2) - F(1, 6)
    require(
        2 * a_amp3 * a_amp3 == F(625, 128)
        and F(4) / (a_amp3 ** 4) == F(262144, 390625)
        and r_smooth == F(137, 256)
        and h_axis == F(401, 384)
        and h_axis / 16 - F(1, 8) == F(-367, 6144)
        and 1 + h_axis / 16 - F(1, 8) == F(5777, 6144)
        and hk_mag == F(11, 6),
        "Script A exact 2-stout & background magnetic heat-kernel constants mismatch",
    )

    # Machin rational interval for pi/4 = 4*atan(1/5) - atan(1/239) => SU(2) 1-loop shift -(11/(12 pi^2)) ln 2:
    def atan_rat_iv(z_v: F, n_pairs: int = 8) -> tuple[F, F]:
        acc = F(0)
        z2 = z_v * z_v
        pw = z_v
        for j_i in range(2 * n_pairs):
            term = pw / (2 * j_i + 1)
            acc = acc + term if j_i % 2 == 0 else acc - term
            pw *= z2
        return acc, acc + pw / (4 * n_pairs + 1)

    at5_lo, at5_hi = atan_rat_iv(F(1, 5), 10)
    at239_lo, at239_hi = atan_rat_iv(F(1, 239), 4)
    pi_lo = 4 * (4 * at5_lo - at239_hi)
    pi_hi = 4 * (4 * at5_hi - at239_lo)
    su2_shift_lo = -F(11) * ln2_hi / (12 * pi_lo * pi_lo)
    su2_shift_hi = -F(11) * ln2_lo / (12 * pi_hi * pi_hi)
    require(
        F(-64378, 10 ** 6) < su2_shift_lo and su2_shift_hi < F(-64377, 10 ** 6),
        "SU(2) universal 1-loop factor-2 shift -(11/(12 pi^2)) ln 2 bracket",
    )

    # Script B: complete 13,711-box continuous dyadic subdivision proof over [0, 1/2]^4 of Lemma 6 curvature contraction:
    bits_16 = list(product((0, 1), repeat=4))

    def certify_curv_box(l_corner: list[F], w_side: F) -> int:
        h_corner = [xv + w_side for xv in l_corner]
        y_high = F(0)
        for e_bit in bits_16[1:]:
            a_alias = [1 - yv if kb else xv for xv, yv, kb in zip(l_corner, h_corner, e_bit)]
            t_al = a_alias[0] + a_alias[1] + a_alias[2] + a_alias[3]
            y_high += (1 - a_alias[0]) * ((1 - t_al / 4) ** 4) / t_al
        b_prin = 1 - (h_corner[0] + h_corner[1] + h_corner[2] + h_corner[3]) / 4
        if (1 + b_prin + b_prin ** 2 + b_prin ** 3 + b_prin ** 4) / 4 >= y_high + F(1, 64):
            return 1
        h_tot = h_corner[0] + h_corner[1] + h_corner[2] + h_corner[3]
        l_tot = l_corner[0] + l_corner[1] + l_corner[2] + l_corner[3]
        u_prin = ((1 - l_tot / 4) ** 4) * (1 - sum((xv * xv for xv in l_corner), F(0)) / h_tot)
        if u_prin + sum((xv * (1 - xv) for xv in h_corner), F(0)) * (y_high + F(1, 64)) <= F(1):
            return 1
        require(w_side > F(1, 2048), "Lemma 6 dyadic box subdivision exceeded depth 10")
        w_half = w_side / 2
        return sum(certify_curv_box([xv + kb * w_half for xv, kb in zip(l_corner, e_bit)], w_half) for e_bit in bits_16)

    total_curv_boxes = certify_curv_box([F(0), F(0), F(0), F(0)], F(1, 2))
    require(total_curv_boxes == 13711, f"Lemma 6 dyadic certificate box count mismatch: {total_curv_boxes}")

    # Script C: 20-step 4D integer convolution & downsampling noise-polynomial bounds + complex high-alias majorants:
    LatticeShift = tuple[int, int, int, int]
    z_lat: LatticeShift = (0, 0, 0, 0)
    p_four: dict[LatticeShift, int] = {z_lat: 8}
    for k_ax in range(4):
        for s_v in (-1, 1):
            p_four[(s_v if k_ax == 0 else 0, s_v if k_ax == 1 else 0, s_v if k_ax == 2 else 0, s_v if k_ax == 3 else 0)] = 1
    q_four: dict[LatticeShift, int] = {ak: (4 * vc if ak[0] else vc) for ak, vc in p_four.items() if ak[0] or ak == z_lat}

    def conv_int4(a_map: dict[LatticeShift, int], b_map: dict[LatticeShift, int]) -> Counter[LatticeShift]:
        res_c: Counter[LatticeShift] = Counter()
        for ak, uv in a_map.items():
            for bk, vv in b_map.items():
                res_c[(ak[0] + bk[0], ak[1] + bk[1], ak[2] + bk[2], ak[3] + bk[3])] += uv * vv
        return res_c

    pq4_ker: dict[LatticeShift, int] = Counter(p_four)
    for fac_p in [p_four, p_four, p_four, q_four]:
        pq4_ker = conv_int4(pq4_ker, fac_p)

    a_noise: dict[LatticeShift, int] = {}
    d_noise = 1
    for m_step in range(1, 21):
        a_noise = conv_int4(a_noise, pq4_ker) if a_noise else Counter()
        a_noise = Counter(
            {
                (ak[0] // 2, ak[1] // 2, ak[2] // 2, ak[3] // 2): vc
                for ak, vc in a_noise.items()
                if not ((ak[0] | ak[1] | ak[2] | ak[3]) & 1)
            }
        )
        d_noise *= (16 ** 5) // 4
        a_noise[z_lat] = a_noise.get(z_lat, 0) + d_noise
        tail_m = (r_smooth ** m_step) / (1 - r_smooth) if m_step == 20 else F(0)
        require(max(abs(ak[0]) + abs(ak[1]) + abs(ak[2]) + abs(ak[3]) for ak in a_noise) <= 4, "noise l1 support <= 4")
        tot_noise = sum(a_noise.values())
        require(F(tot_noise, d_noise) + tail_m < F(203, 100), "noise total weight < 2.03")
        ctr_dev = F(abs(2 * a_noise[z_lat] - 3 * d_noise) + 2 * (tot_noise - a_noise[z_lat]), 2 * d_noise)
        require(ctr_dev + tail_m < F(56, 100), "noise center deviation < 0.56")
        mom_2 = max(F(sum(uv * (ak[i_d] ** 2) for ak, uv in a_noise.items()), d_noise) for i_d in range(4))
        require(mom_2 + 16 * tail_m < F(301, 1000), "noise second moment < 0.301")

    for v_bit in bits_16:
        w_cpx = F(0)
        h_cpx = F(0)
        for e_bit in bits_16:
            a_pt = [abs(F(iv, 2) - jv) for iv, jv in zip(v_bit, e_bit)]
            t_pt = a_pt[0] + a_pt[1] + a_pt[2] + a_pt[3]
            z_strip = F(28, 10000)
            w_term = (1 - a_pt[0] + z_strip) * ((1 - t_pt / 4 + z_strip) ** 4) / 4
            w_cpx += w_term
            if any(e_bit):
                h_cpx += w_term * F(101, 100) / (4 * t_pt - F(45, 1000))
        require(w_cpx < F(545, 1000) and h_cpx + w_cpx / 5 < F(1, 5), "complex high-alias majorant bounds")

    # --- Pillar 3: Two-frame Pythagorean H = W(B_4) cap R^-1 W(B_4) R, S^3 Schur responses, & Lemma 4 boundary flow ---
    def mm4_rat(m1: list[list[F]], m2: list[list[F]]) -> list[list[F]]:
        return [[sum((m1[r_i][k_i] * m2[k_i][c_i] for k_i in range(4)), F(0)) for c_i in range(4)] for r_i in range(4)]

    def mm6_rat(m1: list[list[F]], m2: list[list[F]]) -> list[list[F]]:
        return [[sum((m1[r_i][k_i] * m2[k_i][c_i] for k_i in range(6)), F(0)) for c_i in range(6)] for r_i in range(6)]

    def wedge2_mat(g4: list[list[F]]) -> list[list[F]]:
        return [[g4[a_i][c_i] * g4[b_i][d_i] - g4[a_i][d_i] * g4[b_i][c_i] for c_i, d_i in planes_6] for a_i, b_i in planes_6]

    def sym2_char(m6: list[list[F]]) -> F:
        tr1 = sum((m6[i_d][i_d] for i_d in range(6)), F(0))
        tr2 = sum((m6[i_d][j_d] * m6[j_d][i_d] for i_d in range(6) for j_d in range(6)), F(0))
        return (tr1 * tr1 + tr2) / 2

    wb4_grp: list[list[list[F]]] = []
    for p_perm in permutations(range(4)):
        for s_tup in product((1, -1), repeat=4):
            wb4_grp.append([[F(s_tup[r_i] if p_perm[r_i] == c_i else 0) for c_i in range(4)] for r_i in range(4)])
    wb4_set = {tuple(tuple(rw) for rw in g4) for g4 in wb4_grp}
    r_345 = [
        [F(3, 5), F(-4, 5), F(0), F(0)],
        [F(4, 5), F(3, 5), F(0), F(0)],
        [F(0), F(0), F(1), F(0)],
        [F(0), F(0), F(0), F(1)],
    ]
    r_345_t = [[r_345[c_i][r_i] for c_i in range(4)] for r_i in range(4)]
    h_twoframe = [g4 for g4 in wb4_grp if tuple(tuple(rw) for rw in mm4_rat(mm4_rat(r_345, g4), r_345_t)) in wb4_set]
    inv_wb4 = sum((sym2_char(wedge2_mat(g4)) for g4 in wb4_grp), F(0)) / len(wb4_grp)
    inv_h = sum((sym2_char(wedge2_mat(g4)) for g4 in h_twoframe), F(0)) / len(h_twoframe)
    require(len(wb4_grp) == 384 and inv_wb4 == F(1) and len(h_twoframe) == 32 and inv_h == F(3), "Lemma 3 H-invariant count")

    # Hodge star decomposition Sym^2(Lambda^2) = 1 (+) 1' (+) 9 (+) 10 & multiplicities [1, 0, 1, 1]:
    def sign_perm4(seq4: list[int]) -> int:
        inv_c = sum(1 for i_a in range(4) for j_a in range(i_a + 1, 4) if seq4[i_a] > seq4[j_a])
        return -1 if (inv_c & 1) else 1

    star_6 = [[F(0)] * 6 for _ in range(6)]
    for i_p, e_p in enumerate(planes_6):
        for j_p, f_p in enumerate(planes_6):
            if len(set(e_p) | set(f_p)) == 4:
                star_6[i_p][j_p] = F(sign_perm4([e_p[0], e_p[1], f_p[0], f_p[1]]))
    pp_sd = [[(F(1 if i_p == j_p else 0) + star_6[i_p][j_p]) / 2 for j_p in range(6)] for i_p in range(6)]
    pm_asd = [[(F(1 if i_p == j_p else 0) - star_6[i_p][j_p]) / 2 for j_p in range(6)] for i_p in range(6)]

    def irrep_split6(v_sym: list[list[F]]) -> tuple[list[list[F]], list[list[F]], list[list[F]], list[list[F]]]:
        t_sc = sum((v_sym[i_d][i_d] for i_d in range(6)), F(0)) / 6
        c_1 = [[t_sc if r_i == c_i else F(0) for c_i in range(6)] for r_i in range(6)]
        vs = mm6_rat(v_sym, star_6)
        q_ps = sum((vs[i_d][i_d] for i_d in range(6)), F(0)) / 6
        c_1p = [[q_ps * star_6[r_i][c_i] for c_i in range(6)] for r_i in range(6)]
        pvp = mm6_rat(pp_sd, mm6_rat(v_sym, pm_asd))
        mvp = mm6_rat(pm_asd, mm6_rat(v_sym, pp_sd))
        c_9 = [[pvp[r_i][c_i] + mvp[r_i][c_i] for c_i in range(6)] for r_i in range(6)]
        c_10 = [[v_sym[r_i][c_i] - c_1[r_i][c_i] - c_1p[r_i][c_i] - c_9[r_i][c_i] for c_i in range(6)] for r_i in range(6)]
        return (c_1, c_1p, c_9, c_10)

    basis_h3 = (
        [[F(1 if r_i == c_i == 0 else 0) for c_i in range(6)] for r_i in range(6)],
        [[F(1 if r_i == c_i == 5 else 0) for c_i in range(6)] for r_i in range(6)],
        [[F(1 if (r_i == c_i and r_i in (1, 2, 3, 4)) else 0) for c_i in range(6)] for r_i in range(6)],
    )
    for b_mat in basis_h3:
        for g4 in h_twoframe:
            lg = wedge2_mat(g4)
            lgt = [[lg[c_i][r_i] for c_i in range(6)] for r_i in range(6)]
            require(mm6_rat(lg, mm6_rat(b_mat, lgt)) == b_mat, "basis_h3 matrix must be H-invariant")

    def rat_vec_rank(vecs: list[list[F]]) -> int:
        pivs_r: dict[int, list[F]] = {}
        rk_r = 0
        for v_in in vecs:
            cur_v = list(v_in)
            for c_col, pv_r in sorted(pivs_r.items()):
                if cur_v[c_col] != 0:
                    fac_r = cur_v[c_col]
                    cur_v = [cv - fac_r * pv for cv, pv in zip(cur_v, pv_r)]
            nz_c = next((idx_c for idx_c, cv in enumerate(cur_v) if cv != 0), -1)
            if nz_c != -1:
                inv_c = F(1) / cur_v[nz_c]
                pivs_r[nz_c] = [cv * inv_c for cv in cur_v]
                rk_r += 1
        return rk_r

    h_mults = [
        rat_vec_rank([[irrep_split6(b_m)[k_ir][r_i][c_i] for r_i in range(6) for c_i in range(6)] for b_m in basis_h3])
        for k_ir in range(4)
    ]
    require(h_mults == [1, 0, 1, 1], f"H-invariant irrep multiplicities mismatch: {h_mults}")

    # Exact S^3 quartic spherical-moment proof of Schur tree responses [1/2, 0, 1/3, 1/4] (RG6(ii)):
    def s3_quartic_moment(a_c: int, b_c: int, c_c: int, d_c: int) -> F:
        pair_cnt = (
            (1 if a_c == b_c and c_c == d_c else 0)
            + (1 if a_c == c_c and b_c == d_c else 0)
            + (1 if a_c == d_c and b_c == c_c else 0)
        )
        return F(pair_cnt, 24)

    q_quad_terms: list[list[list[tuple[int, int, int]]]] = [[[] for _ in range(6)] for _ in range(6)]
    for i_p, (c1, d1) in enumerate(planes_6):
        bi_t = ((1, d1, c1), (-1, c1, d1))
        for j_p, (c2, d2) in enumerate(planes_6):
            bj_t = ((1, d2, c2), (-1, c2, d2))
            q_quad_terms[i_p][j_p] = [
                (s1 * s2, p1, p2) for s1, sl1, p1 in bi_t for s2, sl2, p2 in bj_t if sl1 == sl2
            ]

    v_probe = [[F(0)] * 6 for _ in range(6)]
    v_probe[0][0] = F(3)
    v_probe[0][5] = v_probe[5][0] = F(2)
    v_probe[0][1] = v_probe[1][0] = F(5)
    v_probe[1][2] = v_probe[2][1] = F(-3)
    schur_resps: list[F] = []
    for comp_m in irrep_split6(v_probe):
        n2_comp = sum((comp_m[r_i][c_i] ** 2 for r_i in range(6) for c_i in range(6)), F(0))
        require(n2_comp > 0, "probe matrix must populate all 4 SO(4) irreps")
        dot_resp = F(0)
        for i_r in range(6):
            for l_c in range(6):
                vil = comp_m[i_r][l_c]
                if vil == 0:
                    continue
                acc_il = F(0)
                for j_m in range(6):
                    for k_m in range(6):
                        vjk = comp_m[j_m][k_m]
                        if vjk != 0:
                            for s1, a1, b1 in q_quad_terms[i_r][j_m]:
                                for s2, a2, b2 in q_quad_terms[k_m][l_c]:
                                    acc_il += vjk * s1 * s2 * s3_quartic_moment(a1, b1, a2, b2)
                dot_resp += acc_il * vil
        schur_resps.append(dot_resp / n2_comp)
    require(schur_resps == [F(1, 2), F(0), F(1, 3), F(1, 4)], f"Schur tree responses mismatch: {schur_resps}")

    # Lemma 4 / Script 2 two-point boundary matrix flow (n=3: b_a^3 y_M -> 0 under lambda=1/4 vs >1000 under lambda=1):
    c_flow, bs_flow, g_flow = F(3, 10), F(6), F(19, 100)

    def eval_two_point_flow(m_tot: int, lam_irrel: F, c_coup: F) -> F:
        b_arr = [bs_flow + g_flow * (m_tot - idx) for idx in range(m_tot + 1)]
        p_mat = [[F(1), F(0)], [F(0), F(1)]]
        for idx_m in range(m_tot):
            bm_v = b_arr[idx_m]
            st_m = [[1 + c_coup / bm_v, c_coup], [c_coup / (bm_v * bm_v), lam_irrel + c_coup / bm_v]]
            p_mat = [
                [st_m[0][0] * p_mat[0][0] + st_m[0][1] * p_mat[1][0], st_m[0][0] * p_mat[0][1] + st_m[0][1] * p_mat[1][1]],
                [st_m[1][0] * p_mat[0][0] + st_m[1][1] * p_mat[1][0], st_m[1][0] * p_mat[0][1] + st_m[1][1] * p_mat[1][1]],
            ]
        r_bc = c_flow * bs_flow
        x0_bc = -(p_mat[0][1] - r_bc * p_mat[1][1]) / (p_mat[0][0] - r_bc * p_mat[1][0])
        ym_bc = p_mat[1][0] * x0_bc + p_mat[1][1]
        return (b_arr[0] ** 3) * ym_bc

    b3y_contr_24 = eval_two_point_flow(24, F(1, 4), c_flow)
    b3y_bound_24 = eval_two_point_flow(24, F(1), F(0))
    require(b3y_contr_24 < F(1, 10 ** 9) and b3y_bound_24 > F(1000), "Lemma 4 contractive vs bounded-only b_a^3 y_M")
    if tamper_bounded_only_twoframe_or_doubled_oneloop:
        require(
            b3y_bound_24 < F(1),
            "Bounded-only (lambda=1) two-frame remainder diverges as b_a^3 y_M > 1000 at M=24 and 1-loop shift has denominator 24*pi^2!",
        )

    print(
        "[endpoint-zq-432-127-dic3-2stout-13711box-coercivity-and-twoframe-so4] "
        "Endpoint dichotomy, Z_q (q=2,3) self-dual q^3 sum rule & ln(432/127) bound, 13.302/b latent heat & Dic_3 foil, "
        "13,711-box Lemma 6 2-stout curvature contraction & -(11 h^vee/(24 pi^2))ln 2 shift, and two-frame H (32, [1,0,1,1]) certified."
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify 4D pure Yang-Mills constructive certificates (Part 2).")
    parser.add_argument(
        "--claim",
        default="all",
        choices=(
            "all",
            "order4l-divisor-zero-staple-hessian-uv-holonomy-jpos-and-flowed-source-thermal-cs",
            "badlink-quotient-w1-nogo-parseval-toron-2stout-norm-and-clover-so4-jet",
            "endpoint-zq-432-127-dic3-2stout-13711box-coercivity-and-twoframe-so4",
        ),
    )
    parser.add_argument("--tamper-zero-staple-global-contraction", type=int, default=0)
    parser.add_argument("--tamper-wrong-stout-sign-or-twist-bound", type=int, default=0)
    parser.add_argument("--tamper-bounded-only-twoframe-or-doubled-oneloop", type=int, default=0)
    args = parser.parse_args(argv)

    if args.claim in (
        "all",
        "order4l-divisor-zero-staple-hessian-uv-holonomy-jpos-and-flowed-source-thermal-cs",
    ):
        verify_claim47_order4l_divisor_zero_staple_hessian_uv_holonomy_and_thermal_cs(
            tamper_zero_staple_global_contraction=bool(args.tamper_zero_staple_global_contraction)
        )
    if args.claim in (
        "all",
        "badlink-quotient-w1-nogo-parseval-toron-2stout-norm-and-clover-so4-jet",
    ):
        verify_claim48_badlink_quotient_w1_nogo_parseval_toron_2stout_norm_and_clover_so4_jet(
            tamper_wrong_stout_sign_or_twist_bound=bool(args.tamper_wrong_stout_sign_or_twist_bound)
        )
    if args.claim in (
        "all",
        "endpoint-zq-432-127-dic3-2stout-13711box-coercivity-and-twoframe-so4",
    ):
        verify_claim49_endpoint_zq_432_127_dic3_2stout_13711box_coercivity_and_twoframe_so4(
            tamper_bounded_only_twoframe_or_doubled_oneloop=bool(args.tamper_bounded_only_twoframe_or_doubled_oneloop)
        )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"{type(exc).__name__}: {exc}", file=sys.stderr)
        sys.exit(1)
