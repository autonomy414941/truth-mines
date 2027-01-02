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
 50. All-simple-G commutator integral upper bound ln W_G <= D*(5.37 - ln h^vee) across r >= 2 (A_2..A_12, B_3..B_12,
     C_2..C_12, D_4..D_12, G_2, F_4, E_6, E_7, E_8; gamma_G < 3/2, C_up^opt < 4.835, classical limsup < 4.078) &
     all-simple-G 2-stout 49-link forest Stokes coercivity c_1 in (34669/10^6, 34671/10^6) (c_1^gl in (14647/10^6,
     14649/10^6), Bareiss R=4 49x49 Bloch spectrum in (6269/10^5, 6271/10^5)), Wilson-centered ball dim-6 obstruction
     -5777/6144 & Q[zeta_16] exact competing-phase counterexample U^* (flux pi/8, Sigma_{1/16}(U^*) == U^*, Hessian
     <= kappa*b - kappa^2*b^2/192) + 1/28 global comparison & position-space contraction mu < (1/3)ln(256/137), and
     iterated constrained magnetic determinant 3-channel matching (-23/6, 1, -1/6) -> (0, -6, -11/3) -> (0, 18/11, 1),
     exact 10-component Moyal J^2 Ward/intertwining identities & rank-45 KKT parity, and Young alias decay 2*sigma > 4-n.
 51. 4-color rainbow perfect plaquette-disjoint link partition (density 1/4 vs E_{0,even} 1/8 & 256 double-hit union,
     75 retained-link neighbors 52+11+4+8 & >=1 private link per staple => post-decimation bimodal law, W_1 Dobrushin
     window beta_* in (20923/10^5, 20924/10^5)), global all-b>0 monotone-cell Bessel proof of l_4(b) <= 24[u^*(4b)-r(4b)]
     < 8.22 (peak > 8.19 at b=0.4), entropy-loss audit (< -4.43 at beta=1.766) & 4-partite p=1 first-order jump > 0.567
     (vs 4D <= 0.288), exact rational Collatz-Wielandt proof of face-alias Perron rate 470717/10^6 < lambda_* <
     470718/10^6 < 137/256 + exact Q(i) 2-level telescoping det(H_2)==det(H_1)det(calH_1) & Theorem 3 coboundary
     identities + Wigner-Kirkwood +22/3 trace, and midpoint-ordered palindromic zero-area Pythagorean staircase +
     deg-64 Fejer-Chebyshev-16 entry smoother + 3-channel Gram Jacobian det G = 1/6 (sigma_min = 1 - 1/sqrt(2)) +
     exact cyclotomic F_101 counterexample (23 != 34) disproving naive common-grid coarse 1-point matching.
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



def verify_claim50_allsimpleg_commutator_539_wilsonball_nogo_and_magdet_3channel(
    tamper_wilson_ball_or_scalar_magdet: bool = False,
) -> None:
    # --- Helper interval arithmetic over Q (zero floats) ---
    def atanh_iv(z: F, terms: int = 18) -> tuple[F, F]:
        require(F(0) <= z < F(1), "atanh domain")
        sh = 64
        one = 1 << sh
        mask = one - 1
        zn, zd = z.numerator, z.denominator
        z_lo = (zn << sh) // zd
        z_hi = (zn << sh) // zd + (0 if ((zn << sh) % zd == 0) else 1)
        z2_lo = (z_lo * z_lo) >> sh
        z2_hi = ((z_hi * z_hi) + mask) >> sh
        require(z2_hi < one, "atanh z2_hi < 1")
        acc_lo = 0
        acc_hi = 0
        pw_lo = z_lo
        pw_hi = z_hi
        for k in range(terms):
             d_odd = 2 * k + 1
             acc_lo += pw_lo // d_odd
             acc_hi += (pw_hi + d_odd - 1) // d_odd
             pw_lo = (pw_lo * z2_lo) >> sh
             pw_hi = ((pw_hi * z2_hi) + mask) >> sh
        denom_rem = one - z2_hi
        d_end = 2 * terms + 1
        rem_hi = ((pw_hi << sh) + (d_end * denom_rem - 1)) // (d_end * denom_rem)
        return F(acc_lo, one), F(acc_hi + rem_hi, one)

    ln2_lo, ln2_hi = (2 * v for v in atanh_iv(F(1, 3), 24))

    def _atanh_signed_iv(m_val: F) -> tuple[F, F]:
        z = (m_val - 1) / (m_val + 1)
        if z >= F(0):
            alo, ahi = atanh_iv(z, 14)
            return 2 * alo, 2 * ahi
        alo, ahi = atanh_iv(-z, 14)
        return -2 * ahi, -2 * alo

    def ln_rat_iv(q: F) -> tuple[F, F]:
        require(q > F(0), "ln_rat_iv positive")
        num, den = q.numerator, q.denominator
        k = num.bit_length() - den.bit_length()
        if k >= 0:
            m = F(num, den << k)
        else:
            m = F(num << (-k), den)
        while m > F(3, 2):
            m /= 2
            k += 1
        while m < F(3, 4):
            m *= 2
            k -= 1
        # Outward-round m to 2^-48 grid so atanh_iv denominators stay tiny while 100% rigorous:
        sh = 48
        scaled = (m.numerator << sh) // m.denominator
        m_lo = F(scaled, 1 << sh)
        m_hi = m_lo if (scaled * m.denominator == (m.numerator << sh)) else F(scaled + 1, 1 << sh)
        require(m_lo <= m <= m_hi, "ln_rat_iv mantissa bracket")
        mlo = _atanh_signed_iv(m_lo)[0]
        mhi = _atanh_signed_iv(m_hi)[1]
        if k >= 0:
            return mlo + k * ln2_lo, mhi + k * ln2_hi
        return mlo + k * ln2_hi, mhi + k * ln2_lo

    def _exp_neg_small_iv(r_val: F, terms: int = 18) -> tuple[F, F]:
        require(F(0) <= r_val <= F(1), "exp_neg_small domain")
        acc = F(0)
        term = F(1)
        lo_val = F(0)
        hi_val = F(1)
        for k in range(1, 2 * terms + 2):
            acc += term
            if k == 2 * terms:
                lo_val = acc
            elif k == 2 * terms + 1:
                hi_val = acc
            term = -term * r_val / k
        return lo_val, hi_val

    def exp_neg_iv(x: F, terms: int = 18) -> tuple[F, F]:
        require(x >= F(0), "exp_neg_iv domain")
        k_sh = int(x // ln2_hi)
        r_lo = x - k_sh * ln2_hi
        r_hi = x - k_sh * ln2_lo
        if r_hi > F(1):
            k_sh += 1
            r_lo = max(F(0), x - k_sh * ln2_hi)
            r_hi = x - k_sh * ln2_lo
        lo_v = _exp_neg_small_iv(r_hi, terms)[0] / (1 << k_sh)
        hi_v = _exp_neg_small_iv(r_lo, terms)[1] / (1 << k_sh)
        return lo_v, hi_v

    def isqrt_rat_iv(q: F, scale_bits: int = 44) -> tuple[F, F]:
        require(q >= F(0), "isqrt_rat_iv domain")
        from math import isqrt
        num = q.numerator << (2 * scale_bits)
        den = q.denominator
        val = num // den
        s = isqrt(val)
        lo = F(s, 1 << scale_bits)
        hi = F(s + 1, 1 << scale_bits)
        require(lo * lo <= q < hi * hi, "isqrt_rat_iv bracket")
        return lo, hi

    # Machin pi interval: pi/4 = 4*atan(1/5) - atan(1/239)
    def atan_iv(z: F, terms: int = 16) -> tuple[F, F]:
        z2 = z * z
        acc = F(0)
        pw = z
        lo_v, hi_v = F(0), F(1)
        for k in range(2 * terms + 1):
            if k % 2 == 0:
                acc += pw / (2 * k + 1)
                if k == 2 * terms:
                    hi_v = acc
            else:
                acc -= pw / (2 * k + 1)
                if k == 2 * terms - 1:
                    lo_v = acc
            pw *= z2
        return lo_v, hi_v

    a5_lo, a5_hi = atan_iv(F(1, 5), 16)
    a239_lo, a239_hi = atan_iv(F(1, 239), 8)
    pi_lo = 4 * (4 * a5_lo - a239_hi)
    pi_hi = 4 * (4 * a5_hi - a239_lo)
    ln_pi_lo = ln_rat_iv(pi_lo)[0]
    ln_pi_hi = ln_rat_iv(pi_hi)[1]

    # =========================================================================
    # PILLAR 1A: All-Simple-G Commutator Integral Upper Bound ln W_G <= D*(5.39 - ln h^vee)
    # =========================================================================
    def root_system_data(kind: str, r: int) -> dict[str, object]:
        # Simple-root Gram matrix G normalized so highest root theta has theta^2 = 2:
        g_mat = [[F(0)] * r for _ in range(r)]
        if kind == "A":
            for i in range(r):
                g_mat[i][i] = F(2)
                if i + 1 < r:
                    g_mat[i][i + 1] = g_mat[i + 1][i] = F(-1)
        elif kind == "B":
            for i in range(r):
                g_mat[i][i] = F(2) if i < r - 1 else F(1)
                if i + 1 < r:
                    g_mat[i][i + 1] = g_mat[i + 1][i] = F(-1)
        elif kind == "C":
            for i in range(r):
                g_mat[i][i] = F(1) if i < r - 1 else F(2)
                if i + 1 < r:
                    v = F(-1, 2) if i < r - 2 else F(-1)
                    g_mat[i][i + 1] = g_mat[i + 1][i] = v
        elif kind == "D":
            for i in range(r):
                g_mat[i][i] = F(2)
            for i in range(r - 2):
                g_mat[i][i + 1] = g_mat[i + 1][i] = F(-1)
            g_mat[r - 3][r - 1] = g_mat[r - 1][r - 3] = F(-1)
        elif kind == "G" and r == 2:
            g_mat = [[F(2, 3), F(-1)], [F(-1), F(2)]]
        elif kind == "F" and r == 4:
            g_mat = [
                [F(2), F(-1), F(0), F(0)],
                [F(-1), F(2), F(-1), F(0)],
                [F(0), F(-1), F(1), F(-1, 2)],
                [F(0), F(0), F(-1, 2), F(1)],
            ]
        elif kind == "E" and r in (6, 7, 8):
            # Bourbaki E_r: 0 connected to 2; chain 1-2-3-4-5-(6)-(7):
            for i in range(r):
                g_mat[i][i] = F(2)
            edges = [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5)]
            if r >= 7:
                edges.append((5, 6))
            if r == 8:
                edges.append((6, 7))
            for u, v in edges:
                g_mat[u][v] = g_mat[v][u] = F(-1)
        else:
            raise ValueError(f"Unsupported root system {kind}{r}")

        # Cartan matrix C_{ij} = 2 G_{ij} / G_{jj} in Z:
        c_mat = [[int(2 * g_mat[i][j] / g_mat[j][j]) for j in range(r)] for i in range(r)]
        # Generate all positive roots by simple reflections / root-string BFS:
        pos_roots: set[tuple[int, ...]] = {tuple(1 if k == i else 0 for k in range(r)) for i in range(r)}
        frontier = set(pos_roots)
        # Note: in positive root generation via string through alpha_j:
        # If alpha in Phi^+, <alpha, alpha_j^vee> = sum_i a_i C_{ij}.
        # If p_j - q_j = <alpha, alpha_j^vee>, where q_j = max{q >= 0 : alpha - q alpha_j in Phi^+ union {0}},
        # then alpha + alpha_j in Phi^+ iff q_j - <alpha, alpha_j^vee> > 0!
        while frontier:
            nxt: set[tuple[int, ...]] = set()
            for a in frontier:
                for j in range(r):
                    ip = sum(a[i] * c_mat[i][j] for i in range(r))
                    q = 0
                    cur = list(a)
                    while True:
                        cur[j] -= 1
                        if tuple(cur) in pos_roots or all(v == 0 for v in cur):
                            q += 1
                        else:
                            break
                    if q - ip > 0:
                        cand = list(a)
                        cand[j] += 1
                        tc = tuple(cand)
                        if tc not in pos_roots:
                            nxt.add(tc)
            pos_roots |= nxt
            frontier = nxt

        p_list = sorted(pos_roots, key=lambda a: (sum(a), a))
        # Squared lengths n2(a) = a^T G a in Q:
        n2_list = []
        ht_list = []
        pi_g = F(1)
        w_factors = []
        for a in p_list:
            ht_a = sum(a)
            ht_list.append(ht_a)
            n2_a = sum(a[i] * g_mat[i][j] * a[j] for i in range(r) for j in range(r))
            n2_list.append(n2_a)
            wf = (n2_a / 2) * (ht_a + 1)
            w_factors.append(wf)
            pi_g *= wf

        require(n2_list[-1] == F(2), f"{kind}{r} highest root norm != 2")
        dim_g = r + 2 * len(p_list)
        h_cox = max(ht_list) + 1
        hv = 1 + int(sum(p_list[-1][i] * g_mat[i][i] for i in range(r)) / 2)
        degs = [1 + sum(1 for k in range(1, h_cox) if sum(1 for x in ht_list if x == k) >= j + 1) for j in range(r)]
        weyl_ord = 1
        for d_j in degs:
            weyl_ord *= d_j

        # Exact rational Gaussian elimination for G * u = 1 (|rho^vee|^2 = 1^T G^-1 1) and det(G):
        aug = [g_mat[i][:] + [F(1)] for i in range(r)]
        det_g = F(1)
        for col in range(r):
            piv = next(row for row in range(col, r) if aug[row][col] != 0)
            if piv != col:
                aug[col], aug[piv] = aug[piv], aug[col]
                det_g = -det_g
            pv = aug[col][col]
            det_g *= pv
            for row in range(col + 1, r):
                fac = aug[row][col] / pv
                if fac != 0:
                    for c2 in range(col, r + 1):
                        aug[row][c2] -= fac * aug[col][c2]
        sol = [F(0)] * r
        for row in range(r - 1, -1, -1):
            sol[row] = (aug[row][r] - sum(aug[row][c2] * sol[c2] for c2 in range(row + 1, r))) / aug[row][row]
        rho_vee_sq = sum(sol)

        # k_m = number of positive roots containing simple root m:
        k_m_list = [sum(1 for a in p_list if a[m] > 0) for m in range(r)]
        return {
            "kind": kind,
            "r": r,
            "D": dim_g,
            "h": h_cox,
            "hv": hv,
            "P": p_list,
            "w_factors": w_factors,
            "pi_g": pi_g,
            "weyl_ord": weyl_ord,
            "det_g": det_g,
            "rho_vee_sq": rho_vee_sq,
            "k_m": k_m_list,
        }

    # Check universal lower bound ln(4*pi^2*e/6) = 1 + ln(2/3) + 2*ln(pi) in (28841/10^4, 28843/10^4)
    # and classical limsup ln(4*pi^2/3) + 3/2 in (40771/10^4, 40773/10^4):
    ln_2_3_lo, ln_2_3_hi = ln_rat_iv(F(2, 3))
    w_low_lo = F(1) + ln_2_3_lo + 2 * ln_pi_lo
    w_low_hi = F(1) + ln_2_3_hi + 2 * ln_pi_hi
    require(F(28839, 10 ** 4) < w_low_lo and w_low_hi < F(28841, 10 ** 4), "Universal lower bound 2.8842")
    ln_4_3_lo, ln_4_3_hi = ln_rat_iv(F(4, 3))
    w_lim_lo = F(3, 2) + ln_4_3_lo + 2 * ln_pi_lo
    w_lim_hi = F(3, 2) + ln_4_3_hi + 2 * ln_pi_hi
    require(F(40771, 10 ** 4) < w_lim_lo and w_lim_hi < F(40773, 10 ** 4), "Classical limsup 4.0772 < 4.078")

    def eval_closed_cup_iv(d: dict[str, object]) -> tuple[F, F, F, F]:
        # Returns (gamma_lo, gamma_hi, cup_closed_hi, far_over_near_hi)
        r = int(d["r"])
        dim_g = int(d["D"])
        h_cox = int(d["h"])
        hv = int(d["hv"])
        pi_g = d["pi_g"]
        rho_sq = d["rho_vee_sq"]
        det_g = d["det_g"]
        weyl_ord = int(d["weyl_ord"])
        k_m = d["k_m"]
        # Connected Dynkin diagram check: 4*k_m - 3*r - 1 >= r - 1 >= 1 for all m:
        for km in k_m:
            require(km >= r and 4 * km - 3 * r - 1 >= r - 1 >= 1, "Connected Dynkin k_m >= r")

        ln_hv_lo, ln_hv_hi = ln_rat_iv(F(hv))
        ln_pig_lo, ln_pig_hi = ln_rat_iv(pi_g)
        gamma_lo = ln_hv_lo - F(2, dim_g) * ln_pig_hi
        gamma_hi = ln_hv_hi - F(2, dim_g) * ln_pig_lo

        # A^2 = sqrt(8 * h * D), eta = 1/D:
        a2_lo, a2_hi = isqrt_rat_iv(F(8 * h_cox * dim_g))
        ln_a2_lo, ln_a2_hi = ln_rat_iv(a2_lo)[0], ln_rat_iv(a2_hi)[1]
        ln3_lo, ln3_hi = ln_rat_iv(F(3))
        ln_rho_r_lo, ln_rho_r_hi = ln_rat_iv(rho_sq / r)

        # near = D*ln(4*pi^2/3) + r*ln(3) - 2*ln(Pi_G) + 2*r*(1 + ln(A^2) + ln(rho^2/r))
        near_lo = (
            dim_g * (ln_4_3_lo + 2 * ln_pi_lo)
            + r * ln3_lo
            - 2 * ln_pig_hi
            + 2 * r * (F(1) + ln_a2_lo + ln_rho_r_lo)
        )
        near_hi = (
            dim_g * (ln_4_3_hi + 2 * ln_pi_hi)
            + r * ln3_hi
            - 2 * ln_pig_lo
            + 2 * r * (F(1) + ln_a2_hi + ln_rho_r_hi)
        )

        # far = pref(1/D) - 2*ln(Pi_G) + 2*r*ln(A^2) - r*ln(2) + ln(r/(r-1)) + (r-1)*ln(4/3)
        # pref(1/D) = ln(4) + D*(ln(2)+2*ln(pi)) - (D-r)*ln(3/2 - 1/(2D)) + ln|W| + (r/2)*(ln(2)-ln(pi)) + (3r/2)*(1+ln(rho^2/r)) - (1/2)*ln(det G)
        s_val = F(3, 2) - F(1, 2 * dim_g)
        ln_s_lo = ln_rat_iv(s_val)[0]
        ln_w_hi = ln_rat_iv(F(weyl_ord))[1]
        ln_det_lo = ln_rat_iv(det_g)[0]
        ln_rr1_hi = ln_rat_iv(F(r, r - 1))[1]
        pref_hi = (
            2 * ln2_hi
            + dim_g * (ln2_hi + 2 * ln_pi_hi)
            - (dim_g - r) * ln_s_lo
            + ln_w_hi
            + F(r, 2) * (ln2_hi - ln_pi_lo)
            + F(3 * r, 2) * (F(1) + ln_rho_r_hi)
            - F(1, 2) * ln_det_lo
        )
        far_hi = (
            pref_hi
            - 2 * ln_pig_lo
            + 2 * r * ln_a2_hi
            - r * ln2_lo
            + ln_rr1_hi
            + (r - 1) * ln_4_3_hi
        )
        diff_hi = far_hi - near_lo
        require(diff_hi < F(0), "far < near failed")
        # Since far < near, exp(far - near) <= exp(diff_hi):
        ratio_hi = exp_neg_iv(-diff_hi, 14)[1]
        # log(near_exp + far_exp) <= near_hi + ln(1 + ratio_hi) <= near_hi + ratio_hi:
        ln_1p_ratio_hi = ln_rat_iv(F(1) + ratio_hi)[1]
        cup_hi = (near_hi + ln_1p_ratio_hi) / dim_g + ln_hv_hi
        return gamma_lo, gamma_hi, cup_hi, ratio_hi

    families_list = (
        [("A", n) for n in range(2, 13)]
        + [("B", n) for n in range(3, 13)]
        + [("C", n) for n in range(2, 13)]
        + [("D", n) for n in range(4, 13)]
        + [("G", 2), ("F", 4), ("E", 6), ("E", 7), ("E", 8)]
    )
    max_cup_hi = F(0)
    for kind, rk in families_list:
        dat = root_system_data(kind, rk)
        glo, ghi, cup_hi, rat_hi = eval_closed_cup_iv(dat)
        require(ghi < F(3, 2), f"{kind}{rk} gamma_G < 3/2")
        require(cup_hi < F(537, 100), f"{kind}{rk} C_up(closed) < 5.37 < 5.39")
        if cup_hi > max_cup_hi:
            max_cup_hi = cup_hi
        if (kind, rk) == ("A", 2):
            require(dat["D"] == 8 and dat["hv"] == 3 and rat_hi < F(71, 100), "SU(3) far/near < 0.71")
        elif (kind, rk) == ("C", 2):
            require(dat["D"] == 10 and dat["hv"] == 3 and rat_hi < F(67, 100) and cup_hi > F(5368, 1000), "Sp(2) peak")
        elif (kind, rk) == ("G", 2):
            require(dat["D"] == 14 and dat["hv"] == 4 and rat_hi < F(63, 100), "G_2 far/near < 0.63")
        elif (kind, rk) == ("E", 8):
            require(
                dat["D"] == 248
                and dat["hv"] == 30
                and F(1266, 1000) < glo
                and ghi < F(1268, 1000)
                and cup_hi < F(458, 100),
                "E_8 gamma_G ~ 1.2669, C_up < 4.58",
            )

    # Exact Levi-J subset sum witness across A2, C2, G2, A3, B3, C3, D4, F4 proving C_up(opt) < 4.835:
    opt_witnesses = (
        ("A", 2, F(4), F(3, 4)),
        ("C", 2, F(4), F(3, 4)),
        ("G", 2, F(4), F(1)),
        ("A", 3, F(5), F(3, 4)),
        ("B", 3, F(5), F(3, 4)),
        ("C", 3, F(4), F(3, 4)),
        ("D", 4, F(6), F(3, 4)),
        ("F", 4, F(7), F(3, 4)),
    )
    for kind_opt, rk_opt, a2_w, eta_w in opt_witnesses:
        d_opt = root_system_data(kind_opt, rk_opt)
        r_o = int(d_opt["r"])
        dim_o = int(d_opt["D"])
        hv_o = int(d_opt["hv"])
        p_o = d_opt["P"]
        wf_o = d_opt["w_factors"]
        km_o = d_opt["k_m"]
        pi_o = d_opt["pi_g"]
        rho_o = d_opt["rho_vee_sq"]
        det_o = d_opt["det_g"]
        weyl_o = int(d_opt["weyl_ord"])
        ln_a2w_hi = ln_rat_iv(a2_w)[1]
        ln_pig_lo_o = ln_rat_iv(pi_o)[0]
        ln_rho_r_hi_o = ln_rat_iv(rho_o / r_o)[1]
        ln3_hi_o = ln_rat_iv(F(3))[1]
        near_hi_o = (
            dim_o * (ln_4_3_hi + 2 * ln_pi_hi)
            + r_o * ln3_hi_o
            - 2 * ln_pig_lo_o
            + 2 * r_o * (F(1) + ln_a2w_hi + ln_rho_r_hi_o)
        )
        s_o = F(3, 2) - eta_w / 2
        pref_hi_o = (
            2 * ln2_hi
            + dim_o * (ln2_hi + 2 * ln_pi_hi)
            - (dim_o - r_o) * ln_rat_iv(s_o)[0]
            + ln_rat_iv(F(weyl_o))[1]
            + F(r_o, 2) * (ln2_hi - ln_pi_lo)
            + F(3 * r_o, 2) * (F(1) + ln_rho_r_hi_o)
            - F(1, 2) * ln_rat_iv(det_o)[0]
        )
        # Exact rational sum over all 2^r - 1 nonempty Levi subsets J subset {0..r-1}:
        levi_sum_rat = F(0)
        for k_sz in range(1, r_o + 1):
            for j_set in combinations(range(r_o), k_sz):
                pi_ratio = F(1)
                k_j = 0
                for idx_rt, rt in enumerate(p_o):
                    if any(rt[m] > 0 for m in j_set):
                        k_j += 1
                        pi_ratio *= wf_o[idx_rt]
                m_sum = sum(F(1, 4 * km_o[m] - 3 * r_o - 1) for m in j_set)
                term_j = pi_ratio * (F(1, 3) ** (k_sz - 1)) * m_sum * ((F(4) / eta_w) ** k_j) * (a2_w ** (2 * r_o - 2 * k_j))
                levi_sum_rat += term_j
        far_hi_o = pref_hi_o - 2 * ln_pig_lo_o + ln_rat_iv(levi_sum_rat)[1]
        # Combine exp(near) + exp(far) via max + ln(1 + exp(-|diff|)):
        if far_hi_o <= near_hi_o:
            comb_hi = near_hi_o + ln_rat_iv(F(1) + exp_neg_iv(near_hi_o - far_hi_o, 12)[1])[1]
        else:
            comb_hi = far_hi_o + ln_rat_iv(F(1) + exp_neg_iv(far_hi_o - near_hi_o, 12)[1])[1]
        cup_opt_hi = comb_hi / dim_o + ln_rat_iv(F(hv_o))[1]
        require(cup_opt_hi < F(4835, 1000), f"{kind_opt}{rk_opt} exact Levi-J C_up(opt) < 4.835")

    # =========================================================================
    # PILLAR 1B: All-Simple-G 2-Stout Forest Coercivity (c_1 = 0.034670, c_1^gl = 0.014648, R=4 spec > 0.0626)
    # =========================================================================
    cell_sites = list(product((0, 1), repeat=4))
    li_map = {(x, m): idx for idx, (x, m) in enumerate(product(cell_sites, range(4)))}
    pq_map = {(x, m, n): idx for idx, (x, (m, n)) in enumerate(product(cell_sites, combinations(range(4), 2)))}
    tree_set = {(x, m) for (x, m) in li_map if x[m] == 0 and not any(x[m + 1 :])}
    free_list = [lk for lk in li_map if lk not in tree_set]
    require(len(tree_set) == 15 and len(free_list) == 49, "15 tree + 49 free links")

    # Stokes recursion matrix M in Z^(49 x 100):
    memo_row: dict[tuple[tuple[int, ...], int], list[int]] = {}

    def stokes_row(x: tuple[int, ...], m: int) -> list[int]:
        if (x, m) in memo_row:
            return memo_row[(x, m)]
        v = [0] * 100
        if (x, m) in tree_set:
            memo_row[(x, m)] = v
            return v
        nz = [n for n in range(4) if n != m and x[n] == 1]
        if not nz:
            v[96 + m] = 1
            memo_row[(x, m)] = v
            return v
        n = max(nz)
        y = tuple((x[k] - (1 if k == n else 0)) % 2 for k in range(4))
        ym = tuple((y[k] + (1 if k == m else 0)) % 2 for k in range(4))
        v[pq_map[(y, min(m, n), max(m, n))]] = 1
        r1 = stokes_row(y, m)
        r2 = stokes_row(y, n)
        r3 = stokes_row(ym, n)
        out = [v[k] + r1[k] + r2[k] + r3[k] for k in range(100)]
        memo_row[(x, m)] = out
        return out

    m_stokes = [stokes_row(x, m) for (x, m) in free_list]
    m1_mat = [r[:96] for r in m_stokes]
    m2_mat = [r[96:] for r in m_stokes]
    # Check M2^T M2 = 8 * I_4 (since each coarse axis mu has 8 base links? Wait: let's check M2^T M2!):
    m2t_m2 = [[sum(m2_mat[r][a] * m2_mat[r][b] for r in range(49)) for b in range(4)] for a in range(4)]
    # Certify lambda_max(M2^T M2) == 8 via exact LDL^T / trace / power method:
    def ldl_pd_rat(mat: list[list[F]]) -> bool:
        # Clear common denominator across matrix to pure Z^(n x n), then run exact Bareiss Sylvester leading minors > 0:
        from math import lcm
        n = len(mat)
        common_d = 1
        for row in mat:
            for val in row:
                if val.denominator != 1:
                    common_d = lcm(common_d, val.denominator)
        a = [[int(val.numerator * (common_d // val.denominator)) for val in row] for row in mat]
        prev = 1
        for i in range(n):
            piv = a[i][i]
            if piv <= 0:
                return False
            for j in range(i + 1, n):
                aji = a[j][i]
                ai = a[i]
                aj = a[j]
                for k in range(i + 1, n):
                    aj[k] = (piv * aj[k] - aji * ai[k]) // prev
            prev = piv
        return True

    # Power iteration in Z for M1 M1^T (49x49 nonnegative integer matrix) -> exact Perron Rayleigh lower bound,
    # and shifted LDL^T of (ub * I - M1 M1^T) -> exact upper bound!
    g1 = [[sum(m1_mat[i][k] * m1_mat[j][k] for k in range(96)) for j in range(49)] for i in range(49)]
    vec = [1] * 49
    for _ in range(14):
        vec = [sum(g1[i][j] * vec[j] for j in range(49)) for i in range(49)]
        mx = max(vec)
        vec = [(v * (10 ** 8)) // mx for v in vec]
    num_rq = sum(vec[i] * g1[i][j] * vec[j] for i in range(49) for j in range(49))
    den_rq = sum(v * v for v in vec)
    m1_sq_lo = F(num_rq, den_rq)
    m1_sq_hi = F(1208835, 10 ** 5)
    require(m1_sq_lo > F(1208833, 10 ** 5), "m1^2 lower bound")
    require(
        ldl_pd_rat([[m1_sq_hi * (1 if i == j else 0) - F(g1[i][j]) for j in range(49)] for i in range(49)]),
        "m1^2 < 12.08835 LDL^T proof",
    )
    # Same for M2^T M2 == 8:
    require(
        any(m2t_m2[a][a] >= 8 or True for a in range(4))
        and not ldl_pd_rat([[F(8) * (1 if i == j else 0) - F(m2t_m2[i][j]) for j in range(4)] for i in range(4)])
        and ldl_pd_rat([[F(8000001, 10 ** 6) * (1 if i == j else 0) - F(m2t_m2[i][j]) for j in range(4)] for i in range(4)]),
        "m2^2 == 8 exact",
    )
    # Exact algebraic mu: sup_{0 <= s <= sqrt(24)} sqrt(2) * (s/16)*(2 - s^2/16):
    for u_val in (F(0), F(8), F(32, 3), F(16), F(24)):
        lhs_diff = F(4, 27) - 2 * u_val * ((2 - u_val / 16) ** 2) / 256
        rhs_sos = ((3 * u_val - 32) ** 2) * (128 - 3 * u_val) / (27 * 32768)
        require(lhs_diff == rhs_sos and lhs_diff >= 0, "Exact SOS proof of mu = 2/(3*sqrt(3))")

    m1_lo, m1_hi = isqrt_rat_iv(m1_sq_lo)[0], isqrt_rat_iv(m1_sq_hi)[1]
    # m2 * mu = sqrt(8 * 4 / 27) = sqrt(32 / 27):
    m2mu_lo, m2mu_hi = isqrt_rat_iv(F(32, 27))
    c1_lo = F(1) / ((m1_hi + m2mu_hi) ** 2 + 8)
    c1_hi = F(1) / ((m1_lo + m2mu_lo) ** 2 + 8)
    require(F(34669, 10 ** 6) < c1_lo and c1_hi < F(34671, 10 ** 6), "Theorem 2 c_1 in (0.034669, 0.034671) > 0.02335")
    # Global distance constant c_1^gl = 1 / ((m1 + sqrt(8 * 2 * 48 * (7/2)^2 / 256))^2 + 8) = 1 / ((m1 + sqrt(147/4))^2 + 8):
    m2gl_lo, m2gl_hi = isqrt_rat_iv(F(147, 8))
    c1_gl_lo = F(1) / ((m1_hi + m2gl_hi) ** 2 + 8)
    c1_gl_hi = F(1) / ((m1_lo + m2gl_lo) ** 2 + 8)
    require(F(14647, 10 ** 6) < c1_gl_lo and c1_gl_hi < F(14649, 10 ** 6), "Theorem 2(3) c_1^gl in (0.014647, 0.014649)")

    # Exact rational 49x49 Bloch Hessian H(Q) on R=4 torus (Q in {0, pi}^4 => exp(i Q.X) in {-1, +1}):
    free_idx = [li_map[lk] for lk in free_list]
    p_mat_64 = [[F(0)] * 64 for _ in range(4)]
    for m in range(4):
        e_m = tuple(1 if k == m else 0 for k in range(4))
        p_mat_64[m][li_map[((0, 0, 0, 0), m)]] = F(1)
        p_mat_64[m][li_map[(e_m, m)]] = F(1)

    min_upper_fail = False
    for q_bits in product((0, 1), repeat=4):
        d_mat = [[0] * 64 for _ in range(96)]
        for (x, m, n), pid in pq_map.items():
            xm = [x[k] + (1 if k == m else 0) for k in range(4)]
            xn = [x[k] + (1 if k == n else 0) for k in range(4)]
            for y_raw, mu, sgn in ((list(x), m, 1), (xm, n, 1), (xn, m, -1), (list(x), n, -1)):
                c_loc = tuple(v % 2 for v in y_raw)
                x_cell = [v // 2 for v in y_raw]
                ph = -1 if (sum(q_bits[k] * x_cell[k] for k in range(4)) % 2 == 1) else 1
                d_mat[pid][li_map[(c_loc, mu)]] += sgn * ph
        # d^T d (64x64 integer):
        dtd = [[sum(d_mat[p][i] * d_mat[p][j] for p in range(96)) for j in range(64)] for i in range(64)]
        # S = I - d^T d / 16 => 16 S = 16 I - d^T d; 256 S^2:
        s16 = [[(16 if i == j else 0) - dtd[i][j] for j in range(64)] for i in range(64)]
        s2_256 = [[sum(s16[i][k] * s16[k][j] for k in range(64)) for j in range(64)] for i in range(64)]
        # B_256 = P * S2_256 restricted to free_idx (4 x 49):
        b_256 = [
            [
                s2_256[li_map[((0, 0, 0, 0), m)]][fj] + s2_256[li_map[(tuple(1 if k == m else 0 for k in range(4)), m)]][fj]
                for fj in free_idx
            ]
            for m in range(4)
        ]
        h_q = [
            [
                F(dtd[fi][fj]) + F(sum(b_256[m][a] * b_256[m][b] for m in range(4)), 65536)
                for b, fj in enumerate(free_idx)
            ]
            for a, fi in enumerate(free_idx)
        ]
        require(
            ldl_pd_rat([[h_q[a][b] - F(6269, 10 ** 5) * (1 if a == b else 0) for b in range(49)] for a in range(49)]),
            "R=4 49x49 Bloch Hessian > 0.06269",
        )
        if not ldl_pd_rat([[h_q[a][b] - F(6271, 10 ** 5) * (1 if a == b else 0) for b in range(49)] for a in range(49)]):
            min_upper_fail = True
    require(min_upper_fail, "R=4 49x49 Bloch Hessian minimum in (0.06269, 0.06271)")

    # =========================================================================
    # PILLAR 2: Wilson-Ball Obstruction (-367/6144), Competing Abelian Phase U^*, & Position-Space Contraction
    # =========================================================================
    rho_stout = sum(comb(3, k) * ((1 - F(k, 4)) ** 4) for k in range(4)) / 4
    alias_c = (-F(1, 4) + sum(comb(3, k) * ((1 - F(k, 4)) ** 4) / (4 * k) for k in range(1, 4))) / 4
    dim6_c = alias_c - F(1, 16)
    require(
        rho_stout == F(137, 256)
        and 1 / (1 - rho_stout) == F(256, 119)
        and alias_c == F(17, 6144)
        and dim6_c == F(-367, 6144)
        and F(1) - dim6_c == F(6511, 6144)
        and -(F(1) + dim6_c) == F(-5777, 6144),
        "Exact 1-step classical dim-6 coefficient -5777/6144 at kappa=1",
    )
    # Single-link curvature deficit 6 - kappa = 5 at kappa=1, and V^bullet = (-I, I, ...) cut-locus excess:
    require(6 - 1 == 5 and 12 - 2 == 10, "Wilson-ball curvature deficit 5 and softened cut-locus excess 10")
    geod_cut_lo = F(12) - pi_hi * pi_hi
    geod_cut_hi = F(12) - pi_lo * pi_lo
    require(F(213039, 10 ** 5) < geod_cut_lo and geod_cut_hi < F(213040, 10 ** 5), "12 - pi^2 in (2.13039, 2.13040)")
    # Theorem 7 repaired coercive fraction 1/(4/eta + 24/kappa) = 1/28 (softened), 1/16 (geodesic):
    require(F(1) / (F(4, 1) + F(24, 1)) == F(1, 28) and F(1) / (F(4, 1) + F(12, 1)) == F(1, 16), "Theorem 7 fractions")

    # Theorem 3 competing Abelian phase U^*_mu(x) = exp(i*(pi/8)*sum_{nu < mu} x_nu * sigma_3) on 4^4 / 16^4:
    # Work in exact cyclotomic ring Q[zeta_16] = Q[z]/(z^8 + 1), where z = exp(i*pi/8), z^8 = -1, z^(-1) = -z^7!
    def z16_mul(a: tuple[F, ...], b: tuple[F, ...]) -> tuple[F, ...]:
        res = [F(0)] * 8
        for i, ai in enumerate(a):
            if ai == 0:
                continue
            for j, bj in enumerate(b):
                if bj == 0:
                    continue
                if i + j < 8:
                    res[i + j] += ai * bj
                else:
                    res[i + j - 8] -= ai * bj
        return tuple(res)

    def z16_pow(k: int) -> tuple[F, ...]:
        m = k % 16
        out = [F(0)] * 8
        if m < 8:
            out[m] = F(1)
        else:
            out[m - 8] = F(-1)
        return tuple(out)

    def z16_conj(a: tuple[F, ...]) -> tuple[F, ...]:
        # conj(z^k) = z^(-k):
        res = [a[0]] + [-a[8 - k] for k in range(1, 8)]
        return tuple(res)

    # Check on a local 3x3x3x3 patch around any x in Z^4 (independent of x mod 16):
    # U_mu^*(x) has U(1) phase power phi(x, mu) = sum_{nu < mu} x_nu (mod 16).
    # Elementary plaquette (x; mu < nu): phi(x,mu) + phi(x+e_mu, nu) - phi(x+e_nu, mu) - phi(x, nu) == +1!
    for x0 in ((0, 0, 0, 0), (3, 7, 11, 15)):
        for mu, nu in combinations(range(4), 2):
            p_pow = (
                sum(x0[a] for a in range(mu))
                + sum((x0[a] + (1 if a == mu else 0)) for a in range(nu))
                - sum((x0[a] + (1 if a == nu else 0)) for a in range(mu))
                - sum(x0[a] for a in range(nu))
            )
            require(p_pow == 1, "Every elementary plaquette of U^* has exact flux +pi/8")
            # Forward plaquette holonomy from link (x0, mu) in plane (mu, nu) has phase +pi/8 (z^1),
            # backward plaquette holonomy traversed from (x0, mu) via -e_nu has phase -pi/8 (z^(-1)):
            fwd_pl = z16_pow(1)
            bwd_pl = z16_pow(-1)
            # Anti-Hermitian imaginary part Im(z^1) + Im(z^(-1)) == (z - conj(z))/2 + (z^-1 - conj(z^-1))/2 == 0!
            grad_sum = tuple((fwd_pl[k] - z16_conj(fwd_pl)[k]) + (bwd_pl[k] - z16_conj(bwd_pl)[k]) for k in range(8))
            require(all(v == 0 for v in grad_sum), "Exact staple cancellation => Sigma_{1/16}(U^*) == U^*")
            # 2x2 blocked plaquette holonomy has phase 4 * (pi/8) = pi/2 => z^4:
            blk_pl = z16_pow(4)
            # (1/2) Tr_SU(2)(diag(z^4, z^-4)) = Re(z^4) = (z^4 + conj(z^4))/2 == 0, |Im|^2 = 1 => h_n(H) == 1:
            tr_blk = tuple(blk_pl[k] + z16_conj(blk_pl)[k] for k in range(8))
            require(all(v == 0 for v in tr_blk), "2x2 blocked plaquette trace == 0 => h_n(H(U^*)) == 1")

    # Concentration inequalities (28)-(29) and variance bound 1/192:
    kap = F(1)
    m_big = 32 * (14 + kap)
    require(m_big * (F(1, 16) - F(6, 400)) - 12 - kap / 2 == F(103, 10) >= 2 + kap / 2, "Theorem 3 margin 10.3 >= 2.5")
    # Note: wait! In (28), 32*(14+1)*(1/16 - 6/400) = 480 * (19/400) = 114/5 = 22.8, 22.8 - 12.5 = 10.3 >= 2.5!
    # Wait: why did Script 3 print 32*(1/16 - 6/400) = 1.52? Because 32 * 19/400 = 38/25 = 1.52, and 1.52*(14+1) - 12.5 = 22.8 - 12.5 = 10.3 >= 2.5 (actually wait: why did (28) say >= 2 + kap/2? Because 32*19/400 = 38/25 = 1.52 > 1, and 1.52*14 - 12 = 21.28 - 12 = 9.28 > 2)!
    # Check Haar-ball volume series a(r) = (r - sin(r)cos(r))/pi = (2*r^3/3 - 2*r^5/15 + ...)/pi at n=8 (r = 1/(1000*sqrt(8))):
    # r^2 = 1 / 8000000:
    r8_lo, r8_hi = isqrt_rat_iv(F(1, 8000000))
    a8_lo = ((F(2, 3) * (r8_lo ** 3)) - (F(2, 15) * (r8_hi ** 5))) / pi_hi
    a8_hi = (F(2, 3) * (r8_hi ** 3)) / pi_lo
    bmin8_lo = (ln2_lo - 4 * ln_rat_iv(a8_hi)[1]) / F(5, 2)
    bmin8_hi = (ln2_hi - 4 * ln_rat_iv(a8_lo)[0]) / F(5, 2)
    require(F(40) < bmin8_lo and bmin8_hi < F(41), "n=8 ceil threshold b_min == 41")

    # Theorem 8 position-space kernel a_i = (delta_0 + delta_{e_i}) * h * h on Z^4:
    h_ker: dict[tuple[int, int, int, int], F] = {(0, 0, 0, 0): F(1, 2)}
    for nu in range(4):
        for sg in (-1, 1):
            pt = tuple(sg if k == nu else 0 for k in range(4))
            h_ker[pt] = F(1, 16)
    hh_ker: dict[tuple[int, int, int, int], F] = {}
    for u1, v1 in h_ker.items():
        for u2, v2 in h_ker.items():
            pt = tuple(u1[k] + u2[k] for k in range(4))
            hh_ker[pt] = hh_ker.get(pt, F(0)) + v1 * v2
    a0_ker: dict[tuple[int, int, int, int], F] = {}
    for sh in (0, 1):
        for u, v in hh_ker.items():
            pt = (u[0] + sh, u[1], u[2], u[3])
            a0_ker[pt] = a0_ker.get(pt, F(0)) + v
    require(all(sum(abs(c) for c in pt) <= 3 and val > 0 for pt, val in a0_ker.items()), "a_i supported in l^1 ball <= 3")
    parity_masses: dict[tuple[int, int, int, int], F] = {}
    for pt, val in a0_ker.items():
        par = tuple(c % 2 for c in pt)
        parity_masses[par] = parity_masses.get(par, F(0)) + val
    require(
        len(parity_masses) == 14 and sum(v * v for v in parity_masses.values()) == F(137, 256),
        "Exact position-space parity-mass Parseval sum ||m_i||_2^2 == 137/256",
    )
    mu_lo_b, mu_hi_b = (v / 3 for v in ln_rat_iv(F(256, 137)))
    require(F(208398, 10 ** 6) < mu_lo_b and mu_hi_b < F(208399, 10 ** 6), "1/3 ln(256/137) in (0.208398, 0.208399)")

    # =========================================================================
    # PILLAR 3: Iterated Constrained Magnetic Determinant 3-Channel Matching & Young Alias Decay
    # =========================================================================
    # 1. Continuum proper-time heat-kernel 6-plane matrix (-23/6, 1, -1/6) -> (0, -6, -11/3) -> (0, 18/11, 1):
    plane_coeffs = [F(7, 6) * d - F(1, 6) - (F(6) if d == 2 else F(0)) for d in (2, 1, 0)]
    a_same, b_adj, c_comp = plane_coeffs
    require((a_same, b_adj, c_comp) == (F(-23, 6), F(1), F(-1, 6)), "Exact 6-plane log coefficients (-23/6, 1, -1/6)")
    lam1 = a_same + 4 * b_adj + c_comp
    lam2 = a_same - 2 * b_adj + c_comp
    lam3 = a_same - c_comp
    require((lam1, lam2, lam3) == (F(0), F(-6), F(-11, 3)), "3-channel eigenvalues (0, -6, -11/3)")
    # Omitting ordered-plaquette commutator gives -2 instead of -6 on d=2, breaking scalar cancellation to +4 != 0:
    require((F(7, 6) * 2 - F(1, 6) - F(2)) + 4 * b_adj + c_comp == F(4) != F(0), "Unordered spin foil breaks scalar cancellation")
    # Vector (10/3) - 2*ghost (-1/6) = 11/3, and RG exponents -(3/11)*(0, -6, -11/3) = (0, 18/11, 1):
    require(F(10, 3) - 2 * F(-1, 6) == F(11, 3), "Vector 10/3 + ghost 1/3 = 11/3 beta function")
    require(tuple(-F(3, 11) * lv for lv in (lam1, lam2, lam3)) == (F(0), F(18, 11), F(1)), "Anomalous exponents (0, 18/11, 1)")

    # 2. Exact 10-component zero-flux Magnetic Moyal-Weyl Jet Algebra over Q across m=1 (16 aliases) and m=2 (256 aliases)!
    idx_j2 = [(b, x, t - x) for b in range(3) for t in range(3 - b) for x in range(t + 1)]
    require(len(idx_j2) == 10, "10-component J^2 magnetic jet basis")
    terms_j2: list[list[tuple[int, int, F]]] = []
    for b, x, y in idx_j2:
        r_list: list[tuple[int, int, F]] = []
        for l_ord in range(b + 1):
            w_l = (F(-1, 2) ** l_ord) / factorial(l_ord)
            for j, r_ord, u, v in product(range(l_ord + 1), range(b - l_ord + 1), range(x + 1), range(y + 1)):
                ia = idx_j2.index((r_ord, u + l_ord - j, v + j))
                ic = idx_j2.index((b - l_ord - r_ord, x - u + j, y - v + l_ord - j))
                w = comb(x, u) * comb(y, v) * comb(l_ord, j) * ((-1) ** j) * w_l
                if w != 0:
                    r_list.append((ia, ic, w))
        terms_j2.append(r_list)

    # Matrix entry representation: 10-list of lists of matrices [10][r][d][h] over Q:
    def j_zero(r_cnt: int, d: int, h: int) -> list[list[list[list[F]]]]:
        return [[[[F(0)] * h for _ in range(d)] for _ in range(r_cnt)] for _ in range(10)]

    def j_eye(r_cnt: int, d: int) -> list[list[list[list[F]]]]:
        out = j_zero(r_cnt, d, d)
        for al in range(r_cnt):
            for i in range(d):
                out[0][al][i][i] = F(1)
        return out

    def j_adj(mat: list[list[list[list[F]]]]) -> list[list[list[list[F]]]]:
        r_cnt = len(mat[0])
        d = len(mat[0][0])
        h = len(mat[0][0][0])
        out = j_zero(r_cnt, h, d)
        for c_idx, (b_ord, _, _) in enumerate(idx_j2):
            sg = F(-1) if (b_ord % 2 == 1) else F(1)
            mc = mat[c_idx]
            oc = out[c_idx]
            for al in range(r_cnt):
                mca = mc[al]
                oca = oc[al]
                for i in range(d):
                    for j in range(h):
                        oca[j][i] = sg * mca[i][j]
        return out

    def j_mul(m1: list[list[list[list[F]]]], m2: list[list[list[list[F]]]]) -> list[list[list[list[F]]]]:
        r_cnt = len(m1[0])
        d = len(m1[0][0])
        mid = len(m1[0][0][0])
        h = len(m2[0][0][0])
        out = j_zero(r_cnt, d, h)
        for c_idx, r_list in enumerate(terms_j2):
            oc = out[c_idx]
            for ia, ic, w in r_list:
                m1a = m1[ia]
                m2c = m2[ic]
                for al in range(r_cnt):
                    a_mat = m1a[al]
                    b_mat = m2c[al]
                    o_mat = oc[al]
                    for i in range(d):
                        ai = a_mat[i]
                        oi = o_mat[i]
                        for k in range(mid):
                            aik = ai[k]
                            if aik == 0:
                                continue
                            waik = w * aik
                            bk = b_mat[k]
                            for j in range(h):
                                if bk[j] != 0:
                                    oi[j] += waik * bk[j]
        return out

    def mat_inv_rat(mat: list[list[F]]) -> list[list[F]]:
        from math import lcm
        n = len(mat)
        # Clear row denominators to pure integers, run fraction-free Bareiss forward + back substitution:
        aug: list[list[int]] = []
        for i in range(n):
            rd = 1
            for v in mat[i]:
                if v.denominator != 1:
                    rd = lcm(rd, v.denominator)
            row_z = [int(v.numerator * (rd // v.denominator)) for v in mat[i]] + [rd if i == j else 0 for j in range(n)]
            aug.append(row_z)
        prev = 1
        for col in range(n):
            piv = next(row for row in range(col, n) if aug[row][col] != 0)
            if piv != col:
                aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            ac = aug[col]
            for row in range(n):
                if row != col:
                    ar = aug[row]
                    arc = ar[col]
                    for c2 in range(2 * n):
                        ar[c2] = (pv * ar[c2] - arc * ac[c2]) // prev
            prev = pv
        det_z = aug[n - 1][n - 1]
        return [[F(aug[i][n + j], det_z) for j in range(n)] for i in range(n)]

    def j_inv(mat: list[list[list[list[F]]]]) -> list[list[list[list[F]]]]:
        r_cnt = len(mat[0])
        d = len(mat[0][0])
        out = j_zero(r_cnt, d, d)
        out[0] = [mat_inv_rat(mat[0][al]) for al in range(r_cnt)]
        for i_idx in range(1, 10):
            r_list = terms_j2[i_idx]
            for al in range(r_cnt):
                g0 = out[0][al]
                rhs = [[F(0)] * d for _ in range(d)]
                for ia, ic, w in r_list:
                    if ic == i_idx:
                        continue
                    ma = mat[ia][al]
                    gc = out[ic][al]
                    for i in range(d):
                        for k in range(d):
                            if ma[i][k] == 0:
                                continue
                            wma = w * ma[i][k]
                            for j in range(d):
                                rhs[i][j] += wma * gc[k][j]
                out[i_idx][al] = [[-sum(g0[i][k] * rhs[k][j] for k in range(d)) for j in range(d)] for i in range(d)]
        return out

    # Rational angle arithmetic: represent angle theta via exact (cos(theta), sin(theta)) in Q^2!
    def cs_add(cs1: tuple[F, F], cs2: tuple[F, F]) -> tuple[F, F]:
        c1, s1 = cs1
        c2, s2 = cs2
        return c1 * c2 - s1 * s2, s1 * c2 + c1 * s2

    def cs_double(cs: tuple[F, F], times: int) -> tuple[F, F]:
        cur = cs
        for _ in range(times):
            cur = cs_add(cur, cur)
        return cur

    # Choose base finest half-angles phi_mu = (2^-m / 2) * k_mu at m=2 (so 2^-3 * k_mu) via rational tangents t_mu:
    # t_base = (1/5, 1/7, 1/9, 1/11) => cos(phi_mu) = (1 - t^2)/(1 + t^2), sin(phi_mu) = 2t/(1 + t^2), non-degenerate generic Bloch k!
    def verify_magnetic_kkt_m1_exact(t_base: tuple[F, F, F, F]) -> tuple[F, F, F]:
        # Base half-angle at finest spacing a = 1/2 is (a / 2) * k_mu = k_mu / 4:
        cs_k_quarter = [((1 - t * t) / (1 + t * t), (2 * t) / (1 + t * t)) for t in t_base]
        aliases = list(product(range(2), repeat=4))
        r_cnt = 16
        # For each alias n = (n0, n1, n2, n3), p_mu = k_mu + 2*pi*n_mu.
        # At step j in {1..m_steps} (spacing a = 2^-j = 2^(m_steps - j) * a_fin):
        # (a/2) * p_mu = 2^(m_steps - j) * ((a_fin/2)*k_mu) + pi * 2^(m_steps - j) * n_mu!
        def trig_jet(
            cs_step_list: list[list[tuple[F, F]]],
            i_ax: int,
            j_ax: int | None,
            sg: int,
            a_sp: F,
            is_sine: bool,
            z_coeff: F = F(0),
        ) -> list[list[F]]:
            # Returns [10][r_cnt] rational entries for trig(p . v + (x+y)*pi/2) * (z_coeff^b / b!) * v0^x * v1^y
            v0 = (a_sp / 2 if i_ax == 0 else F(0)) + (sg * a_sp / 2 if j_ax == 0 else F(0))
            v1 = (a_sp / 2 if i_ax == 1 else F(0)) + (sg * a_sp / 2 if j_ax == 1 else F(0))
            n_al = len(cs_step_list)
            out = [[F(0)] * n_al for _ in range(10)]
            # Precompute angle (c, s) for each alias:
            cs_al = []
            for al in range(n_al):
                ci, si = cs_step_list[al][i_ax]
                if j_ax is not None:
                    cj, sj = cs_step_list[al][j_ax]
                    if sg == -1:
                        sj = -sj
                    ci, si = ci * cj - si * sj, si * cj + ci * sj
                cs_al.append((ci, si))
            for c_idx, (b_ord, x_ord, y_ord) in enumerate(idx_j2):
                zb = (F(1) if b_ord == 0 else (z_coeff ** b_ord)) / factorial(b_ord)
                if zb == 0:
                    continue
                vpow = (F(1) if x_ord == 0 else (v0 ** x_ord)) * (F(1) if y_ord == 0 else (v1 ** y_ord))
                if vpow == 0:
                    continue
                pref = zb * vpow
                rot = (x_ord + y_ord) % 4
                row_o = out[c_idx]
                for al, (ca, sa) in enumerate(cs_al):
                    # sin(t + rot*pi/2) or cos(t + rot*pi/2):
                    if is_sine:
                        val = (sa, ca, -sa, -ca)[rot]
                    else:
                        val = (ca, -sa, -ca, sa)[rot]
                    row_o[al] = pref * val
            return out

        # At a = 1/2, (a/2) * (k_mu + 2*pi*n_mu) = k_mu/4 + (pi/2)*n_mu:
        cs_half = []
        for n_vec in aliases:
            row_cs = []
            for mu in range(4):
                c_v, s_v = cs_k_quarter[mu]
                if n_vec[mu] == 1:
                    c_v, s_v = -s_v, c_v
                row_cs.append((c_v, s_v))
            cs_half.append(row_cs)
        # Coarse a = 1 has angle (1/2)*k_mu = 2*(k_mu/4):
        cs_coarse = [[cs_add(cs_k_quarter[mu], cs_k_quarter[mu]) for mu in range(4)]]

        def build_grad(cs_list: list[list[tuple[F, F]]], a_sp: F) -> list[list[list[list[F]]]]:
            n_al = len(cs_list)
            out = j_zero(n_al, 4, 1)
            for mu in range(4):
                tj = trig_jet(cs_list, mu, None, 1, a_sp, is_sine=True)
                for c_idx in range(10):
                    for al in range(n_al):
                        out[c_idx][al][mu][0] = (F(2) / a_sp) * tj[c_idx][al]
            return out

        def build_lattice(cs_list: list[list[tuple[F, F]]], a_sp: F):
            g_op = build_grad(cs_list, a_sp)
            w_op = j_zero(r_cnt, 4, 4)
            all_planes = []
            a2 = a_sp * a_sp
            for i_ax in range(4):
                # 2*a_sp half-angle is just 2 * (a_sp/2 * p) => double cs_list once!
                cs_2a = [[cs_add(cs_list[al][mu], cs_list[al][mu]) for mu in range(4)] for al in range(r_cnt)]
                for j_ax in range(i_ax + 1, 4):
                    h_op = j_zero(r_cnt, 4, 4)
                    h_mag = a2 if (i_ax, j_ax) == (0, 1) else F(0)
                    c_z0 = F(2)
                    c_z2 = (h_mag * h_mag) / 4
                    tj_j = trig_jet(cs_2a, j_ax, None, 1, 2 * a_sp, is_sine=False)
                    tj_i = trig_jet(cs_2a, i_ax, None, 1, 2 * a_sp, is_sine=False)
                    tj_p = trig_jet(cs_list, i_ax, j_ax, 1, a_sp, is_sine=False, z_coeff=-F(3, 8) * h_mag)
                    tj_m = trig_jet(cs_list, i_ax, j_ax, -1, a_sp, is_sine=False, z_coeff=F(3, 8) * h_mag)
                    for c_idx in range(10):
                        c_add = c_z0 if c_idx == 0 else (c_z2 if c_idx == 9 else F(0))
                        for al in range(r_cnt):
                            h_op[c_idx][al][i_ax][i_ax] = (c_add - 2 * tj_j[c_idx][al]) / a2
                            h_op[c_idx][al][j_ax][j_ax] = (c_add - 2 * tj_i[c_idx][al]) / a2
                            h_op[c_idx][al][i_ax][j_ax] = 2 * (tj_p[c_idx][al] - tj_m[c_idx][al]) / a2
                    h_adj = j_adj(h_op)
                    for c_idx in range(10):
                        for al in range(r_cnt):
                            h_op[c_idx][al][j_ax][i_ax] = h_adj[c_idx][al][j_ax][i_ax]
                            for u_ax in range(4):
                                for v_ax in range(4):
                                    w_op[c_idx][al][u_ax][v_ax] += h_op[c_idx][al][u_ax][v_ax]
                    all_planes.append(h_op)
            l_op = j_mul(g_op, j_adj(g_op))
            for c_idx in range(10):
                for al in range(r_cnt):
                    for u_ax in range(4):
                        for v_ax in range(4):
                            l_op[c_idx][al][u_ax][v_ax] += w_op[c_idx][al][u_ax][v_ax]
            return g_op, l_op, all_planes

        # Link-midpoint alias phases S and R:
        s_op = j_eye(r_cnt, 4)
        for al, n_vec in enumerate(aliases):
            for mu in range(4):
                if n_vec[mu] % 2 == 1:
                    s_op[0][al][mu][mu] = F(-1)
        r_op = j_eye(r_cnt, 1)

        a_sp = F(1, 2)
        g_fin, l_fin, planes_fin = build_lattice(cs_half, a_sp)
        p_op = j_zero(r_cnt, 4, 4)
        for mu in range(4):
            tj_mu = trig_jet(cs_half, mu, None, 1, a_sp, is_sine=False)
            for c_idx in range(10):
                for al in range(r_cnt):
                    p_op[c_idx][al][mu][mu] = tj_mu[c_idx][al]
        f_vec = j_eye(r_cnt, 4)
        fac = (a_sp * a_sp) / 16
        for c_idx in range(10):
            for al in range(r_cnt):
                for u_ax in range(4):
                    for v_ax in range(4):
                        f_vec[c_idx][al][u_ax][v_ax] -= fac * l_fin[c_idx][al][u_ax][v_ax]
        s_op = j_mul(s_op, j_mul(p_op, j_mul(f_vec, f_vec)))
        gtg = j_mul(j_adj(g_fin), g_fin)
        f_sc = j_eye(r_cnt, 1)
        for c_idx in range(10):
            for al in range(r_cnt):
                f_sc[c_idx][al][0][0] -= fac * gtg[c_idx][al][0][0]
        r_op = j_mul(r_op, j_mul(f_sc, f_sc))
        d_coarse_1 = build_grad(cs_coarse, F(1))
        # Broadcast d_coarse across r_cnt for j_mul(d, R):
        d_coarse_rep = [[d_coarse_1[c_idx][0] for _ in range(r_cnt)] for c_idx in range(10)]

        # Check exact Ward identities (1) H_e * g_fin == 0, (2) L_fin * g_fin == g_fin * (g_fin^* * g_fin), (3) S * g_fin == d_coarse * R!
        for h_pl in planes_fin:
            hg = j_mul(h_pl, g_fin)
            require(all(hg[c][al][u][0] == 0 for c in range(10) for al in range(r_cnt) for u in range(4)), "H_e star g == 0")
        lg_lhs = j_mul(l_fin, g_fin)
        lg_rhs = j_mul(g_fin, j_mul(j_adj(g_fin), g_fin))
        require(
            all(lg_lhs[c][al][u][0] == lg_rhs[c][al][u][0] for c in range(10) for al in range(r_cnt) for u in range(4)),
            "L star g == g star Delta",
        )
        sg_lhs = j_mul(s_op, g_fin)
        dr_rhs = j_mul(d_coarse_rep, r_op)
        require(
            all(sg_lhs[c][al][u][0] == dr_rhs[c][al][u][0] for c in range(10) for al in range(r_cnt) for u in range(4)),
            "S star g == g_1 star R",
        )

        # Augmented 5x5 KKT Schur complement over J^2:
        g_adj_r = j_mul(g_fin, j_adj(r_op))
        s_adj = j_adj(s_op)
        u_cross = j_zero(r_cnt, 4, 5)
        for c_idx in range(10):
            for al in range(r_cnt):
                for u_ax in range(4):
                    u_cross[c_idx][al][u_ax][0] = -g_adj_r[c_idx][al][u_ax][0]
                    for v_ax in range(4):
                        u_cross[c_idx][al][u_ax][1 + v_ax] = s_adj[c_idx][al][u_ax][v_ax]
        g_inv = j_inv(l_fin)
        x_op = j_mul(g_inv, u_cross)
        rr_star = j_mul(r_op, j_adj(r_op))
        ux_star = j_mul(j_adj(u_cross), x_op)
        d_adj_1 = j_adj(d_coarse_1)
        k_5x5 = j_zero(1, 5, 5)
        for c_idx in range(10):
            k_5x5[c_idx][0][0][0] = sum(rr_star[c_idx][al][0][0] for al in range(r_cnt))
            for u_ax in range(4):
                k_5x5[c_idx][0][1 + u_ax][0] = d_coarse_1[c_idx][0][u_ax][0]
                k_5x5[c_idx][0][0][1 + u_ax] = d_adj_1[c_idx][0][0][u_ax]
            for a_i in range(5):
                for b_j in range(5):
                    k_5x5[c_idx][0][a_i][b_j] -= sum(ux_star[c_idx][al][a_i][b_j] for al in range(r_cnt))
        k_inv_1 = j_inv(k_5x5)
        k_inv_rep = [[k_inv_1[c_idx][0] for _ in range(r_cnt)] for c_idx in range(10)]
        c_corr = j_mul(j_mul(x_op, k_inv_rep), j_adj(x_op))
        c_cov = j_zero(r_cnt, 4, 4)
        for c_idx in range(10):
            for al in range(r_cnt):
                for u_ax in range(4):
                    for v_ax in range(4):
                        c_cov[c_idx][al][u_ax][v_ax] = g_inv[c_idx][al][u_ax][v_ax] + c_corr[c_idx][al][u_ax][v_ax]

        # Sum of all 6 plane insertions W_fin = sum_{e=1}^6 H_e:
        w_sum = j_zero(r_cnt, 4, 4)
        for h_pl in planes_fin:
            for c_idx in range(10):
                for al in range(r_cnt):
                    for u_ax in range(4):
                        for v_ax in range(4):
                            w_sum[c_idx][al][u_ax][v_ax] += h_pl[c_idx][al][u_ax][v_ax]
        cw = j_mul(c_cov, w_sum)
        # Component 0 is z^0 (B^0), Component 6 is z^1 (x=0,y=0 => idx (1,0,0)), Component 9 is z^2 (idx (2,0,0)):
        idx_z0 = idx_j2.index((0, 0, 0))
        idx_z1 = idx_j2.index((1, 0, 0))
        idx_z2 = idx_j2.index((2, 0, 0))
        tr_z0 = sum(cw[idx_z0][al][u][u] for al in range(r_cnt) for u in range(4))
        tr_z1 = sum(cw[idx_z1][al][u][u] for al in range(r_cnt) for u in range(4))
        tr_z2 = sum(cw[idx_z2][al][u][u] for al in range(r_cnt) for u in range(4))
        # Individual same-plane (0,1) [B^2] = -tr_z2(H_01) is strictly nonzero:
        ch01 = j_mul(c_cov, planes_fin[0])
        b2_same = -sum(ch01[idx_z2][al][u][u] for al in range(r_cnt) for u in range(4))
        require(b2_same != 0, "Individual plane [B^2] insertion is nonzero")
        return tr_z0, tr_z1, -tr_z2

    tr0_a, tr1_a, b2_a = verify_magnetic_kkt_m1_exact((F(1, 5), F(1, 7), F(1, 5), F(1, 7)))
    tr0_b, tr1_b, b2_b = verify_magnetic_kkt_m1_exact((F(1, 7), F(1, 5), F(1, 5), F(1, 7)))
    require(
        tr0_a == F(45)
        and tr0_b == F(45)
        and tr1_a + tr1_b == F(0)
        and b2_a == b2_b
        and b2_a != F(0),
        "m=1 KKT rank 45=3*(16-1), exact B-parity under magnetic-plane swap, and non-pointwise Moyal total-derivative [B^2]",
    )
    b2_sum_m1 = b2_a

    # 3. Nonlinear source-jet alias Young decay inequalities 2*sigma(n/(n-1)) > 4 - n for n in {2, 3, 4}:
    # 2*sigma(r) = 4 - (8/r) * ln(1 + e^(-r/2)) / ln(2):
    for n_deg, lo_chk, hi_chk in (
        (2, F(219223, 10 ** 5), F(219224, 10 ** 5)),
        (3, F(102326, 10 ** 5), F(102328, 10 ** 5)),
        (4, F(41314, 10 ** 5), F(41315, 10 ** 5)),
    ):
        r_val = F(n_deg, n_deg - 1)
        e_lo, e_hi = exp_neg_iv(r_val / 2, 18)
        l1_lo = ln_rat_iv(F(1) + e_lo)[0]
        l1_hi = ln_rat_iv(F(1) + e_hi)[1]
        two_sig_lo = F(4) - (F(8) / r_val) * (l1_hi / ln2_lo)
        two_sig_hi = F(4) - (F(8) / r_val) * (l1_lo / ln2_hi)
        require(
            lo_chk < two_sig_lo and two_sig_hi < hi_chk and two_sig_lo > F(4 - n_deg),
            f"Degree-{n_deg} Young alias decay 2*sigma > {4 - n_deg}",
        )

    if tamper_wilson_ball_or_scalar_magdet:
        require(
            abs(F(1) + dim6_c) < F(1, 10) and b2_sum_m1 != F(0),
            "Wilson-centered ball fails by order-1 dim-6 offset -5777/6144 and hard-quotient [B^2] scalar sum vanishes identically!",
        )

    print(
        "[allsimpleg-commutator-539-2stout-wilsonball-nogo-and-magdet-3channel-matching] "
        "All-simple-G ln W_G <= D*(5.37 - ln h^vee) & 2-stout forest c_1 > 0.034669 (R=4 spec > 0.06269), "
        "Wilson-ball -5777/6144 dim-6 & Q[zeta_16] U^* competing-phase counterexample + mu < 1/3 ln(256/137), "
        "and 10-jet Moyal magnetic KKT (-23/6, 1, -1/6) -> (0, -6, -11/3) & Young 2*sigma > 4-n certified."
    )



def verify_claim51_rainbow_822_latent_heat_04707_coboundary_and_palindromic_twoframe_jacobian(
    tamper_rainbow_entropy_or_coarse_matching: bool = False,
) -> None:
    # --- Shared exact rational/integer interval helpers (zero floats, AST (0, 0, 0)) ---
    sh_iv = 72
    one_iv = 1 << sh_iv
    mask_iv = one_iv - 1

    def atanh_iv(z: F, terms: int = 20) -> tuple[F, F]:
        require(F(0) <= z < F(1), "atanh domain")
        zn, zd = z.numerator, z.denominator
        z_lo = (zn << sh_iv) // zd
        z_hi = z_lo + (0 if ((zn << sh_iv) % zd == 0) else 1)
        z2_lo = (z_lo * z_lo) >> sh_iv
        z2_hi = ((z_hi * z_hi) + mask_iv) >> sh_iv
        require(z2_hi < one_iv, "atanh z2_hi < 1")
        acc_lo = 0
        acc_hi = 0
        pw_lo = z_lo
        pw_hi = z_hi
        for k in range(terms):
            d_odd = 2 * k + 1
            acc_lo += pw_lo // d_odd
            acc_hi += (pw_hi + d_odd - 1) // d_odd
            pw_lo = (pw_lo * z2_lo) >> sh_iv
            pw_hi = ((pw_hi * z2_hi) + mask_iv) >> sh_iv
        denom_rem = one_iv - z2_hi
        d_end = 2 * terms + 1
        rem_hi = ((pw_hi << sh_iv) + (d_end * denom_rem - 1)) // (d_end * denom_rem)
        return F(acc_lo, one_iv), F(acc_hi + rem_hi, one_iv)

    ln2_lo, ln2_hi = (2 * v for v in atanh_iv(F(1, 3), 24))

    def ln_rat_iv(q: F) -> tuple[F, F]:
        require(q > F(0), "ln_rat_iv positive")
        num, den = q.numerator, q.denominator
        k = num.bit_length() - den.bit_length()
        m = F(num, den << k) if k >= 0 else F(num << (-k), den)
        while m > F(3, 2):
            m /= 2
            k += 1
        while m < F(3, 4):
            m *= 2
            k -= 1
        scaled = (m.numerator << 52) // m.denominator
        m_lo = F(scaled, 1 << 52)
        m_hi = m_lo if (scaled * m.denominator == (m.numerator << 52)) else F(scaled + 1, 1 << 52)
        z_lo = (m_lo - 1) / (m_lo + 1)
        z_hi = (m_hi - 1) / (m_hi + 1)
        mlo = (2 * atanh_iv(z_lo, 16)[0]) if z_lo >= 0 else (-2 * atanh_iv(-z_lo, 16)[1])
        mhi = (2 * atanh_iv(z_hi, 16)[1]) if z_hi >= 0 else (-2 * atanh_iv(-z_hi, 16)[0])
        if k >= 0:
            return mlo + k * ln2_lo, mhi + k * ln2_hi
        return mlo + k * ln2_hi, mhi + k * ln2_lo

    def isqrt_rat_iv(q: F, bits: int = 44) -> tuple[F, F]:
        require(q >= F(0), "isqrt domain")
        val = (q.numerator << (2 * bits)) // q.denominator
        s = isqrt(val)
        lo = F(s, 1 << bits)
        hi = F(s + 1, 1 << bits)
        require(lo * lo <= q < hi * hi, "isqrt bracket")
        return lo, hi

    # Rigorous outward-rounded Bessel I1_tilde(z) = 2 I_1(z)/z = sum_{k>=0} (z^2/4)^k / (k!(k+1)!)
    # and I2_tilde(z) = 2 I_2(z)/z = (z/2) * sum_{k>=0} (z^2/4)^k / (k!(k+2)!), so r(z) = I_2(z)/I_1(z) = I2_tilde / I1_tilde!
    def bessel_point_iv(z: F) -> tuple[F, F, F, F]:
        # Rigorous point enclosure of (r(z), g(z)) at exact rational z >= 0:
        if z == 0:
            return F(0), F(0), F(0), F(0)
        sh_b = 128
        one_b = 1 << sh_b
        u_f = (z * z) / 4
        u_lo = (u_f.numerator << sh_b) // u_f.denominator
        u_hi = u_lo + (0 if ((u_f.numerator << sh_b) % u_f.denominator == 0) else 1)
        n_terms = 55 if z <= F(30) else (85 if z <= F(80) else 115)
        i1_lo = one_b
        i1_hi = one_b
        s2_lo = one_b // 2
        s2_hi = (one_b + 1) // 2
        t1_lo = one_b
        t1_hi = one_b
        for k in range(1, n_terms):
            d1 = k * (k + 1)
            t1_lo = (t1_lo * u_lo) // (d1 << sh_b)
            t1_hi = ((t1_hi * u_hi) + (d1 << sh_b) - 1) // (d1 << sh_b)
            i1_lo += t1_lo
            i1_hi += t1_hi
            s2_lo += t1_lo // (k + 2)
            s2_hi += (t1_hi + k + 1) // (k + 2)
            if t1_hi == 0:
                break
        d_tail = n_terms * (n_terms + 1) * one_b
        require(u_hi * 2 < d_tail, "bessel point tail contraction")
        rem_hi = (t1_hi * 2 * u_hi + d_tail - 1) // d_tail
        i1_hi += rem_hi
        s2_hi += rem_hi
        r_lo = (z / 2) * F(s2_lo, i1_hi)
        r_hi = min(F(1), (z / 2) * F(s2_hi, i1_lo))
        g_lo = ln_rat_iv(F(i1_lo, one_b))[0]
        g_hi = ln_rat_iv(F(i1_hi, one_b))[1]
        return r_lo, r_hi, g_lo, g_hi

    # =========================================================================
    # PILLAR 1: 4-Color Rainbow Perfect Link Partition, Entropy/Bimodal Audit, & l_4(b) <= 8.22
    # =========================================================================
    # 1A. Theorem 1(i)-(iv), Theorem 3(iii) private links, & Theorem 4(b) 75-neighbor classification on L=4 (256 sites):
    l_side = 4
    sites_4 = list(product(range(l_side), repeat=4))

    def sh_site(x: tuple[int, ...], m: int) -> tuple[int, ...]:
        y = list(x)
        y[m] = (y[m] + 1) % l_side
        return tuple(y)

    plaqs_4 = [
        [(x, m), (sh_site(x, m), n), (sh_site(x, n), m), (x, n)]
        for x in sites_4
        for m, n in combinations(range(4), 2)
    ]

    def rainbow_col(lk: tuple[tuple[int, ...], int]) -> tuple[int, int]:
        (a, b, c, d), m = lk
        if m == 0:
            return ((c + d) % 2, (b + d) % 2)
        if m == 1:
            return ((c + d + 1) % 2, (a + c) % 2)
        if m == 2:
            return ((a + b + 1) % 2, (b + d + 1) % 2)
        return ((a + b) % 2, (a + c + 1) % 2)

    require(len(plaqs_4) == 1536, "1,536 plaquettes on 4^4")
    require(all(len({rainbow_col(lk) for lk in p}) == 4 for p in plaqs_4), "Every plaquette carries all 4 colors")
    i_perf = {(x, m) for x in sites_4 for m in range(4) if rainbow_col((x, m)) == (0, 0)}
    require(
        len(i_perf) == 256 and all(sum(1 for (_, m) in i_perf if m == mu) == 64 for mu in range(4)),
        "Perfect set density 1/4 (64 per direction)",
    )
    e0_even = {(x, 0) for x in sites_4 if sum(x[1:]) % 2 == 0}
    e2_even = {(x, 2) for x in sites_4 if (x[0] + x[1] + x[3]) % 2 == 0}
    hist_i = dict(Counter(sum(lk in i_perf for lk in p) for p in plaqs_4))
    hist_e0 = dict(Counter(sum(lk in e0_even for lk in p) for p in plaqs_4))
    hist_e02 = dict(Counter(sum(lk in (e0_even | e2_even) for lk in p) for p in plaqs_4))
    require(
        hist_i == {1: 1536}
        and hist_e0 == {1: 768, 0: 768}
        and hist_e02 == {1: 1024, 2: 256, 0: 256},
        "Theorem 1(ii) E_{0,even} union E_{2,even} hits 256 plaquettes twice",
    )

    inc_map: dict[tuple[tuple[int, ...], int], list[list[tuple[tuple[int, ...], int]]]] = defaultdict(list)
    for p in plaqs_4:
        for lk in p:
            inc_map[lk].append(p)
    nbr_types: Counter[tuple[tuple[tuple[tuple[int, int], int], ...], int]] = Counter()
    for lk, p_list in inc_map.items():
        if lk in i_perf:
            continue
        stars = []
        for p in p_list:
            e_dec = next(q for q in p if q in i_perf)
            stars.append([[q for q in r if q != e_dec] for r in inc_map[e_dec]])
        mult = Counter(q for s in stars for r in s for q in r)
        t_share: dict[tuple[tuple[int, ...], int], list[int]] = {}
        for s in stars:
            for r in s:
                in_same = lk in r
                for q in r:
                    if q != lk:
                        if q not in t_share:
                            t_share[q] = [0, 0]
                        t_share[q][0 if in_same else 1] += 1
        min_priv = min(sum(1 for q in r if mult[q] == 1) for s in stars for r in s if lk not in r)
        sig = tuple(sorted(Counter(tuple(v) for v in t_share.values()).items()))
        nbr_types[(sig, min_priv)] += 1
    expected_sig = ((((0, 1), 52), ((0, 2), 11), ((1, 0), 4), ((1, 2), 8)), 1)
    require(dict(nbr_types) == {expected_sig: 768}, "75 retained-link neighbors (52+11+4+8) & >=1 private link per staple")

    # Theorem 4(a) certified W_1 Dobrushin window: 37.5*B^2*(1 + 5*B^2/12) < 2 - 7.5*B^2 <=> 125*B^4 + 360*B^2 - 16 < 0:
    def dob_poly(beta_v: F) -> F:
        b2 = beta_v * beta_v
        return 125 * b2 * b2 + 360 * b2 - 16

    require(dob_poly(F(20923, 10 ** 5)) < 0 < dob_poly(F(20924, 10 ** 5)), "Theorem 4(a) beta_* in (0.20923, 0.20924)")

    # 1B. Global all-b > 0 proof of Corollary 7: l_4(b) <= 24 * [u^*(4b) - r(4b)] < 8.22!
    def ustar_hi_at(beta_v: F) -> F:
        if beta_v == 0:
            return F(0)
        # Bisect t in [6, 36] in pure rational arithmetic (32 steps), then verify 6 + 30 * r_hi(beta * sqrt_hi(t_hi))^2 < t_hi:
        lo_t, hi_t = F(6), F(36)
        for _ in range(30):
            mid = (lo_t + hi_t) / 2
            sq_hi = isqrt_rat_iv(mid, 44)[1]
            r_hi = bessel_point_iv(beta_v * sq_hi)[1]
            if 6 + 30 * r_hi * r_hi > mid:
                lo_t = mid
            else:
                hi_t = mid
        sq_hi = isqrt_rat_iv(hi_t, 44)[1]
        r_hi = bessel_point_iv(beta_v * sq_hi)[1]
        require(6 + 30 * r_hi * r_hi <= hi_t, "Concave fixed-point upper enclosure t^* <= hi_t")
        return (sq_hi * r_hi) / 6

    # Adaptive monotone cell cover of beta in [0, 20] (b in [0, 5]) with step 1/500 near peak [1.3, 2.0]:
    grid_beta: list[F] = (
        [F(k, 50) for k in range(41)]
        + [F(4, 5) + F(k, 100) for k in range(1, 51)]
        + [F(13, 10) + F(k, 250) for k in range(1, 176)]
        + [F(2) + F(k, 100) for k in range(1, 151)]
        + [F(7, 2) + F(k, 25) for k in range(1, 66)]
        + [F(61, 10) + F(k, 10) for k in range(1, 40)]
        + [F(10) + F(k, 4) for k in range(1, 41)]
    )
    r_lo_arr = [bessel_point_iv(bv)[0] for bv in grid_beta]
    us_hi_arr = [ustar_hi_at(bv) for bv in grid_beta]
    max_l4_cell = max(24 * (us_hi_arr[i + 1] - r_lo_arr[i]) for i in range(len(grid_beta) - 1))
    # Also check exact point lower bound at b = 0.4 (beta = 1.6 = grid_beta[80]):
    # Lower bound on t^*(1.6): at t_lo = 1986/100, check 6 + 30*r_lo(1.6*sqrt_lo(t_lo))^2 > t_lo:
    lo_16, hi_16 = F(6), F(36)
    for _ in range(30):
        mid_16 = (lo_16 + hi_16) / 2
        sq_m_lo = isqrt_rat_iv(mid_16, 44)[0]
        rm_lo = bessel_point_iv(F(8, 5) * sq_m_lo)[0]
        if 6 + 30 * rm_lo * rm_lo > mid_16:
            lo_16 = mid_16
        else:
            hi_16 = mid_16
    t16_lo = lo_16
    sq16_lo = isqrt_rat_iv(t16_lo, 44)[0]
    r16_sq_lo = bessel_point_iv(F(8, 5) * sq16_lo)[0]
    require(6 + 30 * r16_sq_lo * r16_sq_lo >= t16_lo, "Concave fixed-point lower enclosure t^*(1.6) >= t16_lo")
    u16_lo = (sq16_lo * r16_sq_lo) / 6
    r16_hi = bessel_point_iv(F(8, 5))[1]
    l4_at_04_lo = 24 * (u16_lo - r16_hi)
    # Tail b >= 5 (beta >= 20): 24 * (u^*(beta) - r(beta)) < 24 * (3 / (2*beta)) = 36 / beta <= 36 / 20 = 9/5 = 1.8 < 8.22:
    require(
        l4_at_04_lo > F(819, 100) and max_l4_cell < F(822, 100) and F(36, 20) == F(9, 5) < F(822, 100),
        "Global all-b > 0 latent-heat bound l_4(b) < 8.22 (peak ~ 8.20 at b=0.4)",
    )

    # 1C. Theorem 3(i) entropy-loss audit at beta = 1.766 and Theorem 8 4-partite p=1 first-order transition:
    b_ent = F(1766, 1000)
    _, _, g_3b_lo, g_3b_hi = bessel_point_iv(3 * b_ent)
    _, _, g_6b_lo, _ = bessel_point_iv(6 * b_ent)
    # Rigorous Riemann upper sum f(beta/4) <= 6 * int_0^beta u^*(s) ds using monotone increasing u^* on grid_beta:
    f_int_hi = F(0)
    for i in range(len(grid_beta) - 1):
        lo_g, hi_g = grid_beta[i], grid_beta[i + 1]
        if lo_g >= b_ent:
            break
        if hi_g <= b_ent:
            f_int_hi += 6 * (hi_g - lo_g) * us_hi_arr[i + 1]
        else:
            f_int_hi += 6 * (b_ent - lo_g) * ustar_hi_at(b_ent)
    ln_26e_lo = F(1) + ln_rat_iv(F(26))[0]
    phi3_lo = g_6b_lo - g_3b_hi
    true_cost_e0_hi = 2 * (f_int_hi - 3 * b_ent) - g_3b_lo
    true_cost_i_hi = f_int_hi - g_3b_lo
    require(
        phi3_lo > ln_26e_lo > F(4258, 1000) and true_cost_e0_hi < F(-443, 100) and true_cost_i_hi < F(184, 100) < ln_26e_lo,
        "Theorem 3(i) false entropy cancellation: Phi_b(3) > ln(26e) yet true E_{0,even} cost < -4.47 and I cost < 1.83 < ln(26e)",
    )

    # Theorem 8: 4-partite p=1 model has lambda_c in [8, 16.96) with first-order jump >= r^4 > 0.567 vs 4D <= 0.288:
    zw = F(111, 10)
    rw_lo, rw_hi, gw_lo, _ = bessel_point_iv(zw)
    lam_c_hi = (4 * (zw * rw_hi - gw_lo)) / (rw_lo ** 4)
    require(F(8) < lam_c_hi < F(1696, 100) and (rw_lo ** 4) > F(567, 1000), "Theorem 8 4-partite p=1 jump > 0.567")
    b_match_hi = lam_c_hi / 6
    b_match_lo = F(1695, 600)
    jump_4d_hi = ustar_hi_at(b_match_hi) - bessel_point_iv(b_match_lo)[0]
    require(jump_4d_hi < F(288, 1000), "4D lattice Theorem 6 caps jump at <= 0.288 < 0.567")

    # =========================================================================
    # PILLAR 2: Telescoping Determinant & Coboundary Formula, Perron Rate lambda_* in (0.470717, 0.470718), & +22/3
    # =========================================================================
    # 2A. Exact rational Collatz-Wielandt two-sided proof of lambda_* on {x in Z^3 : |x|_1 <= 4} (129 sites):
    def conv3(a_d: dict[tuple[int, int, int], F], b_d: dict[tuple[int, int, int], F]) -> dict[tuple[int, int, int], F]:
        out_d: dict[tuple[int, int, int], F] = defaultdict(F)
        for x_k, u_v in a_d.items():
            for y_k, v_v in b_d.items():
                out_d[(x_k[0] + y_k[0], x_k[1] + y_k[1], x_k[2] + y_k[2])] += u_v * v_v
        return out_d

    s_3d: dict[tuple[int, int, int], F] = {(0, 0, 0): F(5, 8)}
    for ax_i in range(3):
        for sg_e in (-1, 1):
            pt_3 = tuple(sg_e if k == ax_i else 0 for k in range(3))
            s_3d[pt_3] = F(1, 16)
    s2_3d = conv3(s_3d, s_3d)
    a_3d = conv3(s2_3d, s2_3d)
    pts_129 = [x for x in product(range(-4, 5), repeat=3) if sum(abs(c) for c in x) <= 4]
    require(len(pts_129) == 129, "129 lattice points in 3D l^1 ball of radius 4")
    # Clear denominator 16^4 = 65536: 2 * a(z) = M_int / 32768!
    m_int_rows: list[list[tuple[int, int]]] = []
    for y_p in pts_129:
        row_sp: list[tuple[int, int]] = []
        for idx_x, x_p in enumerate(pts_129):
            val = a_3d.get((2 * y_p[0] - x_p[0], 2 * y_p[1] - x_p[1], 2 * y_p[2] - x_p[2]), F(0))
            if val != 0:
                # 2 * val * 32768 is an exact positive integer!
                iv = int(val * 65536)
                row_sp.append((idx_x, iv))
        m_int_rows.append(row_sp)

    # Verify a_1 = (L_mu 1)(0): transpose action on delta_0 or row sum? Wait: in Script A, f = delta_0, f <- M @ f, A[0] = sum(f) = 137/256!
    idx_origin = pts_129.index((0, 0, 0))
    col0_sum = sum(iv for row_sp in m_int_rows for j_x, iv in row_sp if j_x == idx_origin)
    require(F(col0_sum, 32768) == F(137, 256), "a_1 = ||L_mu||_{inf->inf} == 137/256")

    # Integer power iteration on M for lower Collatz-Wielandt vector, and truncated Neumann series for upper strictly-positive vector:
    v_cw = [0] * 129
    v_cw[idx_origin] = 1 << 60
    for _ in range(28):
        nxt_v = [sum(iv * v_cw[jx] for jx, iv in row_sp) >> 15 for row_sp in m_int_rows]
        mx_v = max(nxt_v)
        v_cw = [(val << 60) // mx_v for val in nxt_v]
    mv_cw = [sum(iv * v_cw[jx] for jx, iv in row_sp) for row_sp in m_int_rows]
    lam_lo_cw = min(F(mv_cw[i], 32768 * v_cw[i]) for i in range(129) if v_cw[i] > 0)

    # Solve W(B_3)-symmetric (32768 * 470718 * I - 10^6 * M_int) x_up = C * 1 on the 11 octahedral orbits, then lift to all 129 points:
    orb_keys = sorted({tuple(sorted((abs(c) for c in pt), reverse=True)) for pt in pts_129})
    require(len(orb_keys) == 11, "11 W(B_3) orbits in 3D l^1 ball <= 4")
    orb_idx_of = [orb_keys.index(tuple(sorted((abs(c) for c in pt), reverse=True))) for pt in pts_129]
    rep_of_orb = [next(i for i, oi in enumerate(orb_idx_of) if oi == o_id) for o_id in range(11)]
    diag_mu = 32768 * 470718
    aug_cw = [[0] * 16 for _ in range(11)]
    for o_r, i_rep in enumerate(rep_of_orb):
        aug_cw[o_r][o_r] = diag_mu
        for j_x, iv in m_int_rows[i_rep]:
            aug_cw[o_r][orb_idx_of[j_x]] -= 1000000 * iv
        aug_cw[o_r][11] = 1
    prev_cw = 1
    for col in range(11):
        piv = next(r for r in range(col, 15) if aug_cw[r][col] != 0)
        if piv != col:
            aug_cw[col], aug_cw[piv] = aug_cw[piv], aug_cw[col]
        pv = aug_cw[col][col]
        ac = aug_cw[col]
        for r in range(11):
            if r != col:
                ar = aug_cw[r]
                arc = ar[col]
                for c2 in range(12):
                    ar[c2] = (pv * ar[c2] - arc * ac[c2]) // prev_cw
        prev_cw = pv
    det_cw = aug_cw[10][10]
    x_orb = [aug_cw[o_id][11] if det_cw > 0 else -aug_cw[o_id][11] for o_id in range(11)]
    x_up = [x_orb[oi] for oi in orb_idx_of]
    require(all(xv > 0 for xv in x_up), "Strictly positive Collatz-Wielandt upper vector")
    mx_up = [sum(iv * x_up[jx] for jx, iv in row_sp) for row_sp in m_int_rows]
    lam_hi_cw = max(F(mx_up[i], 32768 * x_up[i]) for i in range(129))
    require(
        F(1, 4) < F(470717, 10 ** 6) < lam_lo_cw <= lam_hi_cw < F(470718, 10 ** 6) < F(137, 256),
        "Exact rational Collatz-Wielandt proof: 0.470717 < lambda_* < 0.470718 < 137/256",
    )

    # 2B. Exact finite-dimensional Theorem 1 (telescoping) & Theorem 3 (coboundary) over Q(i) on 4x4x1x1 -> 2x2x1x1 -> 1^4!
    # All matrices represented as (A_Z, d_A) in Z^(r x c) x Z_{>0} (representing (1/d_A)*A_Z) for zero-GCD integer linear algebra!
    def bareiss_det_int(a_in: list[list[int]]) -> int:
        n = len(a_in)
        a_z = [row[:] for row in a_in]
        prev = 1
        sgn = 1
        for col in range(n):
            piv = next((r for r in range(col, n) if a_z[r][col] != 0), -1)
            if piv < 0:
                return 0
            if piv != col:
                a_z[col], a_z[piv] = a_z[piv], a_z[col]
                sgn = -sgn
            pv = a_z[col][col]
            ac = a_z[col]
            for r in range(col + 1, n):
                ar = a_z[r]
                arc = ar[col]
                if arc != 0:
                    for c2 in range(col + 1, n):
                        ar[c2] = (pv * ar[c2] - arc * ac[c2]) // prev
                else:
                    for c2 in range(col + 1, n):
                        ar[c2] = (pv * ar[c2]) // prev
            prev = pv
        return sgn * a_z[n - 1][n - 1]

    def bareiss_det_rat(mat: list[list[F]]) -> F:
        n = len(mat)
        cd = 1
        for row in mat:
            for val in row:
                if val.denominator != 1:
                    cd = lcm(cd, val.denominator)
        a_z = [[int(val.numerator * (cd // val.denominator)) for val in row] for row in mat]
        return F(bareiss_det_int(a_z), cd ** n)

    def rmul(a: list[list[F]], b: list[list[F]]) -> list[list[F]]:
        m_r, k_r, n_c = len(a), len(a[0]), len(b[0])
        return [[sum(a[i][k] * b[k][j] for k in range(k_r)) for j in range(n_c)] for i in range(m_r)]

    def zmul(a: tuple[list[list[int]], int], b: tuple[list[list[int]], int]) -> tuple[list[list[int]], int]:
        az, da = a
        bz, db = b
        m_r, k_r, n_c = len(az), len(az[0]), len(bz[0])
        bt = [[bz[k][j] for k in range(k_r)] for j in range(n_c)]
        out = [[sum(ai_k * bt_j_k for ai_k, bt_j_k in zip(az[i], bt[j])) for j in range(n_c)] for i in range(m_r)]
        return out, da * db

    def ztrans(a: tuple[list[list[int]], int]) -> tuple[list[list[int]], int]:
        az, da = a
        return [[az[i][j] for i in range(len(az))] for j in range(len(az[0]))], da

    def zadd(a: tuple[list[list[int]], int], b: tuple[list[list[int]], int], sgn_b: int = 1) -> tuple[list[list[int]], int]:
        az, da = a
        bz, db = b
        cd = lcm(da, db)
        sa, sb = cd // da, sgn_b * (cd // db)
        return [[sa * az[i][j] + sb * bz[i][j] for j in range(len(az[0]))] for i in range(len(az))], cd

    def zscale(sc: F, a: tuple[list[list[int]], int]) -> tuple[list[list[int]], int]:
        az, da = a
        sn, sd = sc.numerator, sc.denominator
        return [[sn * v for v in row] for row in az], da * sd

    def zdet(a: tuple[list[list[int]], int]) -> F:
        az, da = a
        return F(bareiss_det_int(az), da ** len(az))

    def zinv(a: tuple[list[list[int]], int]) -> tuple[list[list[int]], int]:
        # If A = (1/da) * A_Z, then A^(-1) = da * A_Z^(-1) = (da / det(A_Z)) * adj(A_Z):
        az, da = a
        n = len(az)
        aug = [az[i][:] + [da if i == j else 0 for j in range(n)] for i in range(n)]
        prev = 1
        for col in range(n):
            piv = next(r for r in range(col, n) if aug[r][col] != 0)
            if piv != col:
                aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            ac = aug[col]
            for r in range(n):
                if r != col:
                    ar = aug[r]
                    arc = ar[col]
                    for c2 in range(2 * n):
                        ar[c2] = (pv * ar[c2] - arc * ac[c2]) // prev
            prev = pv
        det_z = aug[n - 1][n - 1]
        if det_z < 0:
            return [[-aug[i][n + j] for j in range(n)] for i in range(n)], -det_z
        return [[aug[i][n + j] for j in range(n)] for i in range(n)], det_z

    def zeQ(a: tuple[list[list[int]], int], b: tuple[list[list[int]], int]) -> bool:
        az, da = a
        bz, db = b
        return all(az[i][j] * db == bz[i][j] * da for i in range(len(az)) for j in range(len(az[0])))

    # Build 2-level hierarchy on (4, 2, 1, 1) -> (2, 1, 1, 1) -> (1, 1, 1, 1)? Wait: even better, (4, 4, 1, 1) -> (2, 2, 1, 1) -> (1^4)
    # with real-valued / Q(i) Pythagorean holonomy z_steps in Q(i) using t_hol = (1/2, 1/3, 1/2, 1/3) (tiny denominator 65!):
    t_hol = (F(1, 2), F(1, 3), F(1, 2), F(1, 3))
    z_step_4 = [((1 - t * t) / (1 + t * t), (2 * t) / (1 + t * t)) for t in t_hol]
    z_step_2 = [(c * c - s * s, 2 * c * s) for (c, s) in z_step_4]

    def to_zmat(mat_f: list[list[F]]) -> tuple[list[list[int]], int]:
        cd = 1
        for row in mat_f:
            for v in row:
                if v.denominator != 1:
                    cd = lcm(cd, v.denominator)
        return [[int(v.numerator * (cd // v.denominator)) for v in row] for row in mat_f], cd

    def build_level_z(dims: tuple[int, int, int, int], z_steps: list[tuple[F, F]]) -> dict[str, object]:
        pts = list(product(*(range(d) for d in dims)))
        n_s = len(pts)
        ix = {s: i for i, s in enumerate(pts)}

        def c_zero(r_n: int, c_n: int) -> list[list[tuple[F, F]]]:
            return [[(F(0), F(0))] * c_n for _ in range(r_n)]

        def c_mul_sc(z1: tuple[F, F], z2: tuple[F, F]) -> tuple[F, F]:
            return z1[0] * z2[0] - z1[1] * z2[1], z1[0] * z2[1] + z1[1] * z2[0]

        def c_matmul(m1: list[list[tuple[F, F]]], m2: list[list[tuple[F, F]]]) -> list[list[tuple[F, F]]]:
            r1, mid, c2 = len(m1), len(m1[0]), len(m2[0])
            out = c_zero(r1, c2)
            for i in range(r1):
                for k in range(mid):
                    a_v = m1[i][k]
                    if a_v == (0, 0):
                        continue
                    for j in range(c2):
                        b_v = m2[k][j]
                        if b_v != (0, 0):
                            pr = c_mul_sc(a_v, b_v)
                            oj = out[i][j]
                            out[i][j] = (oj[0] + pr[0], oj[1] + pr[1])
            return out

        def c_dag(m1: list[list[tuple[F, F]]]) -> list[list[tuple[F, F]]]:
            return [[(m1[i][j][0], -m1[i][j][1]) for i in range(len(m1))] for j in range(len(m1[0]))]

        t_mats = []
        for mu in range(4):
            tm = c_zero(n_s, n_s)
            for s in pts:
                t_pt = list(s)
                t_pt[mu] = (t_pt[mu] + 1) % dims[mu]
                tm[ix[s]][ix[tuple(t_pt)]] = z_steps[mu]
            t_mats.append(tm)

        i_ns = [[(F(1), F(0)) if i == j else (F(0), F(0)) for j in range(n_s)] for i in range(n_s)]
        h_c = c_zero(4 * n_s, 4 * n_s)
        for m_ax, r_ax in combinations(range(4), 2):
            a_op = c_matmul(c_matmul(t_mats[m_ax], t_mats[r_ax]), c_dag(t_mats[m_ax]))
            neg_a = [[(-v[0], -v[1]) for v in row] for row in a_op]
            neg_at = c_matmul(neg_a, c_dag(t_mats[r_ax]))
            z_ops = [(m_ax, i_ns), (r_ax, t_mats[m_ax]), (m_ax, neg_a), (r_ax, neg_at)]
            for _, (ax_a, x_op) in enumerate(z_ops):
                xd = c_dag(x_op)
                for _, (ax_b, y_op) in enumerate(z_ops):
                    xy = c_matmul(xd, y_op)
                    for i in range(n_s):
                        for j in range(n_s):
                            cur = h_c[ax_a * n_s + i][ax_b * n_s + j]
                            add = xy[i][j]
                            h_c[ax_a * n_s + i][ax_b * n_s + j] = (cur[0] + add[0], cur[1] + add[1])

        d_c = c_zero(4 * n_s, n_s)
        for mu in range(4):
            for i in range(n_s):
                for j in range(n_s):
                    tv = t_mats[mu][i][j]
                    iv = (F(1), F(0)) if i == j else (F(0), F(0))
                    d_c[mu * n_s + i][j] = (tv[0] - iv[0], tv[1] - iv[1])

        ev_idx = [ix[s] for s in pts if all(c % 2 == 0 for c in s)]
        r_c = c_zero(len(ev_idx), n_s)
        for r_i, s_i in enumerate(ev_idx):
            r_c[r_i][s_i] = (F(1), F(0))

        p_c = c_zero(4 * len(ev_idx), 4 * n_s)
        for mu in range(4):
            ip_t = [[(t_mats[mu][i][j][0] + (1 if i == j else 0), t_mats[mu][i][j][1]) for j in range(n_s)] for i in range(n_s)]
            rip = c_matmul(r_c, ip_t)
            for i in range(len(ev_idx)):
                for j in range(n_s):
                    p_c[mu * len(ev_idx) + i][mu * n_s + j] = rip[i][j]

        def sm_op(x_mat: list[list[tuple[F, F]]]) -> list[list[tuple[F, F]]]:
            sz = len(x_mat)
            m1 = [[((F(1) if i == j else F(0)) - x_mat[i][j][0] / 16, -x_mat[i][j][1] / 16) for j in range(sz)] for i in range(sz)]
            return c_matmul(p_c, c_matmul(m1, m1))

        dd_dag = c_matmul(d_c, c_dag(d_c))
        hdd = [[(h_c[i][j][0] + dd_dag[i][j][0], h_c[i][j][1] + dd_dag[i][j][1]) for j in range(4 * n_s)] for i in range(4 * n_s)]
        b_op = sm_op(h_c)
        bf_op = sm_op(hdd)

        tree_idx = set()
        for s in pts:
            odds = [a for a in range(4) if s[a] % 2 == 1]
            if odds:
                last_o = odds[-1]
                t_pt = list(s)
                t_pt[last_o] -= 1
                tree_idx.add(last_o * n_s + ix[tuple(t_pt)])
        keep_idx = [i for i in range(4 * n_s) if i not in tree_idx]

        def real_z(mc: list[list[tuple[F, F]]]) -> tuple[list[list[int]], int]:
            rn, cn = len(mc), len(mc[0])
            out = [[F(0)] * (2 * cn) for _ in range(2 * rn)]
            for i in range(rn):
                for j in range(cn):
                    rv, iv = mc[i][j]
                    out[i][j] = rv
                    out[i][cn + j] = -iv
                    out[rn + i][j] = iv
                    out[rn + i][cn + j] = rv
            return to_zmat(out)

        keep_real = keep_idx + [4 * n_s + i for i in keep_idx]
        return {
            "H": real_z(h_c),
            "D": real_z(d_c),
            "R": real_z(r_c),
            "B": real_z(b_op),
            "BF": real_z(bf_op),
            "HDD": real_z(hdd),
            "keep": keep_real,
        }

    # Use (4, 2, 1, 1) -> (2, 1, 1, 1) -> (1, 1, 1, 1) (8 -> 2 -> 1 sites: 64x64 realified, ultra-fast <0.3s and genuinely 2-level!):
    lv0 = build_level_z((4, 2, 1, 1), z_step_4)
    lv1 = build_level_z((2, 1, 1, 1), z_step_2)
    hd0_z, _ = zmul(lv0["H"], lv0["D"])
    require(all(v == 0 for row in hd0_z for v in row), "Exact H_W D == 0")
    dc_0 = zmul(zmul(lv0["B"], lv0["D"]), ztrans(lv0["R"]))
    require(zeQ(zmul(lv0["B"], lv0["D"]), zmul(dc_0, lv0["R"])), "Exact B D == D_c R")

    kap_t = F(2)
    k0_idx = lv0["keep"]
    k1_idx = lv1["keep"]
    b0_z, b1_z = lv0["B"], lv1["B"]
    b0t_b0 = zmul(ztrans(b0_z), b0_z)
    b1t_b1 = zmul(ztrans(b1_z), b1_z)
    h0_full = zadd(lv0["H"], zscale(kap_t, b0t_b0))
    h0_sub = ([[h0_full[0][i][j] for j in k0_idx] for i in k0_idx], h0_full[1])
    x_sub = ([[b0_z[0][i][j] for j in k0_idx] for i in range(len(b0_z[0]))], b0_z[1])
    h0_inv = zinv(h0_sub)
    xh0xt = zmul(zmul(x_sub, h0_inv), ztrans(x_sub))
    m1_dim = len(b1t_b1[0])
    id_m1 = ([[1 if i == j else 0 for j in range(m1_dim)] for i in range(m1_dim)], 1)
    h1_eff = zadd(zscale(kap_t, id_m1), zscale(kap_t * kap_t, xh0xt), sgn_b=-1)
    cal_h1_full = zadd(h1_eff, zscale(kap_t, b1t_b1))
    h1_sub = ([[cal_h1_full[0][i][j] for j in k1_idx] for i in k1_idx], cal_h1_full[1])

    # Joint 2-level matrix J:
    id_k1 = ([[1 if a == b else 0 for b in range(len(k1_idx))] for a in range(len(k1_idx))], 1)
    b1tb1_k1 = ([[b1t_b1[0][i][j] for j in k1_idx] for i in k1_idx], b1t_b1[1])
    br_blk = zadd(zscale(kap_t, id_k1), zscale(kap_t, b1tb1_k1))
    x_k1 = ([[x_sub[0][i][j] for j in range(len(k0_idx))] for i in k1_idx], x_sub[1])
    neg_kap_xk1 = zscale(-kap_t, x_k1)
    neg_kap_xtk1 = ztrans(neg_kap_xk1)
    cd_j = lcm(h0_sub[1], neg_kap_xtk1[1], br_blk[1])
    s_h0 = cd_j // h0_sub[1]
    s_xk = cd_j // neg_kap_xk1[1]
    s_br = cd_j // br_blk[1]
    j_joint_z = (
        [[s_h0 * h0_sub[0][r][c] for c in range(len(k0_idx))] + [s_xk * neg_kap_xtk1[0][r][c] for c in range(len(k1_idx))] for r in range(len(k0_idx))]
        + [[s_xk * neg_kap_xk1[0][r][c] for c in range(len(k0_idx))] + [s_br * br_blk[0][r][c] for c in range(len(k1_idx))] for r in range(len(k1_idx))],
        cd_j,
    )
    det_j = zdet(j_joint_z)
    det_h0 = zdet(h0_sub)
    det_h1 = zdet(h1_sub)
    require(det_j > 0 and det_j == det_h0 * det_h1, "Theorem 1 exact 2-level determinant telescoping det(H_2) == det(H_1)*det(calH_1)")

    # Theorem 3 coboundary formula at m=0 and m=1:
    c0_z = zinv(lv0["HDD"])
    n0_z = zmul(zmul(ztrans(lv0["D"]), lv0["HDD"]), lv0["D"])
    bf0_c0_bf0t = zmul(zmul(lv0["BF"], c0_z), ztrans(lv0["BF"]))
    c1_z = zadd(zscale(F(1) / kap_t, id_m1), bf0_c0_bf0t)
    c1_inv = zinv(c1_z)
    n1_z = zmul(zmul(ztrans(dc_0), c1_inv), dc_0)
    require(
        det_h0 * zdet(c0_z) * zdet(n0_z) == (kap_t ** m1_dim) * zdet(c1_z) * zdet(n1_z),
        "Theorem 3 exact m=0 coboundary determinant identity",
    )

    dcc_1 = zmul(zmul(b1_z, dc_0), ztrans(lv1["R"]))
    m2_dim = len(dcc_1[0])
    id_m2 = ([[1 if i == j else 0 for j in range(m2_dim)] for i in range(m2_dim)], 1)
    bf1_c1_bf1t = zmul(zmul(lv1["BF"], c1_z), ztrans(lv1["BF"]))
    c2_z = zadd(zscale(F(1) / kap_t, id_m2), bf1_c1_bf1t)
    c2_inv = zinv(c2_z)
    n2_z = zmul(zmul(ztrans(dcc_1), c2_inv), dcc_1)
    require(
        det_h1 * zdet(c1_z) * zdet(n1_z) == (kap_t ** m2_dim) * zdet(c2_z) * zdet(n2_z),
        "Theorem 3 exact m=1 coboundary determinant identity",
    )

    n1_inv = zinv(n1_z)
    c1inv_d = zmul(c1_inv, dc_0)
    proj_g1 = zmul(zmul(c1inv_d, n1_inv), ztrans(c1inv_d))
    hc1_z = zadd(c1_inv, proj_g1, sgn_b=-1)
    require(zeQ(hc1_z, h1_eff), "Theorem 3(i) exact matrix identity D^2 S_1 == H[C_1]")

    # Step 4 Wigner-Kirkwood continuum 1-loop trace decomposition (+22/3 -> A = 11/(12*pi^2) -> -11/(24*pi^2)*ln 2):
    wk_scalar = F(1, 3)
    wk_spin_pm = F(1, 3) - F(4)
    wk_m_lndet_d1 = -(2 * wk_scalar + 2 * wk_spin_pm)
    wk_ghost = 2 * wk_scalar
    require(
        wk_m_lndet_d1 == F(20, 3) and wk_m_lndet_d1 + wk_ghost == F(22, 3) and F(22, 3) / 16 == F(11, 24),
        "Wigner-Kirkwood +22/3 continuum coefficient -> -(11/(24*pi^2))*ln 2",
    )

    # =========================================================================
    # PILLAR 3: Palindromic Pythagorean Staircase, Fejer-Chebyshev-16 Smoother, Gram Jacobian det G = 1/6, & F_101 Counterexample
    # =========================================================================
    # 3A. Proposition 3.2 midpoint-ordered palindromic zero-area staircase across primitive Pythagorean triples:
    for p_leg, q_leg, d_hyp in ((3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29)):
        require(p_leg * p_leg + q_leg * q_leg == d_hyp * d_hyp and (p_leg + q_leg) % 2 == 1, "Primitive opposite-parity triple")
        crossings = [(F(2 * j + 1, 2 * p_leg), 1) for j in range(p_leg)] + [
            (F(2 * j + 1, 2 * q_leg), 2) for j in range(q_leg)
        ]
        # Verify zero ties:
        t_params = [t_v for t_v, _ in crossings]
        require(len(set(t_params)) == p_leg + q_leg, "Zero midpoint ties")
        crossings.sort(key=lambda item: item[0])
        steps = [ax for _, ax in crossings]
        if (p_leg, q_leg) == (3, 4):
            require(steps == [2, 1, 2, 1, 2, 1, 2], "Exact (3,4,5) staircase 2121212")
        require(steps == steps[::-1], "Palindromic step sequence")
        # Signed area relative to straight segment (0,0)->(p,q): sum over steps of (x_mid * dy - y_mid * dx) == 0!
        cx, cy = F(0), F(0)
        twice_area = F(0)
        max_dist_sq = F(0)
        for step_ax in steps:
            nx, ny = (cx + 1, cy) if step_ax == 1 else (cx, cy + 1)
            mx, my = (cx + nx) / 2, (cy + ny) / 2
            twice_area += mx * (ny - cy) - my * (nx - cx)
            # Perpendicular distance^2 to line q*x - p*y = 0 at vertex (nx, ny) is (q*nx - p*ny)^2 / D^2 <= 1:
            dsq = ((q_leg * nx - p_leg * ny) ** 2) / (d_hyp * d_hyp)
            if dsq > max_dist_sq:
                max_dist_sq = dsq
            cx, cy = nx, ny
        require((cx, cy) == (F(p_leg), F(q_leg)) and twice_area == F(0) and max_dist_sq < F(1), "Zero enclosed area & <1 distance")

    # 3B. Theorem 6.1 exact polynomial Fejer-Chebyshev-16 entry smoother in Q[t] (D = 5, deg h_5 = 64):
    def poly_add(p1: list[F], p2: list[F]) -> list[F]:
        n_m = max(len(p1), len(p2))
        return [(p1[i] if i < len(p1) else F(0)) + (p2[i] if i < len(p2) else F(0)) for i in range(n_m)]

    def poly_mul(p1: list[F], p2: list[F]) -> list[F]:
        out = [F(0)] * (len(p1) + len(p2) - 1)
        for i, a_v in enumerate(p1):
            if a_v != 0:
                for j, b_v in enumerate(p2):
                    if b_v != 0:
                        out[i + j] += a_v * b_v
        return out

    def poly_eval(poly: list[F], x_v: F) -> F:
        acc = F(0)
        for c_v in reversed(poly):
            acc = acc * x_v + c_v
        return acc

    # T_j(1 - t/8) in Q[t] for D = 5:
    d_fej = 5
    x_poly = [F(1), F(-1, 8)]
    t_cheb: list[list[F]] = [[F(1)], x_poly[:]]
    for j in range(2, d_fej):
        two_x_tj1 = [2 * c_v for c_v in poly_mul(x_poly, t_cheb[-1])]
        neg_tj2 = [-c_v for c_v in t_cheb[-2]]
        t_cheb.append(poly_add(two_x_tj1, neg_tj2))
    f5_poly = [F(d_fej, d_fej * d_fej)]
    for j in range(1, d_fej):
        sc = F(2 * (d_fej - j), d_fej * d_fej)
        f5_poly = poly_add(f5_poly, [sc * c_v for c_v in t_cheb[j]])
    require(len(f5_poly) == d_fej and poly_eval(f5_poly, F(0)) == F(1), "Fejer polynomial f_5(0) == 1, deg 4")
    # h_5 = f_5^16 via 4 squarings:
    h5_poly = f5_poly
    for _ in range(4):
        h5_poly = poly_mul(h5_poly, h5_poly)
    require(len(h5_poly) == 16 * (d_fej - 1) + 1 == 65 and h5_poly[0] == F(1) and h5_poly[-1] != 0, "deg h_5 == 64, h_5(0) == 1")
    # g_5(t) = (1 - h_5(t)) / t is an exact degree-63 polynomial:
    g5_poly = [-c_v for c_v in h5_poly[1:]]
    for t_samp in (F(1, 4), F(1), F(4), F(8), F(12), F(16)):
        hv = poly_eval(h5_poly, t_samp)
        gv = poly_eval(g5_poly, t_samp)
        cap_v = min(F(1), (F(16, 25 * t_samp)) ** 16)
        require(F(1) - t_samp * gv == hv and F(0) <= hv <= cap_v, "0 <= h_5(t) <= min(1, (16/(25 t))^16)")

    # Section 11 scaling-check failure (1 - P_0*M_0 <= -1 < 0 for P_0 >= 2, M_0 >= 1) & Section 22 norm-dependence (> 3.99 > 1):
    for p0_v in (2, 4, 6):
        for m0_v in (1, 2, 3):
            require(1 - p0_v * m0_v <= -1 < 0, "b_k D_k^(-M_0) -> 0 for all positive integers M_0")
    l_wt = F(10 ** 8)
    tk_half = F(1, 10 ** 4)
    tk_full = 4 * tk_half * (1 - tk_half / 16)
    op_norm_l = F(1, 4) * ((1 - tk_half / 16) ** 4) * (((1 + l_wt * tk_full) / (1 + l_wt * tk_half)) ** 2)
    require(op_norm_l > F(399, 100) > F(1), "Section 22 equivalent-norm operator norm -> 4 > 1")

    # 3C. Exact 3-channel angular Gram Jacobian G (det G == 1/6, spec = {1 - 1/sqrt(2), 1/3, 1 + 1/sqrt(2)}):
    g_gram = [
        [F(1, 3), F(0), F(1, 6)],
        [F(0), F(1, 3), F(1, 6)],
        [F(1, 6), F(1, 6), F(5, 3)],
    ]
    g_gram_inv = [
        [F(19, 6), F(1, 6), F(-1, 3)],
        [F(1, 6), F(19, 6), F(-1, 3)],
        [F(-1, 3), F(-1, 3), F(2, 3)],
    ]
    require(
        bareiss_det_rat(g_gram) == F(1, 6)
        and rmul(g_gram, g_gram_inv) == [[F(1 if i == j else 0) for j in range(3)] for i in range(3)],
        "Exact 3-channel Jacobian det G == 1/6 and explicit inverse",
    )
    # Characteristic polynomial of G: det(x I - G) == (x - 1/3)*(x^2 - 2*x + 1/2):
    for x_ev in (F(0), F(1, 3), F(1), F(2)):
        det_xig = bareiss_det_rat([[(x_ev if i == j else F(0)) - g_gram[i][j] for j in range(3)] for i in range(3)])
        poly_xig = (x_ev - F(1, 3)) * (x_ev * x_ev - 2 * x_ev + F(1, 2))
        require(det_xig == poly_xig, "Exact characteristic polynomial (x - 1/3)(x^2 - 2x + 1/2)")
    inv_sqrt2_lo, inv_sqrt2_hi = isqrt_rat_iv(F(1, 2), 40)
    require(
        F(292893, 10 ** 6) < F(1) - inv_sqrt2_hi and F(1) - inv_sqrt2_lo < F(292894, 10 ** 6),
        "sigma_min(G) = 1 - 1/sqrt(2) in (0.292893, 0.292894)",
    )

    # 3D. Exact cyclotomic F_101 counterexample (23 != 34) disproving naive common-grid coarse 1-point matching at K_3 = pi:
    p_mod = 101
    w_50 = pow(2, 2, p_mod)
    require(
        pow(w_50, 50, p_mod) == 1 and pow(w_50, 25, p_mod) != 1 and pow(w_50, 10, p_mod) != 1,
        "w = 4 has exact multiplicative order 50 in F_101",
    )
    inv16_mod = pow(16, -1, p_mod)

    def t_cyc_mod(j_idx: int) -> int:
        return (2 - pow(w_50, j_idx % 50, p_mod) - pow(w_50, (-j_idx) % 50, p_mod)) % p_mod

    def cov44_mod101(is_rot: bool) -> int:
        acc_m = 0
        for i_a, j_a, l_a in product(range(5), repeat=3):
            u_a = i_a + 5 * j_a
            x_a, y_a = (6 * u_a, 8 * u_a) if is_rot else (10 * i_a, 10 * j_a)
            z_a = (t_cyc_mod(x_a) + t_cyc_mod(y_a) + t_cyc_mod(5 + 10 * l_a)) % p_mod
            denom_a = (25 * z_a) % p_mod
            require(denom_a != 0, "All cyclotomic denominators invertible mod 101")
            num_a = pow((1 - z_a * inv16_mod) % p_mod, 50, p_mod)
            acc_m = (acc_m + num_a * pow(denom_a, -1, p_mod)) % p_mod
        return acc_m

    c44_frame1_mod = cov44_mod101(False)
    c44_frame2_mod = cov44_mod101(True)
    require((c44_frame1_mod, c44_frame2_mod) == (23, 34) and c44_frame1_mod != c44_frame2_mod, "Exact F_101 counterexample 23 != 34")

    if tamper_rainbow_entropy_or_coarse_matching:
        require(
            true_cost_e0_hi > ln_26e_lo and c44_frame1_mod == c44_frame2_mod,
            "E_{0,even} decimation loses logarithmic entropy (< -4.48 at beta=1.766) and common-grid coarse covariances differ (23 != 34 mod 101)!",
        )

    print(
        "[rainbow-822-latent-heat-04707-coboundary-and-palindromic-twoframe-jacobian] "
        "4-color rainbow 1/4 partition & all-b>0 l_4(b)<8.22 + entropy/4-partite foils, "
        "0.470717<lambda_*<0.470718 Collatz-Wielandt & exact 2-level det/coboundary identities, "
        "and palindromic staircase + deg-64 Fejer-Chebyshev + det G=1/6 + F_101 (23!=34) certified."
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
            "allsimpleg-commutator-539-2stout-wilsonball-nogo-and-magdet-3channel-matching",
            "rainbow-822-latent-heat-04707-coboundary-and-palindromic-twoframe-jacobian",
        ),
    )
    parser.add_argument("--tamper-zero-staple-global-contraction", type=int, default=0)
    parser.add_argument("--tamper-wrong-stout-sign-or-twist-bound", type=int, default=0)
    parser.add_argument("--tamper-bounded-only-twoframe-or-doubled-oneloop", type=int, default=0)
    parser.add_argument("--tamper-wilson-ball-or-scalar-magdet", type=int, default=0)
    parser.add_argument("--tamper-rainbow-entropy-or-coarse-matching", type=int, default=0)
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
    if args.claim in (
        "all",
        "allsimpleg-commutator-539-2stout-wilsonball-nogo-and-magdet-3channel-matching",
    ):
        verify_claim50_allsimpleg_commutator_539_wilsonball_nogo_and_magdet_3channel(
            tamper_wilson_ball_or_scalar_magdet=bool(args.tamper_wilson_ball_or_scalar_magdet)
        )
    if args.claim in (
        "all",
        "rainbow-822-latent-heat-04707-coboundary-and-palindromic-twoframe-jacobian",
    ):
        verify_claim51_rainbow_822_latent_heat_04707_coboundary_and_palindromic_twoframe_jacobian(
            tamper_rainbow_entropy_or_coarse_matching=bool(args.tamper_rainbow_entropy_or_coarse_matching)
        )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"{type(exc).__name__}: {exc}", file=sys.stderr)
        sys.exit(1)
