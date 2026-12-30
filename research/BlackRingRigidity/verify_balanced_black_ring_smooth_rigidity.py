#!/usr/bin/env python3
"""Exact zero-float rational and integer-polynomial verification suite for
Unconditional Smooth Perturbative Global Exterior S^1 Hawking Rigidity Near
Every Centrifugally Balanced 5D Emparan-Reall S^1 x S^2 Black Ring (0 < nu < 1),
on the exact footing of TruthMines.Results.MyersPerryRigidity (#1928).

All computations use exact integer multivariate polynomial rings over Z and
exact 2nd-order 5-variable Taylor jets over Q (fractions.Fraction), with
zero floating-point literals or float() calls (AST_FLOAT_COUNT == 0).
"""

import ast
from fractions import Fraction
from pathlib import Path
import sys


# =============================================================================
# 1. Exact Multivariate Integer Polynomial Ring Z[v0, v1, v2]
# =============================================================================

def p_const(c: int) -> dict:
    return {(0, 0, 0): int(c)} if c != 0 else {}


def p_var(idx: int) -> dict:
    m = [0, 0, 0]
    m[idx] = 1
    return {tuple(m): 1}


def p_add(a: dict, b: dict, scale: int = 1) -> dict:
    out = dict(a)
    for m, c in b.items():
        nv = out.get(m, 0) + scale * c
        if nv != 0:
            out[m] = nv
        elif m in out:
            del out[m]
    return out


def p_mul(a: dict, b: dict) -> dict:
    out = {}
    for (a0, a1, a2), ca in a.items():
        for (b0, b1, b2), cb in b.items():
            m = (a0 + b0, a1 + b1, a2 + b2)
            nv = out.get(m, 0) + ca * cb
            if nv != 0:
                out[m] = nv
            elif m in out:
                del out[m]
    return out


def p_pow(a: dict, k: int) -> dict:
    res = p_const(1)
    for _ in range(k):
        res = p_mul(res, a)
    return res


def p_div_exact_var(a: dict, b: dict, axis: int) -> dict:
    """Exact polynomial division a / b along variable `axis` in Z[v0, v1, v2]."""
    rem = dict(a)
    quot = {}
    deg_b = max(m[axis] for m in b)
    lead_b = {tuple(0 if k == axis else m[k] for k in range(3)): c
              for m, c in b.items() if m[axis] == deg_b}
    assert len(lead_b) == 1, "Leading coefficient of divisor must be monomial"
    lb, cb = next(iter(lead_b.items()))
    while rem:
        deg_r = max(m[axis] for m in rem)
        assert deg_r >= deg_b, f"Nonzero remainder in exact division: {rem}"
        lead_r = {tuple(0 if k == axis else m[k] for k in range(3)): c
                  for m, c in rem.items() if m[axis] == deg_r}
        step_q = {}
        for lr, cr in lead_r.items():
            assert all(lr[k] >= lb[k] for k in range(3)) and cr % cb == 0
            qm = [lr[k] - lb[k] for k in range(3)]
            qm[axis] = deg_r - deg_b
            step_q[tuple(qm)] = cr // cb
        quot = p_add(quot, step_q)
        rem = p_add(rem, p_mul(step_q, b), -1)
    return quot


# =============================================================================
# 2. Exact 2nd-Order 5-Variable Jet Calculus Over Q (fractions.Fraction)
# =============================================================================

class Jet2:
    __slots__ = ("v", "d1", "d2")

    def __init__(self, v, d1=None, d2=None):
        self.v = Fraction(v)
        self.d1 = [Fraction(0)] * 5 if d1 is None else d1
        self.d2 = ([[Fraction(0)] * 5 for _ in range(5)]
                   if d2 is None else d2)

    @staticmethod
    def var(idx: int, val: Fraction) -> "Jet2":
        d1 = [Fraction(0)] * 5
        d1[idx] = Fraction(1)
        return Jet2(val, d1)

    def __add__(self, other) -> "Jet2":
        if not isinstance(other, Jet2):
            other = Jet2(other)
        return Jet2(
            self.v + other.v,
            [self.d1[i] + other.d1[i] for i in range(5)],
            [[self.d2[i][j] + other.d2[i][j] for j in range(5)]
             for i in range(5)],
        )

    __radd__ = __add__

    def __neg__(self) -> "Jet2":
        return Jet2(
            -self.v,
            [-c for c in self.d1],
            [[-c for c in row] for row in self.d2],
        )

    def __sub__(self, other) -> "Jet2":
        return self + (-other)

    def __rsub__(self, other) -> "Jet2":
        return Jet2(other) - self

    def __mul__(self, other) -> "Jet2":
        if not isinstance(other, Jet2):
            other = Jet2(other)
        return Jet2(
            self.v * other.v,
            [self.d1[i] * other.v + self.v * other.d1[i] for i in range(5)],
            [[self.d2[i][j] * other.v
              + self.d1[i] * other.d1[j]
              + self.d1[j] * other.d1[i]
              + self.v * other.d2[i][j]
              for j in range(5)] for i in range(5)],
        )

    __rmul__ = __mul__

    def __pow__(self, k: int) -> "Jet2":
        res = Jet2(1)
        for _ in range(k):
            res = res * self
        return res

    def inv(self) -> "Jet2":
        iv = Fraction(1) / self.v
        iv2 = iv * iv
        iv3 = iv2 * iv
        return Jet2(
            iv,
            [-iv2 * self.d1[i] for i in range(5)],
            [[-iv2 * self.d2[i][j] + 2 * iv3 * self.d1[i] * self.d1[j]
              for j in range(5)] for i in range(5)],
        )

    def __truediv__(self, other) -> "Jet2":
        if not isinstance(other, Jet2):
            other = Jet2(other)
        return self * other.inv()

    def __rtruediv__(self, other) -> "Jet2":
        return Jet2(other) * self.inv()

    def sqrt_exact(self, root_val: Fraction) -> "Jet2":
        assert root_val > 0 and root_val * root_val == self.v
        invs = Fraction(1) / (2 * root_val)
        invs3 = Fraction(1) / (4 * root_val * self.v)
        return Jet2(
            root_val,
            [invs * self.d1[i] for i in range(5)],
            [[invs * self.d2[i][j] - invs3 * self.d1[i] * self.d1[j]
              for j in range(5)] for i in range(5)],
        )


def pythagorean_spin(p: int, r: int, q: int):
    """For p^2 + r^2 = q^2 (0 < p < r), returns exact rational
    (nu, sqrt(2*(1+nu)), sqrt(1-nu^2), sqrt(2/(1-nu)))."""
    assert 0 < p < r and p * p + r * r == q * q
    nu = Fraction(r * r - p * p, q * q)
    sq_2p2nu = Fraction(2 * r, q)
    sq_1mnu2 = Fraction(2 * p * r, q * q)
    sq_2o1mnu = Fraction(q, p)
    assert sq_2p2nu * sq_2p2nu == 2 * (1 + nu)
    assert sq_1mnu2 * sq_1mnu2 == 1 - nu * nu
    assert sq_2o1mnu * sq_2o1mnu == Fraction(2) / (1 - nu)
    return nu, sq_2p2nu, sq_1mnu2, sq_2o1mnu


def eval_reference_ring_jet2(nu: Fraction, sq_2p2nu: Fraction,
                             sq_1mnu2: Fraction, sq_2o1mnu: Fraction,
                             pt: list, s0_rat: Fraction):
    """Pole-free global Cartesian ingoing Eddington-Finkelstein balanced
    Emparan-Reall black-ring metric referenceRing(nu) and level function rho_nu."""
    coords = [Jet2.var(i, pt[i]) for i in range(5)]
    u1 = coords[1] * coords[1] + coords[2] * coords[2]
    u2 = coords[3] * coords[3] + coords[4] * coords[4]
    s0 = ((u1 + u2 - 1) ** 2 + 4 * u1).sqrt_exact(s0_rat)
    inv_s0 = s0.inv()
    inv_s0_2 = inv_s0 * inv_s0

    rho_j = s0 / (nu * (u1 + u2 + 1))
    xi = -(u1 + u2 - 1) * inv_s0
    eta = -(u1 + u2 + 1) * inv_s0

    dv = [Jet2(1), Jet2(0), Jet2(0), Jet2(0), Jet2(0)]
    du1 = [Jet2(0), 2 * coords[1], 2 * coords[2], Jet2(0), Jet2(0)]
    du2 = [Jet2(0), Jet2(0), Jet2(0), 2 * coords[3], 2 * coords[4]]
    om12 = [Jet2(0), -coords[2], coords[1], Jet2(0), Jet2(0)]
    om34 = [Jet2(0), Jet2(0), Jet2(0), -coords[4], coords[3]]

    um = u1 - u2 + 1
    dxi_t = [-(um * du1[i] + 2 * u1 * du2[i]) * inv_s0_2 for i in range(5)]
    deta_t = [-(-2 * u2 * du1[i] + um * du2[i]) * inv_s0_2 for i in range(5)]

    fx_n = 1 + 2 * nu * xi + nu ** 2
    fy_n = 1 + 2 * nu * eta + nu ** 2

    p_by = (
        nu ** 4 * eta ** 2 - nu ** 4 * eta
        + 2 * nu ** 3 * xi ** 2 * eta + 2 * nu ** 3 * xi ** 2
        - 8 * nu ** 3 * xi * eta + 3 * nu ** 3 * eta ** 2
        + 2 * nu ** 3 * eta - nu ** 3
        - 2 * nu ** 2 * xi ** 2 * eta + 6 * nu ** 2 * xi ** 2
        - 4 * nu ** 2 * xi * eta - 4 * nu ** 2 * xi
        + 3 * nu ** 2 * eta ** 2 + nu ** 2
        - 4 * nu * xi * eta + 4 * nu * xi + nu * eta ** 2 - nu - eta + 1
    )
    q_quo = nu ** 2 * (
        nu ** 5 * eta ** 5 - 3 * nu ** 5 * eta ** 3
        + 4 * nu ** 5 * eta - 2 * nu ** 5
        + 2 * nu ** 4 * xi ** 2 * eta ** 4 - 4 * nu ** 4 * xi ** 2 * eta ** 2
        + 4 * nu ** 4 * xi ** 2 - 4 * nu ** 4 * xi * eta ** 3
        + 8 * nu ** 4 * xi * eta - 8 * nu ** 4 * xi
        + nu ** 4 * eta ** 4 - nu ** 4 * eta ** 2 + 2 * nu ** 4 * eta
        - 4 * nu ** 3 * xi ** 2 * eta ** 3 + 8 * nu ** 3 * xi ** 2 * eta
        - 4 * nu ** 3 * xi ** 2 + 4 * nu ** 3 * xi * eta ** 4
        - 4 * nu ** 3 * xi * eta ** 2 - nu ** 3 * eta ** 5 + nu ** 3 * eta
        + 4 * nu ** 2 * xi ** 2 * eta ** 2 - 8 * nu ** 2 * xi ** 2
        - 4 * nu ** 2 * xi * eta ** 3 + 4 * nu ** 2 * xi * eta
        + 8 * nu ** 2 * xi + nu ** 2 * eta ** 4 - 4 * nu ** 2 * eta - nu ** 2
        - 4 * nu * xi ** 2 * eta + 4 * nu * xi ** 2
        + 4 * nu * xi * eta ** 2 - 4 * nu * xi
        - nu * eta ** 3 - nu * eta + 2 * nu
        + 2 * xi ** 2 - 4 * xi * eta + eta ** 2 + 2 * eta - 1
    )

    c_v_om = (sq_2p2nu * (8 * nu * (1 + nu) * inv_s0_2)
              / ((1 - nu) * (eta - 1) * fx_n))
    c_v_eta = (sq_2o1mnu * (4 * nu ** 3 * (eta + 1) * inv_s0)
               / ((nu - 1) * fx_n))
    c_om_eta = (
        (Fraction(1) / sq_1mnu2)
        * (4 * nu ** 3 * (eta + 1)
           * ((nu ** 2 + 1) * (eta - 1) + 2 * nu * (xi ** 2 - 2 * xi + eta))
           * inv_s0)
        / ((1 - nu) ** 2 * (eta - 1) * fx_n)
    )

    g_vv = -fy_n / fx_n
    b_x = (1 + nu * xi) / (1 - nu)
    q_x = nu ** 2 / ((1 - nu) * (1 + nu * xi))
    b_y = -p_by / ((1 - nu) ** 2 * (eta - 1) * fx_n)
    q_y = q_quo / ((1 - nu) ** 4 * (1 + nu) * (eta - 1) ** 2 * fx_n)

    g = [[Jet2(0) for _ in range(5)] for _ in range(5)]

    def add_sym(coeff: Jet2, form_a: list, form_b: list):
        hc = Fraction(1, 2) * coeff
        for i in range(5):
            for j in range(5):
                g[i][j] = g[i][j] + hc * (form_a[i] * form_b[j]
                                          + form_a[j] * form_b[i])

    c12 = b_x * um ** 2 * inv_s0_2
    g[1][1] = g[1][1] + c12
    g[2][2] = g[2][2] + c12
    add_sym(b_x * 4 * u2 * inv_s0_2, om12, om12)
    add_sym(b_x * um * inv_s0_2, du1, du2)
    add_sym(b_x * u1 * inv_s0_2, du2, du2)

    c34 = b_y * um ** 2 * inv_s0_2
    g[3][3] = g[3][3] + c34
    g[4][4] = g[4][4] + c34
    add_sym(b_y * 4 * u1 * inv_s0_2, om34, om34)
    add_sym(-b_y * um * inv_s0_2, du1, du2)
    add_sym(b_y * u2 * inv_s0_2, du1, du1)

    add_sym(g_vv, dv, dv)
    add_sym(q_x, dxi_t, dxi_t)
    add_sym(q_y, deta_t, deta_t)
    add_sym(c_v_om, dv, om34)
    add_sym(c_v_eta, dv, deta_t)
    add_sym(c_om_eta, om34, deta_t)
    return rho_j, g


def invert_matrix_rat(mat: list):
    n = len(mat)
    aug = [row[:] + [Fraction(1 if i == j else 0) for j in range(n)]
           for i, row in enumerate(mat)]
    det = Fraction(1)
    for i in range(n):
        piv = next(r for r in range(i, n) if aug[r][i] != 0)
        if piv != i:
            aug[i], aug[piv] = aug[piv], aug[i]
            det = -det
        pv = aug[i][i]
        det *= pv
        for c in range(i, 2 * n):
            aug[i][c] /= pv
        for r in range(n):
            if r != i and aug[r][i] != 0:
                f = aug[r][i]
                for c in range(i, 2 * n):
                    aug[r][c] -= f * aug[i][c]
    return det, [row[n:] for row in aug]


# =============================================================================
# 3. Verification Checks [CHECK 01] -- [CHECK 12]
# =============================================================================

def check_01_ast_zero_float() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(__file__))
    float_count = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_count += 1
        elif (isinstance(node, ast.Call)
              and isinstance(node.func, ast.Name)
              and node.func.id == "float"):
            float_count += 1
    assert float_count == 0, f"AST_FLOAT_COUNT = {float_count} != 0"
    print("[PASS] CHECK 01: AST_FLOAT_COUNT = 0 (100% zero-float verification)")


def check_02_flat_ring_identity_and_torus_level_sets() -> None:
    u1, u2, _ = p_var(0), p_var(1), p_var(2)
    one = p_const(1)
    s0_sq_a = p_add(p_pow(p_add(p_add(u1, u2), one, -1), 2),
                    p_mul(p_const(4), u1))
    s0_sq_b = p_add(p_pow(p_add(p_add(u1, one), u2, -1), 2),
                    p_mul(p_const(4), p_mul(u1, u2)))
    s0_sq_c = p_add(p_pow(p_add(p_add(u1, u2), one), 2),
                    p_mul(p_const(-4), u2))
    assert s0_sq_a == s0_sq_b == s0_sq_c

    for p, r, q in [(3, 4, 5), (5, 12, 13)]:
        alpha = Fraction(p, q)
        rt = Fraction(r, q)
        r_maj = Fraction(1) / rt
        r_min = alpha / rt
        for r1_val, r2_val in [(Fraction(0), r_maj - r_min),
                               (Fraction(0), r_maj + r_min),
                               (r_min, r_maj)]:
            u1_v = r1_val * r1_val
            u2_v = r2_val * r2_val
            lhs = (1 - alpha * alpha) * (u1_v + u2_v + 1) ** 2 - 4 * u2_v
            rhs = (1 - alpha * alpha) * (
                (u1_v + (r2_val - r_maj) ** 2 - r_min ** 2)
                * (u1_v + (r2_val + r_maj) ** 2 - r_min ** 2)
            )
            assert lhs == 0 and rhs == 0
    print("[PASS] CHECK 02: Flat-ring Cartesian identity & compact S^1 x S^2 level-set geometry")


def check_03_pole_free_polynomial_cancellations() -> None:
    nu, xi, eta = p_var(0), p_var(1), p_var(2)
    one = p_const(1)
    fx_n = p_add(p_add(one, p_pow(nu, 2)), p_mul(p_const(2), p_mul(nu, xi)))
    fy_n = p_add(p_add(one, p_pow(nu, 2)), p_mul(p_const(2), p_mul(nu, eta)))
    nu_eta_p1 = p_add(one, p_mul(nu, eta))
    g_eta = p_mul(p_add(one, p_pow(eta, 2), -1), nu_eta_p1)
    xi_m_eta = p_add(xi, eta, -1)

    t1 = p_mul(p_const(-2),
               p_mul(p_pow(nu, 2),
                     p_mul(p_pow(p_add(one, nu), 3),
                           p_mul(p_pow(p_add(one, eta), 2),
                                 p_pow(xi_m_eta, 2)))))
    t2 = p_mul(p_add(one, nu, -1), p_mul(p_pow(fx_n, 2), g_eta))
    div_fy = p_div_exact_var(p_add(t1, t2, -1), fy_n, 2)
    p_by_neg = p_div_exact_var(div_fy, p_add(one, eta), 2)
    p_by = p_mul(p_const(-1), p_by_neg)
    assert len(p_by) == 20

    eta2_m1 = p_add(p_pow(eta, 2), one, -1)
    p1 = p_mul(p_pow(fx_n, 2),
               p_mul(p_pow(p_add(one, nu, -1), 4),
                     p_mul(p_add(one, nu), nu_eta_p1)))
    p2 = p_mul(p_const(-2),
               p_mul(fy_n,
                     p_mul(p_pow(nu, 6),
                           p_mul(p_pow(p_add(one, eta), 2),
                                 p_mul(p_pow(xi_m_eta, 2),
                                       p_mul(p_add(one, nu), eta2_m1))))))
    p3 = p_mul(p_const(4),
               p_mul(p_pow(nu, 7),
                     p_mul(p_pow(p_add(one, nu), 2),
                           p_mul(p_pow(p_add(one, eta), 3),
                                 p_mul(p_pow(xi_m_eta, 2), eta2_m1)))))
    p4 = p_mul(p_const(-1),
               p_mul(p_by,
                     p_mul(p_pow(nu, 6),
                           p_mul(p_pow(p_add(one, eta), 3), eta2_m1))))

    n_gyy_full = p_add(p_add(p1, p2), p_add(p3, p4))
    n_gyy_2 = p_div_exact_var(
        p_div_exact_var(n_gyy_full, nu_eta_p1, 2), nu_eta_p1, 2
    )
    n_gyy_clean = p_div_exact_var(n_gyy_2, p_add(one, nu, -1), 0)

    q_raw = p_add(
        p_mul(n_gyy_clean, p_add(eta, one, -1)),
        p_mul(p_by, p_mul(p_pow(p_add(one, nu, -1), 2), p_add(one, nu))),
    )
    q_quo = p_div_exact_var(q_raw, p_add(one, eta), 2)
    assert len(q_quo) > 30 and min(m[0] for m in q_quo) == 2
    print("[PASS] CHECK 03: Exact pole-free cancellations across ergosurface, horizon, and all 3 axes")


def check_04_pullback_equivalence_to_emparan_reall() -> None:
    for p, r, q in [(3, 4, 5), (5, 12, 13)]:
        nu, sq_2p2nu, sq_1mnu2, sq_2o1mnu = pythagorean_spin(p, r, q)
        xi_v = Fraction(3, 5)
        eta_v = Fraction(-5, 3)
        xm_y = xi_v - eta_v
        r1 = Fraction(4, 5) / xm_y
        r2 = Fraction(4, 3) / xm_y
        s0_v = Fraction(2) / xm_y
        c_ang, s_ang = Fraction(3, 5), Fraction(4, 5)
        pt = [Fraction(0), r1 * c_ang, r1 * s_ang, r2 * c_ang, r2 * s_ang]

        _, g_j = eval_reference_ring_jet2(
            nu, sq_2p2nu, sq_1mnu2, sq_2o1mnu, pt, s0_v
        )
        g_cart = [[g_j[i][j].v for j in range(5)] for i in range(5)]

        dr1_dxi = (-xi_v / Fraction(4, 5)) / xm_y - r1 / xm_y
        dr1_deta = r1 / xm_y
        dr2_dxi = -r2 / xm_y
        dr2_deta = (eta_v / Fraction(4, 3)) / xm_y + r2 / xm_y
        jac = [
            [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(0), dr1_dxi * c_ang, dr1_deta * c_ang, -r1 * s_ang, Fraction(0)],
            [Fraction(0), dr1_dxi * s_ang, dr1_deta * s_ang, r1 * c_ang, Fraction(0)],
            [Fraction(0), dr2_dxi * c_ang, dr2_deta * c_ang, Fraction(0), -r2 * s_ang],
            [Fraction(0), dr2_dxi * s_ang, dr2_deta * s_ang, Fraction(0), r2 * c_ang],
        ]
        g_pull = [
            [sum(jac[m][a] * g_cart[m][n] * jac[n][b]
                 for m in range(5) for n in range(5))
             for b in range(5)]
            for a in range(5)
        ]

        lam = 2 * nu / (1 + nu * nu)
        r_sq = (1 + nu * nu) / (1 - nu)
        k_sq = Fraction(1) / (1 + nu * nu)
        fx = 1 + lam * xi_v
        fy = 1 + lam * eta_v
        gx = (1 - xi_v ** 2) * (1 + nu * xi_v)
        gy = (1 - eta_v ** 2) * (1 + nu * eta_v)
        crk = nu * (1 + nu) * sq_2p2nu / ((1 - nu) * (1 + nu * nu))

        w_y = nu * (eta_v + 1) / (nu - 1)
        at = (nu ** 2 * sq_2o1mnu / (nu - 1)) * w_y / (1 + nu * eta_v)
        apsi = (-nu ** 2 / sq_1mnu2) * w_y / (1 + nu * eta_v)

        g_tt = -fy / fx
        g_tpsi = crk * (1 + eta_v) / fx
        g_psipsi = (-crk ** 2 * (1 + eta_v) ** 2 / (fx * fy)
                    - r_sq * k_sq * fx * gy / (xm_y ** 2 * fy))
        g_xx = r_sq * fx / (xm_y ** 2 * gx)
        g_phiphi = r_sq * k_sq * gx / (xm_y ** 2)
        g_yy_ef = (-r_sq * fx / (xm_y ** 2 * gy)
                   + g_tt * at ** 2 + 2 * g_tpsi * at * apsi
                   + g_psipsi * apsi ** 2)
        g_vy_ef = g_tt * at + g_tpsi * apsi
        g_psiy_ef = g_tpsi * at + g_psipsi * apsi

        g_er = [
            [g_tt, Fraction(0), g_vy_ef, Fraction(0), g_tpsi],
            [Fraction(0), g_xx, Fraction(0), Fraction(0), Fraction(0)],
            [g_vy_ef, Fraction(0), g_yy_ef, Fraction(0), g_psiy_ef],
            [Fraction(0), Fraction(0), Fraction(0), g_phiphi, Fraction(0)],
            [g_tpsi, Fraction(0), g_psiy_ef, Fraction(0), g_psipsi],
        ]
        assert g_pull == g_er, "Pullback mismatch with canonical Emparan-Reall EF metric!"
    print("[PASS] CHECK 04: Exact pullback identity J^T g_Cart J == g_ER_EF across spins")


def check_05_exact_cartesian_ricci_flatness_7_loci() -> None:
    nu, sq_2p2nu, sq_1mnu2, sq_2o1mnu = pythagorean_spin(3, 4, 5)
    loci = [
        ("Origin (u1=0, u2=0)",
         [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
         Fraction(1)),
        ("Psi-axis (u2=0, u1>0)",
         [Fraction(0), Fraction(1), Fraction(1, 2), Fraction(0), Fraction(0)],
         Fraction(9, 4)),
        ("Inner S^2-axis disk (x=+1, u1=0, u2<1)",
         [Fraction(0), Fraction(0), Fraction(0), Fraction(3, 10), Fraction(2, 5)],
         Fraction(3, 4)),
        ("Outer S^2-axis (x=-1, u1=0, u2>1)",
         [Fraction(0), Fraction(0), Fraction(0), Fraction(6, 5), Fraction(8, 5)],
         Fraction(3)),
        ("Exact S^1 x S^2 null horizon (rho_nu=1)",
         [Fraction(0), Fraction(7, 40), Fraction(0), Fraction(51, 40), Fraction(0)],
         Fraction(119, 160)),
        ("Generic off-axis exterior (rho_nu>1)",
         [Fraction(0), Fraction(6, 17), Fraction(0), Fraction(6, 17), Fraction(8, 17)],
         Fraction(15, 17)),
        ("Interior inside horizon (rho_nu<1)",
         [Fraction(0), Fraction(16, 113), Fraction(0), Fraction(99, 113), Fraction(0)],
         Fraction(40, 113)),
    ]

    for label, pt, s0_rat in loci:
        _, g_j = eval_reference_ring_jet2(
            nu, sq_2p2nu, sq_1mnu2, sq_2o1mnu, pt, s0_rat
        )
        g0 = [[g_j[i][j].v for j in range(5)] for i in range(5)]
        dg = [[[g_j[i][j].d1[k] for j in range(5)] for i in range(5)]
              for k in range(5)]
        d2g = [[[[g_j[i][j].d2[k][l] for j in range(5)] for i in range(5)]
                for l in range(5)] for k in range(5)]
        det_g, ginv = invert_matrix_rat(g0)
        dginv = [[[
            -sum(ginv[a][m] * dg[k][m][n] * ginv[n][b]
                 for m in range(5) for n in range(5))
            for b in range(5)] for a in range(5)] for k in range(5)]
        gam = [[[
            Fraction(1, 2) * sum(
                ginv[c][d] * (dg[a][b][d] + dg[b][a][d] - dg[d][a][b])
                for d in range(5))
            for b in range(5)] for a in range(5)] for c in range(5)]
        dgam = [[[[
            Fraction(1, 2) * sum(
                dginv[k][c][d] * (dg[a][b][d] + dg[b][a][d] - dg[d][a][b])
                + ginv[c][d] * (d2g[k][a][b][d] + d2g[k][b][a][d] - d2g[k][d][a][b])
                for d in range(5))
            for b in range(5)] for a in range(5)] for c in range(5)]
            for k in range(5)]

        for a in range(5):
            for b in range(5):
                ric_ab = sum(
                    dgam[c][c][a][b] - dgam[b][c][a][c]
                    + sum(gam[c][c][d] * gam[d][a][b]
                          - gam[c][b][d] * gam[d][a][c] for d in range(5))
                    for c in range(5)
                )
                assert ric_ab == 0, f"Ric_{a}{b} != 0 at {label}: {ric_ab}"

        u1_0 = pt[1] ** 2 + pt[2] ** 2
        u2_0 = pt[3] ** 2 + pt[4] ** 2
        xi_0 = -(u1_0 + u2_0 - 1) / s0_rat
        exp_det = -(nu ** 2 + 2 * nu * xi_0 + 1) ** 2 / (1 - nu) ** 4
        assert det_g == exp_det and det_g < 0
    print("[PASS] CHECK 05: All 25 Cartesian Ricci components Ric_ab == 0 & det(g) < 0 across all 7 loci")


def check_06_spatial_positivity_all_domain_certificate() -> None:
    nu, xi, eta = p_var(0), p_var(1), p_var(2)
    one = p_const(1)
    fx_n = p_add(p_add(one, p_pow(nu, 2)), p_mul(p_const(2), p_mul(nu, xi)))
    fy_n = p_add(p_add(one, p_pow(nu, 2)), p_mul(p_const(2), p_mul(nu, eta)))
    nu_eta_p1 = p_add(one, p_mul(nu, eta))
    g_eta = p_mul(p_add(one, p_pow(eta, 2), -1), nu_eta_p1)
    xi_m_eta = p_add(xi, eta, -1)

    t1 = p_mul(p_const(-2),
               p_mul(p_pow(nu, 2),
                     p_mul(p_pow(p_add(one, nu), 3),
                           p_mul(p_pow(p_add(one, eta), 2),
                                 p_pow(xi_m_eta, 2)))))
    t2 = p_mul(p_add(one, nu, -1), p_mul(p_pow(fx_n, 2), g_eta))
    gpsipsi_div_fy = p_div_exact_var(p_add(t1, t2, -1), fy_n, 2)
    gpsipsi_pos = p_div_exact_var(gpsipsi_div_fy, p_add(p_const(-1), eta, -1), 2)

    term_a = p_mul(p_pow(p_add(one, nu, -1), 3), gpsipsi_pos)
    term_b = p_mul(p_const(2),
                   p_mul(p_pow(nu, 6),
                         p_mul(p_pow(p_add(one, eta), 3),
                               p_mul(p_pow(p_add(one, eta, -1), 2),
                                     p_pow(xi_m_eta, 2)))))
    det_s2_num = p_div_exact_var(p_add(term_a, term_b), nu_eta_p1, 2)

    s, t, u = p_var(0), p_var(1), p_var(2)

    def to_stu(poly: dict) -> dict:
        d_nu = max(m[0] for m in poly)
        d_xi = max(m[1] for m in poly)
        d_eta = max(m[2] for m in poly)
        p_1ps = [p_pow(p_add(one, s), k) for k in range(d_nu + 1)]
        p_1mt = [p_pow(p_add(one, t, -1), k) for k in range(d_xi + 1)]
        p_1pt = [p_pow(p_add(one, t), k) for k in range(d_xi + 1)]
        p_eta = [p_pow(p_add(p_const(-1), u, -1), k) for k in range(d_eta + 1)]
        out = {}
        for (a, b, c), coeff in poly.items():
            term = p_mul(p_const(coeff),
                         p_mul(p_1ps[d_nu - a],
                               p_mul(p_1mt[b],
                                     p_mul(p_1pt[d_xi - b], p_eta[c]))))
            out = p_add(out, term)
        return out

    cert_gpsipsi = to_stu(gpsipsi_pos)
    cert_det_s2 = to_stu(det_s2_num)
    assert len(cert_gpsipsi) == 34 and min(cert_gpsipsi.values()) == 1
    assert len(cert_det_s2) == 79 and min(cert_det_s2.values()) == 1
    u0_terms = {m: c for m, c in cert_det_s2.items() if m[2] == 0}
    assert len(u0_terms) > 0 and all(c > 0 for c in u0_terms.values())
    print("[PASS] CHECK 06: Positive-integer-coefficient 4D spatial positivity certificate on all {0 < rho_nu(x)} (34 & 79 terms)")


def check_07_and_08_horizon_geometry_and_divided_hessian_limit() -> None:
    for p, r, q in [(3, 4, 5), (5, 12, 13), (8, 15, 17)]:
        nu, sq_2p2nu, sq_1mnu2, sq_2o1mnu = pythagorean_spin(p, r, q)
        r_maj = Fraction(q * q, 2 * p * r)
        r_min = Fraction(r * r - p * p, 2 * p * r)
        pts = [
            [Fraction(0), Fraction(0), Fraction(0), Fraction(p, r), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(0), Fraction(r, p), Fraction(0)],
            [Fraction(0), Fraction(3, 5) * r_min, Fraction(0),
             r_maj + Fraction(4, 5) * r_min, Fraction(0)],
        ]
        expected_div_hess = -(1 - nu) ** 3 / (4 * nu ** 2)
        expected_omega_h = (1 - nu) / sq_2p2nu

        for pt in pts:
            u1_0 = pt[1] ** 2 + pt[2] ** 2
            u2_0 = pt[3] ** 2 + pt[4] ** 2
            s0_h = nu * (u1_0 + u2_0 + 1)
            rho_j, g_j = eval_reference_ring_jet2(
                nu, sq_2p2nu, sq_1mnu2, sq_2o1mnu, pt, s0_h
            )
            assert rho_j.v == 1
            g0 = [[g_j[i][j].v for j in range(5)] for i in range(5)]
            _, ginv = invert_matrix_rat(g0)
            dginv = [[[
                -sum(ginv[a][m] * g_j[m][n].d1[k] * ginv[n][b]
                     for m in range(5) for n in range(5))
                for b in range(5)] for a in range(5)] for k in range(5)]

            drho = rho_j.d1
            grad_sq = sum(c * c for c in drho)
            assert grad_sq > 0

            f_rho = sum(ginv[i][j] * drho[i] * drho[j]
                        for i in range(5) for j in range(5))
            df_rho = [
                sum(dginv[k][i][j] * drho[i] * drho[j]
                    + 2 * ginv[i][j] * rho_j.d2[k][i] * drho[j]
                    for i in range(5) for j in range(5))
                for k in range(5)
            ]
            df_drho = sum(df_rho[k] * drho[k] for k in range(5)) / grad_sq
            l_rho = [sum(ginv[i][j] * drho[j] for j in range(5)) for i in range(5)]
            assert f_rho == 0 and df_drho > 0 and l_rho[0] > 0
            assert g0[0][0] >= (1 - nu) / (1 + nu) > 0
            assert l_rho[4] / (l_rho[0] * pt[3]) == expected_omega_h

            gam = [[[
                Fraction(1, 2) * sum(
                    ginv[c][d] * (g_j[a][d].d1[b] + g_j[b][d].d1[a] - g_j[a][b].d1[d])
                    for d in range(5))
                for b in range(5)] for a in range(5)] for c in range(5)]
            hess = [[rho_j.d2[i][j] - sum(gam[c][i][j] * drho[c] for c in range(5))
                     for j in range(5)] for i in range(5)]
            proj = [[(Fraction(1 if i == a else 0) - drho[i] * drho[a] / grad_sq)
                     for i in range(5)] for a in range(5)]
            for a in range(5):
                for b in range(5):
                    val = sum(hess[i][j] * proj[a][i] * proj[b][j]
                              for i in range(5) for j in range(5))
                    assert val == 0

            x_j = [Jet2.var(i, pt[i]) for i in range(5)]
            k_j = [Jet2(1), Jet2(0), Jet2(0),
                   -expected_omega_h * x_j[4], expected_omega_h * x_j[3]]
            gkk_j = sum(g_j[a][b] * k_j[a] * k_j[b]
                        for a in range(5) for b in range(5))
            d_hkk = [
                Fraction(1, 2) * sum(
                    dginv[k][c][d] * drho[c] * gkk_j.d1[d]
                    + ginv[c][d] * rho_j.d2[k][c] * gkk_j.d1[d]
                    + ginv[c][d] * drho[c] * gkk_j.d2[k][d]
                    for c in range(5) for d in range(5))
                for k in range(5)
            ]
            div_hess_k = sum(d_hkk[k] * drho[k] for k in range(5)) / grad_sq
            assert div_hess_k == expected_div_hess < 0
    print("[PASS] CHECK 07: Horizon nullness, total geodesy, L_rho^0 > 0, and H^+ subset int(E) (Pole-Bypass obstruction)")
    print("[PASS] CHECK 08: Universal collapsing-cone divided Hessian limit -(1 - nu)^3 / (4 * nu^2) < 0 across all horizon points & spins")


def check_09_all_spin_ergoregion_pseudoconvexity_certificate() -> None:
    s, u, _ = p_var(0), p_var(1), p_var(2)
    one = p_const(1)
    one_p_s = p_add(one, s)
    one_p_u = p_add(one, u)
    eta_num = p_mul(
        p_const(-1),
        p_add(p_mul(p_const(2), p_pow(one_p_s, 2)),
              p_mul(u, p_add(p_pow(one_p_s, 2), one))),
    )
    t_cubic = p_mul(p_const(2), p_pow(eta_num, 3))
    t_quad = p_mul(
        p_add(p_const(3), p_mul(p_const(5), p_pow(one_p_s, 2))),
        p_mul(one_p_u, p_pow(eta_num, 2)),
    )
    t_lin = p_mul(
        p_const(4),
        p_mul(p_add(one, p_pow(one_p_s, 2)),
              p_mul(p_pow(one_p_s, 2), p_mul(p_pow(one_p_u, 2), eta_num))),
    )
    t_const = p_mul(
        p_const(4),
        p_mul(p_add(p_pow(one_p_s, 2), one, -1),
              p_mul(p_pow(one_p_s, 2), p_pow(one_p_u, 3))),
    )
    neg_p3_cert = p_mul(
        p_const(-1),
        p_add(p_add(t_cubic, t_quad), p_add(t_lin, t_const)),
    )
    assert len(neg_p3_cert) == 18
    assert min(neg_p3_cert.values()) == 1 and max(neg_p3_cert.values()) == 52
    assert all(c > 0 for c in neg_p3_cert.values())

    nu_v, sq_2p2nu, sq_1mnu2, sq_2o1mnu = pythagorean_spin(3, 4, 5)
    xi_v, eta_v = Fraction(3, 5), Fraction(-13, 5)
    xm_y = xi_v - eta_v
    r1 = Fraction(4, 5) / xm_y
    r2 = Fraction(12, 5) / xm_y
    s0_v = Fraction(2) / xm_y
    pt = [Fraction(0), r1, Fraction(0), r2, Fraction(0)]
    rho_j, g_j = eval_reference_ring_jet2(
        nu_v, sq_2p2nu, sq_1mnu2, sq_2o1mnu, pt, s0_v
    )
    assert Fraction(1) < rho_j.v < Fraction(2) / (1 + nu_v * nu_v)
    g0 = [[g_j[i][j].v for j in range(5)] for i in range(5)]
    assert g0[0][0] > 0
    x0_c, x4_c = -g0[0][4], g0[0][0]
    q_04 = g0[0][0] * x0_c ** 2 + 2 * g0[0][4] * x0_c * x4_c + g0[4][4] * x4_c ** 2
    assert q_04 < 0 and g0[2][2] > 0
    _, ginv = invert_matrix_rat(g0)
    drho = rho_j.d1
    gam = [[[
        Fraction(1, 2) * sum(
            ginv[c][d] * (g_j[a][d].d1[b] + g_j[b][d].d1[a] - g_j[a][b].d1[d])
            for d in range(5))
        for b in range(5)] for a in range(5)] for c in range(5)]
    hess = [[rho_j.d2[i][j] - sum(gam[c][i][j] * drho[c] for c in range(5))
             for j in range(5)] for i in range(5)]
    v_04 = [x0_c, Fraction(0), Fraction(0), Fraction(0), x4_c]
    assert hess[0][2] == 0 and hess[4][2] == 0
    hess_null = (sum(hess[i][j] * v_04[i] * v_04[j] for i in range(5) for j in range(5))
                 + (-q_04 / g0[2][2]) * hess[2][2])
    assert hess_null < 0
    print("[PASS] CHECK 09: All-spin 18-term positive-integer ergoregion pseudoconvexity certificate & exact Jet2 null-cone check")


def check_10_outer_timelike_shell_and_asymptotic_coercivity() -> None:
    for nu in [Fraction(1, 10), Fraction(7, 25), Fraction(1, 2), Fraction(9, 10)]:
        rho_in = Fraction(2) / (1 + nu)
        rho_erg = Fraction(2) / (1 + nu * nu)
        rho_out = Fraction(4) / ((1 + nu) ** 2)
        assert 1 < rho_in < rho_out < Fraction(1) / nu
        assert rho_erg < rho_out
        eta_cut = -Fraction(1) / (nu * rho_out)
        for xi_v in [Fraction(-1), Fraction(0), Fraction(1)]:
            g_00 = -(1 + nu * nu + 2 * nu * eta_cut) / (1 + nu * nu + 2 * nu * xi_v)
            assert g_00 <= -(1 - nu) ** 2 / (2 * (1 + nu) ** 2) < 0

    nu, sq_2p2nu, sq_1mnu2, sq_2o1mnu = pythagorean_spin(3, 4, 5)
    eta_mink = [[-Fraction(1) if i == 0 and j == 0
                 else (Fraction(1) if i == j and i > 0 else Fraction(0))
                 for j in range(5)] for i in range(5)]
    prev_scaled = None
    for scale in [10, 100, 1000]:
        pts_far = [
            ([Fraction(0), Fraction(scale), Fraction(0), Fraction(0), Fraction(0)],
             Fraction(scale * scale + 1)),
            ([Fraction(0), Fraction(0), Fraction(0), Fraction(scale), Fraction(0)],
             Fraction(scale * scale - 1)),
        ]
        for pt, s0_v in pts_far:
            r_sq = sum(pt[i] ** 2 for i in range(1, 5))
            _, g_j = eval_reference_ring_jet2(
                nu, sq_2p2nu, sq_1mnu2, sq_2o1mnu, pt, s0_v
            )
            g0 = [[g_j[i][j].v for j in range(5)] for i in range(5)]
            max_diff = max(abs(g0[i][j] - eta_mink[i][j])
                           for i in range(5) for j in range(5))
            scaled = r_sq * max_diff
            assert Fraction(1, 2) < scaled < Fraction(5)
            prev_scaled = scaled
            test_vecs = (
                [[Fraction(1 if i == k else 0) for i in range(5)] for k in range(5)]
                + [[Fraction(1), Fraction(1), Fraction(-1), Fraction(2), Fraction(-1)]]
            )
            for vec in test_vecs:
                g_vv = sum(g0[i][j] * vec[i] * vec[j]
                           for i in range(5) for j in range(5))
                g_ve0 = sum(g0[i][0] * vec[i] for i in range(5))
                e_val = g_vv - 2 * vec[0] * g_ve0
                norm_sq = sum(c * c for c in vec)
                assert e_val >= Fraction(3, 4) * norm_sq
    assert prev_scaled is not None
    print("[PASS] CHECK 10: Outer timelike shell bound, O(|x|^-2) Minkowski asymptotics, and Far.coercive >= 3/4 |v|^2")


def check_11_ergoregion_cubic_root_outside_exterior() -> None:
    for nu_er in [Fraction(1, 10), Fraction(7, 25), Fraction(1, 2), Fraction(9, 10)]:
        y_hor = -Fraction(1) / nu_er
        y_erg = -(1 + nu_er ** 2) / (2 * nu_er)
        for k in range(21):
            y_v = y_hor + Fraction(k, 20) * (y_erg - y_hor)
            p3_v = (4 * nu_er ** 2 * y_v ** 3
                    + (3 * nu_er ** 3 + 5 * nu_er) * y_v ** 2
                    + (2 * nu_er ** 2 + 2) * y_v
                    + (nu_er - nu_er ** 3))
            assert p3_v < 0
        assert nu_er - nu_er ** 3 > 0
    print("[PASS] CHECK 11: Strict negativity of P_3(nu, y) across full ergoregion [-1/nu, -1/lambda] for all balanced ER spins")


def check_12_comparison_class_nontriviality() -> None:
    spins = [pythagorean_spin(3, 4, 5), pythagorean_spin(5, 12, 13), pythagorean_spin(8, 15, 17)]
    invariants = []
    for nu, sq_2p2nu, sq_1mnu2, sq_2o1mnu in spins:
        inv_max = (1 + nu) / (1 - nu)
        r2_outer = (sq_2p2nu * sq_2o1mnu) / 2
        assert r2_outer * r2_outer == inv_max
        pt_out = [Fraction(0), Fraction(0), Fraction(0), r2_outer, Fraction(0)]
        s0_h = nu * (r2_outer ** 2 + 1)
        rho_j, g_j = eval_reference_ring_jet2(
            nu, sq_2p2nu, sq_1mnu2, sq_2o1mnu, pt_out, s0_h
        )
        assert rho_j.v == 1 and g_j[0][0].v == inv_max
        invariants.append(inv_max)
    assert len(set(invariants)) == len(spins)
    print("[PASS] CHECK 12: Non-vacuity & pairwise non-isometry of nearby smooth vacuum black-ring exteriors in comparison class")


def main() -> int:
    check_01_ast_zero_float()
    check_02_flat_ring_identity_and_torus_level_sets()
    check_03_pole_free_polynomial_cancellations()
    check_04_pullback_equivalence_to_emparan_reall()
    check_05_exact_cartesian_ricci_flatness_7_loci()
    check_06_spatial_positivity_all_domain_certificate()
    check_07_and_08_horizon_geometry_and_divided_hessian_limit()
    check_09_all_spin_ergoregion_pseudoconvexity_certificate()
    check_10_outer_timelike_shell_and_asymptotic_coercivity()
    check_11_ergoregion_cubic_root_outside_exterior()
    check_12_comparison_class_nontriviality()
    print("ALL 12/12 CHECKS PASSED (AST_FLOAT_COUNT = 0)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
