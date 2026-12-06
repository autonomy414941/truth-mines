#!/usr/bin/env python3
"""Primary computational verifier for quasi-split Bass-Quillen in dimension <= 2.

Verifies the core algebraic identities, zero-tautology constructive factorizations,
Bruhat-Tits pole-order reduction, characteristic-free three-step transitivity,
full SU_2 ~= SL_2 group isomorphism, and real-code-path negative controls for
Theorems 3.1, 3.2, and 4.1.

Uses Python 3 standard library only and explicit RuntimeError checks so every
check remains active under `python3 -E -B -O`.
"""
from __future__ import annotations

import itertools
import random
from typing import Any


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# =============================================================================
# 1. Exact Finite Commutative Rings and Quadratic Etale Algebras
# =============================================================================


class BaseRing:
    """Abstract finite commutative ring R with exact arithmetic."""

    name: str

    def elements(self) -> list[Any]:
        raise NotImplementedError

    def zero(self) -> Any:
        raise NotImplementedError

    def one(self) -> Any:
        raise NotImplementedError

    def add(self, a: Any, b: Any) -> Any:
        raise NotImplementedError

    def sub(self, a: Any, b: Any) -> Any:
        raise NotImplementedError

    def neg(self, a: Any) -> Any:
        return self.sub(self.zero(), a)

    def mul(self, a: Any, b: Any) -> Any:
        raise NotImplementedError

    def inv(self, a: Any) -> Any | None:
        raise NotImplementedError

    def is_unit(self, a: Any) -> bool:
        return self.inv(a) is not None

    def in_jacobson(self, a: Any) -> bool:
        raise NotImplementedError


class ZModRing(BaseRing):
    """Ring Z/mZ (local if m = p^k, semilocal if m has multiple prime factors)."""

    def __init__(self, m: int):
        self.m = m
        self.name = f"Z/{m}Z"
        self._invs: dict[int, int | None] = {}
        for x in range(m):
            inv_x = None
            for y in range(m):
                if (x * y) % m == 1 % m:
                    inv_x = y
                    break
            self._invs[x] = inv_x
        primes: list[int] = []
        n = m
        d = 2
        while d * d <= n:
            if n % d == 0:
                primes.append(d)
                while n % d == 0:
                    n //= d
            d += 1
        if n > 1:
            primes.append(n)
        self.primes = primes

    def elements(self) -> list[int]:
        return list(range(self.m))

    def zero(self) -> int:
        return 0

    def one(self) -> int:
        return 1 % self.m

    def add(self, a: int, b: int) -> int:
        return (a + b) % self.m

    def sub(self, a: int, b: int) -> int:
        return (a - b) % self.m

    def mul(self, a: int, b: int) -> int:
        return (a * b) % self.m

    def inv(self, a: int) -> int | None:
        return self._invs[a % self.m]

    def in_jacobson(self, a: int) -> bool:
        return all(a % p == 0 for p in self.primes)


class F2TruncPolyRing(BaseRing):
    """Local characteristic-2 ring F_2[eps]/(eps^d) with nilpotent maximal ideal."""

    def __init__(self, d: int):
        self.d = d
        self.name = f"F_2[eps]/(eps^{d})"
        self._elts = list(itertools.product((0, 1), repeat=d))
        self._invs: dict[tuple[int, ...], tuple[int, ...] | None] = {}
        one = self.one()
        for a in self._elts:
            if a[0] == 0:
                self._invs[a] = None
            else:
                inv_a = None
                for b in self._elts:
                    if self.mul(a, b) == one:
                        inv_a = b
                        break
                self._invs[a] = inv_a

    def elements(self) -> list[tuple[int, ...]]:
        return self._elts

    def zero(self) -> tuple[int, ...]:
        return (0,) * self.d

    def one(self) -> tuple[int, ...]:
        return (1,) + (0,) * (self.d - 1)

    def add(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        return tuple((x ^ y) for x, y in zip(a, b))

    def sub(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        return self.add(a, b)

    def mul(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        res = [0] * self.d
        for i in range(self.d):
            if a[i]:
                for j in range(self.d - i):
                    res[i + j] ^= b[j]
        return tuple(res)

    def inv(self, a: tuple[int, ...]) -> tuple[int, ...] | None:
        return self._invs[a]

    def in_jacobson(self, a: tuple[int, ...]) -> bool:
        return a[0] == 0


class QuadEtale:
    """Quadratic etale algebra R' = R[t]/(t^2 - t + c_t) over a finite ring R."""

    def __init__(self, base: BaseRing, c_t: Any):
        self.R = base
        self.c_t = c_t
        one = base.one()
        two = base.add(one, one)
        four = base.add(two, two)
        self.disc = base.sub(one, base.mul(four, c_t))
        check(
            base.is_unit(self.disc),
            f"1 - 4 c_t must be a unit for etale algebra over {base.name}",
        )
        self.zero = (base.zero(), base.zero())
        self.one = (one, base.zero())
        self.t = (base.zero(), one)
        self.tbar = (one, base.neg(one))
        self.omega = (base.neg(one), two)
        self.omega_inv = self.inv(self.omega)
        check(self.omega_inv is not None, f"omega must be unit over {base.name}")

    def elements(self) -> list[tuple[Any, Any]]:
        elts = self.R.elements()
        return [(a, b) for a in elts for b in elts]

    def add(self, x: tuple[Any, Any], y: tuple[Any, Any]) -> tuple[Any, Any]:
        return (self.R.add(x[0], y[0]), self.R.add(x[1], y[1]))

    def sub(self, x: tuple[Any, Any], y: tuple[Any, Any]) -> tuple[Any, Any]:
        return (self.R.sub(x[0], y[0]), self.R.sub(x[1], y[1]))

    def neg(self, x: tuple[Any, Any]) -> tuple[Any, Any]:
        return (self.R.neg(x[0]), self.R.neg(x[1]))

    def mul(self, x: tuple[Any, Any], y: tuple[Any, Any]) -> tuple[Any, Any]:
        R = self.R
        x1y1 = R.mul(x[1], y[1])
        c0 = R.sub(R.mul(x[0], y[0]), R.mul(self.c_t, x1y1))
        c1 = R.add(R.add(R.mul(x[0], y[1]), R.mul(x[1], y[0])), x1y1)
        return (c0, c1)

    def conj(self, x: tuple[Any, Any]) -> tuple[Any, Any]:
        return (self.R.add(x[0], x[1]), self.R.neg(x[1]))

    def trace(self, x: tuple[Any, Any]) -> Any:
        R = self.R
        return R.add(R.add(x[0], x[0]), x[1])

    def norm(self, x: tuple[Any, Any]) -> Any:
        R = self.R
        return R.add(
            R.add(R.mul(x[0], x[0]), R.mul(x[0], x[1])),
            R.mul(self.c_t, R.mul(x[1], x[1])),
        )

    def inv(self, x: tuple[Any, Any]) -> tuple[Any, Any] | None:
        n = self.norm(x)
        n_inv = self.R.inv(n)
        if n_inv is None:
            return None
        cx = self.conj(x)
        return (self.R.mul(cx[0], n_inv), self.R.mul(cx[1], n_inv))

    def is_unit(self, x: tuple[Any, Any]) -> bool:
        return self.inv(x) is not None

    def scalar(self, r: Any) -> tuple[Any, Any]:
        return (r, self.R.zero())


def mat_mul(Q: QuadEtale, A: list[list[Any]], B: list[list[Any]]) -> list[list[Any]]:
    n = len(A)
    res = [[Q.zero for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc = Q.zero
            for k in range(n):
                acc = Q.add(acc, Q.mul(A[i][k], B[k][j]))
            res[i][j] = acc
    return res


def mat_dagger(Q: QuadEtale, A: list[list[Any]]) -> list[list[Any]]:
    n = len(A)
    return [[Q.conj(A[j][i]) for j in range(n)] for i in range(n)]


def mat_id(Q: QuadEtale, n: int) -> list[list[Any]]:
    return [[Q.one if i == j else Q.zero for j in range(n)] for i in range(n)]


def mat_det3(Q: QuadEtale, A: list[list[Any]]) -> Any:
    t1 = Q.mul(A[0][0], Q.sub(Q.mul(A[1][1], A[2][2]), Q.mul(A[1][2], A[2][1])))
    t2 = Q.mul(A[0][1], Q.sub(Q.mul(A[1][0], A[2][2]), Q.mul(A[1][2], A[2][0])))
    t3 = Q.mul(A[0][2], Q.sub(Q.mul(A[1][0], A[2][1]), Q.mul(A[1][1], A[2][0])))
    return Q.add(Q.sub(t1, t2), t3)


def su3_H(Q: QuadEtale) -> list[list[Any]]:
    return [
        [Q.zero, Q.zero, Q.one],
        [Q.zero, Q.one, Q.zero],
        [Q.one, Q.zero, Q.zero],
    ]


def is_in_su3(Q: QuadEtale, g: list[list[Any]]) -> bool:
    H = su3_H(Q)
    lhs = mat_mul(Q, mat_mul(Q, mat_dagger(Q, g), H), g)
    return lhs == H and mat_det3(Q, g) == Q.one


def is_su3_elementary_unipotent(Q: QuadEtale, g: list[list[Any]]) -> bool:
    """Strictly check that g lies in U^+(R) or U^-(R) (not merely SU_3(R))."""
    if not is_in_su3(Q, g):
        return False
    if g[0][0] != Q.one or g[1][1] != Q.one or g[2][2] != Q.one:
        return False
    is_upper = g[1][0] == Q.zero and g[2][0] == Q.zero and g[2][1] == Q.zero
    is_lower = g[0][1] == Q.zero and g[0][2] == Q.zero and g[1][2] == Q.zero
    return is_upper or is_lower


def u_plus(Q: QuadEtale, b: Any, c: Any) -> list[list[Any]]:
    check(
        Q.add(Q.add(c, Q.conj(c)), Q.mul(b, Q.conj(b))) == Q.zero,
        "u_plus parameter violates c + cbar + b bbar = 0",
    )
    return [
        [Q.one, Q.neg(Q.conj(b)), c],
        [Q.zero, Q.one, b],
        [Q.zero, Q.zero, Q.one],
    ]


def u_minus(Q: QuadEtale, b: Any, c: Any) -> list[list[Any]]:
    check(
        Q.add(Q.add(c, Q.conj(c)), Q.mul(b, Q.conj(b))) == Q.zero,
        "u_minus parameter violates c + cbar + b bbar = 0",
    )
    return [
        [Q.one, Q.zero, Q.zero],
        [b, Q.one, Q.zero],
        [c, Q.neg(Q.conj(b)), Q.one],
    ]


def weyl_w_factors(Q: QuadEtale, b: Any, c: Any) -> list[list[list[Any]]]:
    """Return the 3 explicit U^+, U^-, U^+ factors of w(b, c)."""
    cbar_inv = Q.inv(Q.conj(c))
    check(cbar_inv is not None, "weyl_w requires unit c")
    b1 = Q.neg(Q.mul(b, cbar_inv))
    b2 = Q.mul(Q.mul(b, c), cbar_inv)
    return [u_plus(Q, b, c), u_minus(Q, b1, cbar_inv), u_plus(Q, b2, c)]


def weyl_w_inv_factors(Q: QuadEtale, b: Any, c: Any) -> list[list[list[Any]]]:
    """Return the 3 explicit U^+, U^-, U^+ factors of w(b, c)^-1."""
    cbar_inv = Q.inv(Q.conj(c))
    check(cbar_inv is not None, "weyl_w_inv requires unit c")
    b1 = Q.neg(Q.mul(b, cbar_inv))
    b2 = Q.mul(Q.mul(b, c), cbar_inv)
    return [
        u_plus(Q, Q.neg(b2), Q.conj(c)),
        u_minus(Q, Q.neg(b1), Q.conj(cbar_inv)),
        u_plus(Q, Q.neg(b), Q.conj(c)),
    ]


def weyl_w(Q: QuadEtale, b: Any, c: Any) -> list[list[Any]]:
    f0, f1, f2 = weyl_w_factors(Q, b, c)
    return mat_mul(Q, mat_mul(Q, f0, f1), f2)


def enumerate_su3_over_small_ring(Q: QuadEtale) -> list[list[list[Any]]]:
    """Enumerate all matrices in SU_3(Q) by isotropic first column + orthogonal completion."""
    elts = Q.elements()
    iso_vecs: list[tuple[Any, Any, Any]] = []
    unit_vecs: list[tuple[Any, Any, Any]] = []
    for x1 in elts:
        for x2 in elts:
            for x3 in elts:
                val = Q.add(
                    Q.add(Q.mul(x1, Q.conj(x3)), Q.mul(x2, Q.conj(x2))),
                    Q.mul(x3, Q.conj(x1)),
                )
                if val == Q.zero and (x1, x2, x3) != (Q.zero, Q.zero, Q.zero):
                    iso_vecs.append((x1, x2, x3))
                if val == Q.one:
                    unit_vecs.append((x1, x2, x3))
    res: list[list[list[Any]]] = []
    for v1 in iso_vecs:
        v3_cands = [
            v3
            for v3 in iso_vecs
            if Q.add(
                Q.add(Q.mul(v1[0], Q.conj(v3[2])), Q.mul(v1[1], Q.conj(v3[1]))),
                Q.mul(v1[2], Q.conj(v3[0])),
            )
            == Q.one
        ]
        for v3 in v3_cands:
            for v2 in unit_vecs:
                h12 = Q.add(
                    Q.add(Q.mul(v1[0], Q.conj(v2[2])), Q.mul(v1[1], Q.conj(v2[1]))),
                    Q.mul(v1[2], Q.conj(v2[0])),
                )
                if h12 != Q.zero:
                    continue
                h32 = Q.add(
                    Q.add(Q.mul(v3[0], Q.conj(v2[2])), Q.mul(v3[1], Q.conj(v2[1]))),
                    Q.mul(v3[2], Q.conj(v2[0])),
                )
                if h32 != Q.zero:
                    continue
                M = [
                    [v1[0], v2[0], v3[0]],
                    [v1[1], v2[1], v3[1]],
                    [v1[2], v2[2], v3[2]],
                ]
                if mat_det3(Q, M) == Q.one:
                    res.append(M)
    return res


def factor_torus_field_unipotents(Q: QuadEtale, a: Any) -> list[list[list[Any]]]:
    """Factor diag(a, abar/a, abar^-1) into explicit U^+ and U^- unipotents over a field."""
    if a == Q.one:
        return []
    S_list: list[tuple[Any, Any]] = []
    for b in Q.elements():
        nb = Q.norm(b)
        for r in Q.R.elements():
            c = Q.sub(Q.mul(Q.scalar(r), Q.omega), Q.mul(Q.scalar(nb), Q.t))
            if Q.is_unit(c):
                S_list.append((b, c))
    for b1, c1 in S_list:
        for b2, c2 in S_list:
            c2_inv = Q.inv(c2)
            if c2_inv is not None and Q.mul(c1, c2_inv) == a:
                return weyl_w_factors(Q, b1, c1) + weyl_w_inv_factors(Q, b2, c2)
    raise RuntimeError(f"Could not factor field torus element {a}")


def factor_su3_field_into_unipotents(Q: QuadEtale, g: list[list[Any]]) -> list[list[list[Any]]]:
    """Factor g in SU_3(k'/k) into a list of explicit U^+(k) and U^-(k) unipotents."""
    left_inv: list[list[list[Any]]] = []
    cur = g
    if not Q.is_unit(cur[0][0]):
        moves: list[tuple[list[list[Any]], list[list[list[Any]]]]] = [
            (weyl_w(Q, Q.zero, Q.omega), weyl_w_inv_factors(Q, Q.zero, Q.omega))
        ]
        for b in Q.elements():
            nb = Q.norm(b)
            for r in Q.R.elements():
                c = Q.sub(Q.mul(Q.scalar(r), Q.omega), Q.mul(Q.scalar(nb), Q.t))
                moves.append((u_plus(Q, b, c), [u_plus(Q, Q.neg(b), Q.conj(c))]))
                moves.append((u_minus(Q, b, c), [u_minus(Q, Q.neg(b), Q.conj(c))]))
        found = False
        for e, e_inv_fs in moves:
            nxt = mat_mul(Q, e, cur)
            if Q.is_unit(nxt[0][0]):
                left_inv.extend(e_inv_fs)
                cur = nxt
                found = True
                break
        if not found:
            for e1, e1_inv in moves:
                if found:
                    break
                for e2, e2_inv in moves:
                    nxt = mat_mul(Q, mat_mul(Q, e1, e2), cur)
                    if Q.is_unit(nxt[0][0]):
                        left_inv.extend(e2_inv + e1_inv)
                        cur = nxt
                        found = True
                        break
        check(found, "Could not bring (1,1) entry to a unit")

    a = cur[0][0]
    a_inv = Q.inv(a)
    check(a_inv is not None, "a unit")
    beta = Q.mul(cur[1][0], a_inv)
    gamma = Q.mul(cur[2][0], a_inv)
    kill = u_minus(Q, Q.neg(beta), Q.conj(gamma))
    left_inv.append(u_minus(Q, beta, gamma))
    cur = mat_mul(Q, kill, cur)

    abar_inv = Q.inv(Q.conj(a))
    check(abar_inv is not None, "abar unit")
    diag_inv = [
        [a_inv, Q.zero, Q.zero],
        [Q.zero, Q.mul(a, abar_inv), Q.zero],
        [Q.zero, Q.zero, Q.conj(a)],
    ]
    upper = mat_mul(Q, diag_inv, cur)
    check(is_su3_elementary_unipotent(Q, upper), "upper factor failed U^+(Q) check")
    diag_factors = factor_torus_field_unipotents(Q, a)
    factors = left_inv + diag_factors + [upper]
    for f in factors:
        check(is_su3_elementary_unipotent(Q, f), "factor not in U^+ union U^-")
    return factors


def build_crt_pair(R: BaseRing, Q: QuadEtale, c_t: Any) -> tuple[Any, Any]:
    """Build the Theorem 3.1 Step 3 CRT pair (b1, delta) for semilocal R."""
    if isinstance(R, ZModRing):
        b1_0, b1_1, de_0, de_1 = 0, 0, 0, 0
        m = R.m
        tmp = m
        for p in R.primes:
            pk = 1
            while tmp % p == 0:
                tmp //= p
                pk *= p
            M_i = m // pk
            inv_Mi = pow(M_i, -1, pk)
            e_i = (M_i * inv_Mi) % m
            if c_t % p != 0:
                b1_0 = (b1_0 + e_i) % m
            else:
                b1_1 = (b1_1 + e_i) % m
                de_0 = (de_0 + e_i) % m
                de_1 = (de_1 + (m - 1) * e_i) % m
        return (b1_0, b1_1), (de_0, de_1)
    if R.is_unit(c_t):
        return Q.one, Q.zero
    return Q.t, Q.tbar


def factor_su3_semilocal_into_unipotents(
    R: BaseRing, Q: QuadEtale, c_t: Any, g: list[list[Any]]
) -> list[list[list[Any]]]:
    """Execute the full Theorem 3.1 Steps 2-3 algorithm over local/semilocal R."""
    lift_factors: list[list[list[Any]]] = []
    if isinstance(R, ZModRing):
        m = R.m
        pp_list: list[tuple[int, int, int]] = []
        tmp = m
        for p in R.primes:
            pk = 1
            while tmp % p == 0:
                tmp //= p
                pk *= p
            M_i = m // pk
            e_i = (M_i * pow(M_i, -1, pk)) % m
            pp_list.append((p, pk, e_i))
        per_prime_params: list[list[tuple[str, tuple[int, int], int]]] = []
        for p, _, _ in pp_list:
            Rp = ZModRing(p)
            Qp = QuadEtale(Rp, c_t % p)
            gp = [[(g[i][j][0] % p, g[i][j][1] % p) for j in range(3)] for i in range(3)]
            fs_p = factor_su3_field_into_unipotents(Qp, gp)
            params_p: list[tuple[str, tuple[int, int], int]] = []
            for f in fs_p:
                if f[1][0] == Qp.zero and f[2][0] == Qp.zero and f[2][1] == Qp.zero:
                    b, c_el = f[1][2], f[0][2]
                    diff = Qp.add(c_el, Qp.mul(Qp.scalar(Qp.norm(b)), Qp.t))
                    r_pair = Qp.mul(diff, Qp.omega_inv)
                    check(r_pair[1] == 0, "r_pair scalar mod p")
                    params_p.append(("+", b, r_pair[0]))
                else:
                    b, c_el = f[1][0], f[2][0]
                    diff = Qp.add(c_el, Qp.mul(Qp.scalar(Qp.norm(b)), Qp.t))
                    r_pair = Qp.mul(diff, Qp.omega_inv)
                    check(r_pair[1] == 0, "r_pair scalar mod p")
                    params_p.append(("-", b, r_pair[0]))
            per_prime_params.append(params_p)
        for idx, (_, _, e_i) in enumerate(pp_list):
            for sign, b_p, r_p in per_prime_params[idx]:
                b_lift = ((b_p[0] * e_i) % m, (b_p[1] * e_i) % m)
                r_lift = (r_p * e_i) % m
                c_lift = Q.sub(Q.mul(Q.scalar(r_lift), Q.omega), Q.mul(Q.scalar(Q.norm(b_lift)), Q.t))
                mat = u_plus(Q, b_lift, c_lift) if sign == "+" else u_minus(Q, b_lift, c_lift)
                lift_factors.append(mat)
    else:
        R2 = ZModRing(2)
        Q2 = QuadEtale(R2, c_t[0])
        g2 = [[(g[i][j][0][0], g[i][j][1][0]) for j in range(3)] for i in range(3)]
        fs2 = factor_su3_field_into_unipotents(Q2, g2)
        for f in fs2:
            if f[1][0] == Q2.zero and f[2][0] == Q2.zero and f[2][1] == Q2.zero:
                b2, c2 = f[1][2], f[0][2]
                diff = Q2.add(c2, Q2.mul(Q2.scalar(Q2.norm(b2)), Q2.t))
                r2 = Q2.mul(diff, Q2.omega_inv)[0]
                b_lift = ((b2[0],) + (0,) * (R.d - 1), (b2[1],) + (0,) * (R.d - 1))
                r_lift = (r2,) + (0,) * (R.d - 1)
                c_lift = Q.sub(Q.mul(Q.scalar(r_lift), Q.omega), Q.mul(Q.scalar(Q.norm(b_lift)), Q.t))
                lift_factors.append(u_plus(Q, b_lift, c_lift))
            else:
                b2, c2 = f[1][0], f[2][0]
                diff = Q2.add(c2, Q2.mul(Q2.scalar(Q2.norm(b2)), Q2.t))
                r2 = Q2.mul(diff, Q2.omega_inv)[0]
                b_lift = ((b2[0],) + (0,) * (R.d - 1), (b2[1],) + (0,) * (R.d - 1))
                r_lift = (r2,) + (0,) * (R.d - 1)
                c_lift = Q.sub(Q.mul(Q.scalar(r_lift), Q.omega), Q.mul(Q.scalar(Q.norm(b_lift)), Q.t))
                lift_factors.append(u_minus(Q, b_lift, c_lift))

    e_mat = mat_id(Q, 3)
    for f in lift_factors:
        e_mat = mat_mul(Q, e_mat, f)
    H = su3_H(Q)
    e_inv = mat_mul(Q, H, mat_mul(Q, mat_dagger(Q, e_mat), H))
    g1 = mat_mul(Q, e_inv, g)
    for i in range(3):
        for j in range(3):
            diff = Q.sub(g1[i][j], Q.one if i == j else Q.zero)
            check(R.in_jacobson(diff[0]) and R.in_jacobson(diff[1]), "Step 2a lift failed mod J")

    a = g1[0][0]
    a_inv = Q.inv(a)
    check(a_inv is not None, "g1[0][0] must be unit in 1 + JR'")
    beta = Q.mul(g1[1][0], a_inv)
    gamma = Q.mul(g1[2][0], a_inv)
    kill = u_minus(Q, Q.neg(beta), Q.conj(gamma))
    g2 = mat_mul(Q, kill, g1)
    check(g2[1][0] == Q.zero and g2[2][0] == Q.zero and g2[2][1] == Q.zero, "Step 2b upper-triangular failed")

    abar_inv = Q.inv(Q.conj(a))
    check(abar_inv is not None, "abar unit")
    diag_inv = [
        [a_inv, Q.zero, Q.zero],
        [Q.zero, Q.mul(a, abar_inv), Q.zero],
        [Q.zero, Q.zero, Q.conj(a)],
    ]
    upper = mat_mul(Q, diag_inv, g2)
    check(is_su3_elementary_unipotent(Q, upper), "Step 2b upper not in U^+(R)")

    u1, v1 = a[0], a[1]
    u1_inv = R.inv(u1)
    check(u1_inv is not None and R.in_jacobson(v1), "a = u1 + v1 t with u1 unit, v1 in J")
    alpha = R.mul(u1_inv, v1)
    a_red = Q.add(Q.one, Q.mul(Q.scalar(alpha), Q.t))
    torus_factors = weyl_w_factors(Q, Q.zero, Q.mul(Q.scalar(u1), Q.omega)) + weyl_w_inv_factors(
        Q, Q.zero, Q.omega
    )
    b1, delta = build_crt_pair(R, Q, c_t)
    b2 = Q.add(b1, Q.mul(Q.scalar(alpha), delta))
    r_val = R.add(Q.trace(Q.mul(b1, Q.conj(delta))), R.mul(alpha, Q.norm(delta)))
    c2 = Q.mul(Q.add(Q.scalar(r_val), Q.mul(Q.tbar, Q.scalar(Q.norm(b2)))), Q.omega_inv)
    c1 = Q.mul(a_red, c2)
    check(Q.is_unit(c1) and Q.is_unit(c2), "CRT c1, c2 must be units")
    torus_factors += weyl_w_factors(Q, b1, c1) + weyl_w_inv_factors(Q, b2, c2)

    all_factors = lift_factors + [u_minus(Q, beta, gamma)] + torus_factors + [upper]
    for f in all_factors:
        check(is_su3_elementary_unipotent(Q, f), "semilocal factor not in U^+ union U^-")
    return all_factors


def verify_theorem_3_1() -> None:
    """Verify Theorem 3.1 with zero-tautology full unipotent factorizations."""
    print("[1/4] Verifying Theorem 3.1 (Universal Semilocal Elementary Generation for SU_3)...")

    configs: list[tuple[str, BaseRing, Any]] = [
        ("F_4/F_2 (inert char 2)", ZModRing(2), 1),
        ("(F_2 x F_2)/F_2 (split char 2)", ZModRing(2), 0),
        ("Z/8 unramified (c_t = 1 in R^x)", ZModRing(8), 1),
        ("Z/8 split-res (c_t = 2 in m)", ZModRing(8), 2),
        ("F_2[eps]/(eps^3) (c_t = 1 in R^x)", F2TruncPolyRing(3), (1, 0, 0)),
        ("F_2[eps]/(eps^3) (c_t = eps in m)", F2TruncPolyRing(3), (0, 1, 0)),
        ("Semilocal Z/6 (mixed c_t=2: in (2), unit mod 3)", ZModRing(6), 2),
        ("Semilocal Z/12 (mixed c_t=2: in (2), unit mod 3)", ZModRing(12), 2),
    ]

    for label, R, c_t in configs:
        Q = QuadEtale(R, c_t)
        elts = Q.elements()

        # 1a. Verify exact Weyl formula w(b, c) on unit pairs (capped at 128 pairs per ring)
        weyl_checked = 0
        for b in elts:
            nb = Q.norm(b)
            for r in R.elements():
                c = Q.sub(Q.mul(Q.scalar(r), Q.omega), Q.mul(Q.scalar(nb), Q.t))
                if Q.is_unit(c):
                    w = weyl_w(Q, b, c)
                    c_inv = Q.inv(c)
                    cbar_inv = Q.inv(Q.conj(c))
                    check(c_inv is not None and cbar_inv is not None, "unit check")
                    expected = [
                        [Q.zero, Q.zero, c],
                        [Q.zero, Q.neg(Q.mul(Q.conj(c), c_inv)), Q.zero],
                        [cbar_inv, Q.zero, Q.zero],
                    ]
                    check(w == expected and is_in_su3(Q, w), f"Weyl identity failed in {label}")
                    weyl_checked += 1
                    if weyl_checked >= 128:
                        break
            if weyl_checked >= 128:
                break

        # 1b. Exhaustive CRT torus check for every alpha in Jac(R)
        j_elts = [a for a in R.elements() if R.in_jacobson(a)]
        b1, delta = build_crt_pair(R, Q, c_t)
        H = su3_H(Q)
        for alpha in j_elts:
            a = Q.add(Q.one, Q.mul(Q.scalar(alpha), Q.t))
            b2 = Q.add(b1, Q.mul(Q.scalar(alpha), delta))
            r_val = R.add(Q.trace(Q.mul(b1, Q.conj(delta))), R.mul(alpha, Q.norm(delta)))
            c2 = Q.mul(Q.add(Q.scalar(r_val), Q.mul(Q.tbar, Q.scalar(Q.norm(b2)))), Q.omega_inv)
            c1 = Q.mul(a, c2)
            check(Q.is_unit(c1) and Q.is_unit(c2), f"CRT units failed in {label}")
            w1 = weyl_w(Q, b1, c1)
            w2 = weyl_w(Q, b2, c2)
            w2_inv = mat_mul(Q, H, mat_mul(Q, mat_dagger(Q, w2), H))
            a_inv = Q.inv(a)
            abar_inv = Q.inv(Q.conj(a))
            check(a_inv is not None and abar_inv is not None, "a unit")
            expected_diag = [
                [a, Q.zero, Q.zero],
                [Q.zero, Q.mul(Q.conj(a), a_inv), Q.zero],
                [Q.zero, Q.zero, abar_inv],
            ]
            check(mat_mul(Q, w1, w2_inv) == expected_diag, f"Torus product failed in {label}")

        # 1c. Exhaustive or full-algorithm constructive factorization into U^+/U^- unipotents
        if isinstance(R, ZModRing) and R.m == 2:
            all_su3 = enumerate_su3_over_small_ring(Q)
            expected_order = 216 if c_t == 1 else 168
            check(len(all_su3) == expected_order, f"Expected |SU_3|={expected_order} in {label}")
            for g in all_su3:
                factors = factor_su3_field_into_unipotents(Q, g)
                prod = mat_id(Q, 3)
                for f in factors:
                    prod = mat_mul(Q, prod, f)
                check(prod == g, f"Constructive factorization mismatch in {label}")
            print(f"    {label}: |SU_3| = {len(all_su3)}, 100% factored into verified U^+/U^- unipotents.")
        else:
            rng = random.Random(42)
            non_big_cell_seen = 0
            for trial in range(20):
                g = mat_id(Q, 3)
                if trial % 2 == 0:
                    g = mat_mul(Q, g, weyl_w(Q, Q.zero, Q.omega))
                for step in range(4):
                    b_s = rng.choice(elts)
                    r_s = rng.choice(R.elements())
                    c_s = Q.sub(Q.mul(Q.scalar(r_s), Q.omega), Q.mul(Q.scalar(Q.norm(b_s)), Q.t))
                    gen = u_plus(Q, b_s, c_s) if step % 2 == 0 else u_minus(Q, b_s, c_s)
                    g = mat_mul(Q, g, gen)
                if not Q.is_unit(g[0][0]):
                    non_big_cell_seen += 1
                factors = factor_su3_semilocal_into_unipotents(R, Q, c_t, g)
                prod = mat_id(Q, 3)
                for f in factors:
                    prod = mat_mul(Q, prod, f)
                check(prod == g, f"Full semilocal factorization mismatch in {label}")
            check(non_big_cell_seen >= 1, f"Expected non-big-cell tests in {label}")
            print(
                f"    {label}: {weyl_checked} Weyl + {len(j_elts)} Jacobson torus + "
                f"20 full mod-J/CRT factorizations ({non_big_cell_seen} outside big cell) passed."
            )


# =============================================================================
# 2. Theorem 3.2: Zero-Tautology Bruhat-Tits Pole-Order Reduction over F_p[y, s]
# =============================================================================


class FpPoly:
    """Univariate polynomial over F_p (exact PID arithmetic)."""

    def __init__(self, p: int, coeffs: list[int]):
        self.p = p
        c = [x % p for x in coeffs]
        while c and c[-1] == 0:
            c.pop()
        self.c = tuple(c)

    def is_zero(self) -> bool:
        return len(self.c) == 0

    def deg(self) -> int:
        return len(self.c) - 1

    def lc(self) -> int:
        return self.c[-1] if self.c else 0

    def __eq__(self, other: object) -> bool:
        return isinstance(other, FpPoly) and self.p == other.p and self.c == other.c

    def __hash__(self) -> int:
        return hash((self.p, self.c))

    def add(self, o: FpPoly) -> FpPoly:
        n = max(len(self.c), len(o.c))
        return FpPoly(
            self.p,
            [((self.c[i] if i < len(self.c) else 0) + (o.c[i] if i < len(o.c) else 0)) % self.p for i in range(n)],
        )

    def sub(self, o: FpPoly) -> FpPoly:
        n = max(len(self.c), len(o.c))
        return FpPoly(
            self.p,
            [((self.c[i] if i < len(self.c) else 0) - (o.c[i] if i < len(o.c) else 0)) % self.p for i in range(n)],
        )

    def neg(self) -> FpPoly:
        return FpPoly(self.p, [(-x) % self.p for x in self.c])

    def mul(self, o: FpPoly) -> FpPoly:
        if self.is_zero() or o.is_zero():
            return FpPoly(self.p, [])
        res = [0] * (len(self.c) + len(o.c) - 1)
        for i, a in enumerate(self.c):
            if a:
                for j, b in enumerate(o.c):
                    res[i + j] = (res[i + j] + a * b) % self.p
        return FpPoly(self.p, res)

    def divmod(self, d: FpPoly) -> tuple[FpPoly, FpPoly]:
        check(not d.is_zero(), "division by zero polynomial")
        rem = list(self.c)
        dd = d.deg()
        inv_lc = pow(d.lc(), -1, self.p)
        q = [0] * max(0, len(rem) - dd)
        while len(rem) - 1 >= dd:
            if rem[-1] != 0:
                shift = len(rem) - 1 - dd
                coef = (rem[-1] * inv_lc) % self.p
                q[shift] = coef
                for j, dc in enumerate(d.c):
                    rem[shift + j] = (rem[shift + j] - coef * dc) % self.p
            rem.pop()
        return FpPoly(self.p, q), FpPoly(self.p, rem)

    @staticmethod
    def xgcd(a: FpPoly, b: FpPoly) -> tuple[FpPoly, FpPoly, FpPoly]:
        p = a.p
        old_r, r = a, b
        old_s, s = FpPoly(p, [1]), FpPoly(p, [])
        old_t, t = FpPoly(p, []), FpPoly(p, [1])
        while not r.is_zero():
            q, rem = old_r.divmod(r)
            old_r, r = r, rem
            old_s, s = s, old_s.sub(q.mul(s))
            old_t, t = t, old_t.sub(q.mul(t))
        if not old_r.is_zero():
            inv_lc = FpPoly(p, [pow(old_r.lc(), -1, p)])
            old_r = old_r.mul(inv_lc)
            old_s = old_s.mul(inv_lc)
            old_t = old_t.mul(inv_lc)
        return old_r, old_s, old_t


class LaurentElem:
    """Element of B'_s = (F_p[y][t]/(t^2 - t + c_t))[s, s^-1]."""

    def __init__(self, p: int, c_t: FpPoly, terms: dict[int, tuple[FpPoly, FpPoly]]):
        self.p = p
        self.c_t = c_t
        self.z = FpPoly(p, [])
        clean: dict[int, tuple[FpPoly, FpPoly]] = {}
        for k, (a0, a1) in terms.items():
            if not a0.is_zero() or not a1.is_zero():
                clean[k] = (a0, a1)
        self.terms = clean

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def min_exp(self) -> int:
        return min(self.terms.keys()) if self.terms else 10**9

    def coeff_at(self, k: int) -> tuple[FpPoly, FpPoly]:
        return self.terms.get(k, (self.z, self.z))

    def shift_s(self, delta: int) -> LaurentElem:
        return LaurentElem(self.p, self.c_t, {k + delta: v for k, v in self.terms.items()})

    def __eq__(self, o: object) -> bool:
        return isinstance(o, LaurentElem) and self.p == o.p and self.terms == o.terms

    def add(self, o: LaurentElem) -> LaurentElem:
        keys = set(self.terms.keys()) | set(o.terms.keys())
        return LaurentElem(
            self.p,
            self.c_t,
            {k: (self.coeff_at(k)[0].add(o.coeff_at(k)[0]), self.coeff_at(k)[1].add(o.coeff_at(k)[1])) for k in keys},
        )

    def sub(self, o: LaurentElem) -> LaurentElem:
        keys = set(self.terms.keys()) | set(o.terms.keys())
        return LaurentElem(
            self.p,
            self.c_t,
            {k: (self.coeff_at(k)[0].sub(o.coeff_at(k)[0]), self.coeff_at(k)[1].sub(o.coeff_at(k)[1])) for k in keys},
        )

    def neg(self) -> LaurentElem:
        return LaurentElem(self.p, self.c_t, {k: (a0.neg(), a1.neg()) for k, (a0, a1) in self.terms.items()})

    def conj(self) -> LaurentElem:
        return LaurentElem(self.p, self.c_t, {k: (a0.add(a1), a1.neg()) for k, (a0, a1) in self.terms.items()})

    def mul(self, o: LaurentElem) -> LaurentElem:
        out: dict[int, tuple[FpPoly, FpPoly]] = {}
        for k1, (a0, a1) in self.terms.items():
            for k2, (b0, b1) in o.terms.items():
                k = k1 + k2
                a1b1 = a1.mul(b1)
                c0 = a0.mul(b0).sub(self.c_t.mul(a1b1))
                c1 = a0.mul(b1).add(a1.mul(b0)).add(a1b1)
                if k in out:
                    p0, p1 = out[k]
                    out[k] = (p0.add(c0), p1.add(c1))
                else:
                    out[k] = (c0, c1)
        return LaurentElem(self.p, self.c_t, out)


def laurent_mat_mul(A: list[list[LaurentElem]], B: list[list[LaurentElem]]) -> list[list[LaurentElem]]:
    n = len(A)
    p, c_t = A[0][0].p, A[0][0].c_t
    z = LaurentElem(p, c_t, {})
    res = [[z for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc = z
            for k in range(n):
                acc = acc.add(A[i][k].mul(B[k][j]))
            res[i][j] = acc
    return res


def laurent_mat_dagger(A: list[list[LaurentElem]]) -> list[list[LaurentElem]]:
    n = len(A)
    return [[A[j][i].conj() for j in range(n)] for i in range(n)]


def laurent_is_su3(g: list[list[LaurentElem]]) -> bool:
    p, c_t = g[0][0].p, g[0][0].c_t
    z = LaurentElem(p, c_t, {})
    one = LaurentElem(p, c_t, {0: (FpPoly(p, [1]), FpPoly(p, []))})
    H = [[z, z, one], [z, one, z], [one, z, z]]
    if laurent_mat_mul(laurent_mat_mul(laurent_mat_dagger(g), H), g) != H:
        return False
    t1 = g[0][0].mul(g[1][1].mul(g[2][2]).sub(g[1][2].mul(g[2][1])))
    t2 = g[0][1].mul(g[1][0].mul(g[2][2]).sub(g[1][2].mul(g[2][0])))
    t3 = g[0][2].mul(g[1][0].mul(g[2][1]).sub(g[1][1].mul(g[2][0])))
    return t1.sub(t2).add(t3) == one


def laurent_is_unipotent(g: list[list[LaurentElem]]) -> bool:
    """Strictly verify g belongs to U^+(B'_s) or U^-(B'_s)."""
    if not laurent_is_su3(g):
        return False
    p, c_t = g[0][0].p, g[0][0].c_t
    z = LaurentElem(p, c_t, {})
    one = LaurentElem(p, c_t, {0: (FpPoly(p, [1]), FpPoly(p, []))})
    if g[0][0] != one or g[1][1] != one or g[2][2] != one:
        return False
    is_up = g[1][0] == z and g[2][0] == z and g[2][1] == z
    is_dn = g[0][1] == z and g[0][2] == z and g[1][2] == z
    return is_up or is_dn


def laurent_u_plus(b: LaurentElem, c: LaurentElem) -> list[list[LaurentElem]]:
    p, c_t = b.p, b.c_t
    z = LaurentElem(p, c_t, {})
    one = LaurentElem(p, c_t, {0: (FpPoly(p, [1]), FpPoly(p, []))})
    check(c.add(c.conj()).add(b.mul(b.conj())) == z, "laurent u_plus invalid")
    return [[one, b.conj().neg(), c], [z, one, b], [z, z, one]]


def laurent_u_minus(b: LaurentElem, c: LaurentElem) -> list[list[LaurentElem]]:
    p, c_t = b.p, b.c_t
    z = LaurentElem(p, c_t, {})
    one = LaurentElem(p, c_t, {0: (FpPoly(p, [1]), FpPoly(p, []))})
    check(c.add(c.conj()).add(b.mul(b.conj())) == z, "laurent u_minus invalid")
    return [[one, z, z], [b, one, z], [c, b.conj().neg(), one]]


def factor_sl2_fppoly(p: int, a: FpPoly, b: FpPoly, c: FpPoly, d: FpPoly) -> list[tuple[str, FpPoly]]:
    """Factor [[a, b], [c, d]] in SL_2(F_p[y]) into elementary transvections e12(q), e21(q)."""
    left_inv: list[tuple[str, FpPoly]] = []
    cur = [[a, b], [c, d]]
    one = FpPoly(p, [1])
    while not cur[1][0].is_zero():
        if cur[0][0].is_zero() or cur[0][0].deg() < cur[1][0].deg():
            cur = [[cur[1][0], cur[1][1]], [cur[0][0].neg(), cur[0][1].neg()]]
            left_inv.extend([("12", one.neg()), ("21", one), ("12", one.neg())])
        q, _ = cur[0][0].divmod(cur[1][0])
        cur = [
            [cur[0][0].sub(q.mul(cur[1][0])), cur[0][1].sub(q.mul(cur[1][1]))],
            cur[1],
        ]
        left_inv.append(("12", q))
        if cur[0][0].is_zero():
            cur = [[cur[1][0], cur[1][1]], [cur[0][0].neg(), cur[0][1].neg()]]
            left_inv.extend([("12", one.neg()), ("21", one), ("12", one.neg())])
    check(cur[0][0].deg() == 0 and cur[1][1].deg() == 0, "SL_2 diagonal must be unit constants")
    u = cur[0][0].lc()
    u_inv = pow(u, -1, p)
    # Whitehead factorization: w(u) * w(-1) = diag(u, u^-1) where w(t) = e12(t) e21(-t^-1) e12(t)
    u_p = FpPoly(p, [u])
    ui_p = FpPoly(p, [u_inv])
    diag_fs: list[tuple[str, FpPoly]] = []
    if u != 1:
        diag_fs = [
            ("12", u_p),
            ("21", ui_p.neg()),
            ("12", u_p),
            ("12", one.neg()),
            ("21", one),
            ("12", one.neg()),
        ]
    top_right = cur[0][1].mul(ui_p)
    tail = [("12", top_right)] if not top_right.is_zero() else []
    ops = left_inv + diag_fs + tail
    M = [[one, FpPoly(p, [])], [FpPoly(p, []), one]]
    for kind, poly in ops:
        if kind == "12":
            M = [
                [M[0][0], M[0][0].mul(poly).add(M[0][1])],
                [M[1][0], M[1][0].mul(poly).add(M[1][1])],
            ]
        else:
            M = [
                [M[0][0].add(M[0][1].mul(poly)), M[0][1]],
                [M[1][0].add(M[1][1].mul(poly)), M[1][1]],
            ]
    check(M == [[a, b], [c, d]], "SL_2(F_p[y]) elementary factorization mismatch")
    return ops


def verify_theorem_3_2() -> None:
    """Verify Theorem 3.2 constructively, factoring U, W', and t_s into verified U^+/U^- unipotents."""
    print("[2/4] Verifying Theorem 3.2 (Bruhat-Tits Pole-Order Reduction for SU_3(B'_s/B_s))...")

    for p, c_const in [(2, 1), (3, 2)]:
        c_t = FpPoly(p, [c_const])
        z_p = FpPoly(p, [])
        one_p = FpPoly(p, [1])
        two_p = FpPoly(p, [2 % p])
        y_p = FpPoly(p, [0, 1])

        def L_const(a0: FpPoly, a1: FpPoly, exp: int = 0) -> LaurentElem:
            return LaurentElem(p, c_t, {exp: (a0, a1)})

        omega = L_const(one_p.neg(), two_p)
        disc_inv = pow((1 - 4 * c_const) % p, -1, p)
        omega_inv = L_const(FpPoly(p, [(-disc_inv) % p]), FpPoly(p, [(2 * disc_inv) % p]))
        check(omega.mul(omega_inv) == L_const(one_p, z_p), f"omega_inv failed mod {p}")
        t_el = L_const(z_p, one_p)

        def make_up(b: LaurentElem, r_el: LaurentElem) -> list[list[LaurentElem]]:
            c = r_el.mul(omega).sub(b.mul(b.conj()).mul(t_el))
            return laurent_u_plus(b, c)

        def make_um(b: LaurentElem, r_el: LaurentElem) -> list[list[LaurentElem]]:
            c = r_el.mul(omega).sub(b.mul(b.conj()).mul(t_el))
            return laurent_u_minus(b, c)

        def iota_e12(r_el: LaurentElem) -> list[list[LaurentElem]]:
            return laurent_u_plus(L_const(z_p, z_p), r_el.mul(omega_inv))

        def iota_e21(r_el: LaurentElem) -> list[list[LaurentElem]]:
            return laurent_u_minus(L_const(z_p, z_p), r_el.mul(omega))

        def whitehead_ts_unipotents() -> list[list[list[LaurentElem]]]:
            s1 = L_const(one_p, z_p, 1)
            sm1 = L_const(one_p, z_p, -1)
            o1 = L_const(one_p, z_p, 0)
            return [
                iota_e12(s1),
                iota_e21(sm1.neg()),
                iota_e12(s1),
                iota_e12(o1.neg()),
                iota_e21(o1),
                iota_e12(o1.neg()),
            ]

        y2_y_1 = y_p.mul(y_p).add(y_p).add(one_p)
        zL = L_const(z_p, z_p)
        oneL = L_const(one_p, z_p)
        g_sl2 = [
            [L_const(y_p.add(one_p).neg(), z_p, 0), zL, L_const(one_p.neg(), z_p, -1).mul(omega_inv)],
            [zL, oneL, zL],
            [L_const(y2_y_1, z_p, 1).mul(omega), zL, L_const(y_p, z_p, 0)],
        ]
        g1 = make_up(L_const(y_p, one_p, -1), L_const(y_p.mul(y_p).add(one_p), z_p, -2))
        g2 = make_um(L_const(one_p, y_p, 0), L_const(y_p, z_p, 0))
        g3 = make_up(L_const(y_p.add(one_p), y_p, -1), L_const(y_p.add(one_p), z_p, -1))
        g_int = make_um(L_const(one_p, one_p, 0), L_const(y_p, z_p, 0))
        g = laurent_mat_mul(laurent_mat_mul(laurent_mat_mul(laurent_mat_mul(g_sl2, g1), g2), g3), g_int)
        check(laurent_is_su3(g), f"Test matrix not in SU_3 mod {p}")

        def pole_order(M: list[list[LaurentElem]]) -> int:
            me = min(M[i][j].min_exp() for i in range(3) for j in range(3))
            return max(0, -me)

        def rp_add(u: tuple[FpPoly, FpPoly], v: tuple[FpPoly, FpPoly]) -> tuple[FpPoly, FpPoly]:
            return (u[0].add(v[0]), u[1].add(v[1]))

        def rp_sub(u: tuple[FpPoly, FpPoly], v: tuple[FpPoly, FpPoly]) -> tuple[FpPoly, FpPoly]:
            return (u[0].sub(v[0]), u[1].sub(v[1]))

        def rp_mul(u: tuple[FpPoly, FpPoly], v: tuple[FpPoly, FpPoly]) -> tuple[FpPoly, FpPoly]:
            u1v1 = u[1].mul(v[1])
            return (
                u[0].mul(v[0]).sub(c_t.mul(u1v1)),
                u[0].mul(v[1]).add(u[1].mul(v[0])).add(u1v1),
            )

        def rp_conj(u: tuple[FpPoly, FpPoly]) -> tuple[FpPoly, FpPoly]:
            return (u[0].add(u[1]), u[1].neg())

        def rp_is_zero(u: tuple[FpPoly, FpPoly]) -> bool:
            return u[0].is_zero() and u[1].is_zero()

        def rp_deg(u: tuple[FpPoly, FpPoly]) -> int:
            return max(u[0].deg(), u[1].deg())

        def rp_lc_inv(u: tuple[FpPoly, FpPoly]) -> tuple[FpPoly, FpPoly]:
            d = rp_deg(u)
            a0 = u[0].c[d] if d < len(u[0].c) else 0
            a1 = u[1].c[d] if d < len(u[1].c) else 0
            nrm = (a0 * a0 + a0 * a1 + c_const * a1 * a1) % p
            inv_n = pow(nrm, -1, p)
            return (FpPoly(p, [((a0 + a1) * inv_n) % p]), FpPoly(p, [((-a1) * inv_n) % p]))

        def rp_divmod(
            a: tuple[FpPoly, FpPoly], b: tuple[FpPoly, FpPoly]
        ) -> tuple[tuple[FpPoly, FpPoly], tuple[FpPoly, FpPoly]]:
            rem = a
            db = rp_deg(b)
            inv_lb = rp_lc_inv(b)
            q = (z_p, z_p)
            while not rp_is_zero(rem) and rp_deg(rem) >= db:
                dr = rp_deg(rem)
                shift = dr - db
                r0 = rem[0].c[dr] if dr < len(rem[0].c) else 0
                r1 = rem[1].c[dr] if dr < len(rem[1].c) else 0
                c_coef = rp_mul((FpPoly(p, [r0]), FpPoly(p, [r1])), inv_lb)
                term = rp_mul(c_coef, (FpPoly(p, [0] * shift + [1]), z_p))
                q = rp_add(q, term)
                rem = rp_sub(rem, rp_mul(term, b))
            return q, rem

        def rp_xgcd(
            a: tuple[FpPoly, FpPoly], b: tuple[FpPoly, FpPoly]
        ) -> tuple[tuple[FpPoly, FpPoly], tuple[FpPoly, FpPoly], tuple[FpPoly, FpPoly]]:
            or_, r = a, b
            os_, s = (one_p, z_p), (z_p, z_p)
            ot_, t = (z_p, z_p), (one_p, z_p)
            while not rp_is_zero(r):
                q, rem = rp_divmod(or_, r)
                or_, r = r, rem
                os_, s = s, rp_sub(os_, rp_mul(q, s))
                ot_, t = t, rp_sub(ot_, rp_mul(q, t))
            if not rp_is_zero(or_):
                inv_l = rp_lc_inv(or_)
                or_ = rp_mul(or_, inv_l)
                os_ = rp_mul(os_, inv_l)
                ot_ = rp_mul(ot_, inv_l)
            return or_, os_, ot_

        def rp_h(u: list[tuple[FpPoly, FpPoly]], v: list[tuple[FpPoly, FpPoly]]) -> tuple[FpPoly, FpPoly]:
            return rp_add(
                rp_add(rp_mul(u[0], rp_conj(v[2])), rp_mul(u[1], rp_conj(v[1]))),
                rp_mul(u[2], rp_conj(v[0])),
            )

        def factor_su3_fppoly_unipotents(U_mat: list[list[LaurentElem]]) -> list[list[list[LaurentElem]]]:
            """Factor U_mat in SU_3(F_{p^2}[y]/F_p[y]) into verified integral U^+/U^- unipotents."""
            cur = [[U_mat[i][j].coeff_at(0) for j in range(3)] for i in range(3)]
            left_inv_L: list[list[list[LaurentElem]]] = []

            def rp_mat_mul(A: list[list[tuple[FpPoly, FpPoly]]], B: list[list[tuple[FpPoly, FpPoly]]]) -> list[list[tuple[FpPoly, FpPoly]]]:
                return [
                    [
                        rp_add(rp_add(rp_mul(A[i][0], B[0][j]), rp_mul(A[i][1], B[1][j])), rp_mul(A[i][2], B[2][j]))
                        for j in range(3)
                    ]
                    for i in range(3)
                ]

            def rp_up(b: tuple[FpPoly, FpPoly], c: tuple[FpPoly, FpPoly]) -> list[list[tuple[FpPoly, FpPoly]]]:
                return [
                    [(one_p, z_p), (rp_conj(b)[0].neg(), rp_conj(b)[1].neg()), c],
                    [(z_p, z_p), (one_p, z_p), b],
                    [(z_p, z_p), (z_p, z_p), (one_p, z_p)],
                ]

            def rp_um(b: tuple[FpPoly, FpPoly], c: tuple[FpPoly, FpPoly]) -> list[list[tuple[FpPoly, FpPoly]]]:
                return [
                    [(one_p, z_p), (z_p, z_p), (z_p, z_p)],
                    [b, (one_p, z_p), (z_p, z_p)],
                    [c, (rp_conj(b)[0].neg(), rp_conj(b)[1].neg()), (one_p, z_p)],
                ]

            om_rp = omega.coeff_at(0)
            omi_rp = omega_inv.coeff_at(0)
            for _ in range(40):
                c0, c1, c2 = cur[0][0], cur[1][0], cur[2][0]
                if rp_is_zero(c1) and rp_is_zero(c2):
                    break
                if not rp_is_zero(c0) and (rp_is_zero(c2) or rp_deg(c2) >= rp_deg(c0)):
                    q1, _ = rp_divmod(c1, c0)
                    b_use = (q1[0].neg(), q1[1].neg())
                    c0_nb = rp_mul(b_use, rp_conj(b_use))
                    c_base = rp_mul((c0_nb[0].neg(), c0_nb[1].neg()), (z_p, one_p))
                    rem_c2 = rp_sub(c2, rp_mul(rp_conj(b_use), c1))
                    target = rp_add(rem_c2, rp_mul(c_base, c0))
                    q_t, _ = rp_divmod(rp_mul(target, omi_rp), c0)
                    # Extract R-scalar part r_use in F_p[y] matching the skew-Hermitian leading part
                    r_use = q_t[0].neg()
                    c_use = rp_add(rp_mul((r_use, z_p), om_rp), c_base)
                    if not (rp_is_zero(b_use) and rp_is_zero(c_use)):
                        cur = rp_mat_mul(rp_um(b_use, c_use), cur)
                        left_inv_L.append(
                            laurent_u_minus(
                                L_const(b_use[0].neg(), b_use[1].neg()),
                                L_const(rp_conj(c_use)[0], rp_conj(c_use)[1]),
                            )
                        )
                        continue
                if not rp_is_zero(c2):
                    q1, _ = rp_divmod(c1, c2)
                    b_use = (q1[0].neg(), q1[1].neg())
                    c0_nb = rp_mul(b_use, rp_conj(b_use))
                    c_base = rp_mul((c0_nb[0].neg(), c0_nb[1].neg()), (z_p, one_p))
                    rem_c0 = rp_sub(c0, rp_mul(rp_conj(b_use), c1))
                    target = rp_add(rem_c0, rp_mul(c_base, c2))
                    q_t, _ = rp_divmod(rp_mul(target, omi_rp), c2)
                    r_use = q_t[0].neg()
                    c_use = rp_add(rp_mul((r_use, z_p), om_rp), c_base)
                    if not (rp_is_zero(b_use) and rp_is_zero(c_use)):
                        cur = rp_mat_mul(rp_up(b_use, c_use), cur)
                        left_inv_L.append(
                            laurent_u_plus(
                                L_const(b_use[0].neg(), b_use[1].neg()),
                                L_const(rp_conj(c_use)[0], rp_conj(c_use)[1]),
                            )
                        )
                        continue
                w_om_rp = [
                    [(z_p, z_p), (z_p, z_p), om_rp],
                    [(z_p, z_p), (one_p, z_p), (z_p, z_p)],
                    [(omi_rp[0].neg(), omi_rp[1].neg()), (z_p, z_p), (z_p, z_p)],
                ]
                cur = rp_mat_mul(w_om_rp, cur)
                om_neg = omega.neg()
                left_inv_L.extend([
                    laurent_u_plus(zL, om_neg),
                    laurent_u_minus(zL, omega_inv),
                    laurent_u_plus(zL, om_neg),
                ])

            check(rp_is_zero(cur[1][0]) and rp_is_zero(cur[2][0]) and rp_is_zero(cur[2][1]), "U0 descent failed")
            check(rp_deg(cur[0][0]) == 0, "U0 diagonal must be constant")
            Q_fin = QuadEtale(ZModRing(p), c_const)
            a_const = (
                cur[0][0][0].c[0] if cur[0][0][0].c else 0,
                cur[0][0][1].c[0] if cur[0][0][1].c else 0,
            )
            diag_fin = factor_torus_field_unipotents(Q_fin, a_const)
            diag_L: list[list[list[LaurentElem]]] = [
                [[L_const(FpPoly(p, [f[i][j][0]]), FpPoly(p, [f[i][j][1]])) for j in range(3)] for i in range(3)]
                for f in diag_fin
            ]
            a_inv_rp = rp_lc_inv(cur[0][0])
            ab_inv_rp = rp_lc_inv(rp_conj(cur[0][0]))
            b_u = rp_mul(rp_mul(cur[0][0], ab_inv_rp), cur[1][2])
            c_u = rp_mul(a_inv_rp, cur[0][2])
            upper_L = laurent_u_plus(L_const(b_u[0], b_u[1]), L_const(c_u[0], c_u[1]))
            factors_L = left_inv_L + diag_L + [upper_L]
            prod = [[oneL if i == j else zL for j in range(3)] for i in range(3)]
            for f in factors_L:
                check(laurent_is_unipotent(f) and pole_order(f) == 0, "U factor not integral unipotent")
                prod = laurent_mat_mul(prod, f)
            check(prod == U_mat, "U_mat elementary factorization mismatch")
            return factors_L

        k_init = pole_order(g)
        check(k_init == 4, f"Expected pole order 4, got {k_init}")
        cur = g
        all_left_unipotents: list[list[list[LaurentElem]]] = []
        nontrivial_q0_seen = False

        while True:
            k = pole_order(cur)
            if k == 0:
                break
            M = [[cur[i][j].shift_s(k) for j in range(3)] for i in range(3)]
            Mt = [[M[i][j].coeff_at(0) for j in range(3)] for i in range(3)]
            col_vec = next(
                ([Mt[0][j], Mt[1][j], Mt[2][j]] for j in range(3) if any(not rp_is_zero(Mt[i][j]) for i in range(3))),
                None,
            )
            check(col_vec is not None, "M_tilde must be nonzero")
            g01, _, _ = rp_xgcd(col_vec[0], col_vec[1])
            g012, _, _ = rp_xgcd(g01, col_vec[2])
            w0 = []
            for x in col_vec:
                q_sat, rem_sat = rp_divmod(x, g012)
                check(rp_is_zero(rem_sat), "saturation division must have zero remainder")
                w0.append(q_sat)
            check(rp_is_zero(rp_h(w0, w0)), "w0 must be isotropic")

            d1, s1, t1 = rp_xgcd(rp_conj(w0[2]), rp_conj(w0[1]))
            d2, s2, t2 = rp_xgcd(d1, rp_conj(w0[0]))
            check(rp_deg(d2) == 0 and not rp_is_zero(d2), "w0 unimodular")
            inv_d2 = rp_lc_inv(d2)
            w3 = [rp_mul(rp_mul(s1, s2), inv_d2), rp_mul(rp_mul(t1, s2), inv_d2), rp_mul(t2, inv_d2)]
            scale = rp_mul(rp_h(w3, w3), (z_p, one_p))
            w3p = [rp_sub(w3[i], rp_mul(scale, w0[i])) for i in range(3)]
            a_row = [rp_conj(w0[2]), rp_conj(w0[1]), rp_conj(w0[0])]
            b_row = [rp_conj(w3p[2]), rp_conj(w3p[1]), rp_conj(w3p[0])]
            w2_raw = [
                rp_sub(rp_mul(a_row[1], b_row[2]), rp_mul(a_row[2], b_row[1])),
                rp_sub(rp_mul(a_row[2], b_row[0]), rp_mul(a_row[0], b_row[2])),
                rp_sub(rp_mul(a_row[0], b_row[1]), rp_mul(a_row[1], b_row[0])),
            ]
            P_mat = [[w0[i], w2_raw[i], w3p[i]] for i in range(3)]
            det_P = rp_add(
                rp_sub(
                    rp_mul(P_mat[0][0], rp_sub(rp_mul(P_mat[1][1], P_mat[2][2]), rp_mul(P_mat[1][2], P_mat[2][1]))),
                    rp_mul(P_mat[0][1], rp_sub(rp_mul(P_mat[1][0], P_mat[2][2]), rp_mul(P_mat[1][2], P_mat[2][0]))),
                ),
                rp_mul(P_mat[0][2], rp_sub(rp_mul(P_mat[1][0], P_mat[2][1]), rp_mul(P_mat[1][1], P_mat[2][0]))),
            )
            inv_det = rp_lc_inv(det_P)
            w2p = [rp_mul(x, inv_det) for x in w2_raw]
            Q_mat = [[w0[i], w2p[i], w3p[i]] for i in range(3)]
            Q_L = [[L_const(Q_mat[i][j][0], Q_mat[i][j][1]) for j in range(3)] for i in range(3)]
            HL = [[zL, zL, oneL], [zL, oneL, zL], [oneL, zL, zL]]
            U = laurent_mat_mul(HL, laurent_mat_mul(laurent_mat_dagger(Q_L), HL))

            U_unips = factor_su3_fppoly_unipotents(U)

            M1 = laurent_mat_mul(U, M)
            for j in range(3):
                check(rp_is_zero(M1[1][j].coeff_at(0)) and rp_is_zero(M1[2][j].coeff_at(0)), "rows 2,3 div by s")

            a1 = [M1[0][j].coeff_at(0) for j in range(3)]
            b3 = [M1[2][j].coeff_at(1) for j in range(3)]
            i0 = next((j for j in range(3) if not rp_is_zero(a1[j])), None)
            check(i0 is not None, "row 1 of M1 mod s must be nonzero")
            num_rp = rp_mul(rp_mul(b3[i0], rp_conj(a1[i0])), omega_inv.coeff_at(0))
            den_rp = rp_mul(a1[i0], rp_conj(a1[i0]))
            check(num_rp[1].is_zero() and den_rp[1].is_zero(), "mu in Frac(R)")
            g_pq, _, _ = FpPoly.xgcd(num_rp[0], den_rp[0])
            p0, r_p0 = num_rp[0].divmod(g_pq)
            q0, r_q0 = den_rp[0].divmod(g_pq)
            check(r_p0.is_zero() and r_q0.is_zero(), "gcd division remainder must be 0")
            if q0.deg() >= 1:
                nontrivial_q0_seen = True
            g_chk, x0, neg_y0 = FpPoly.xgcd(q0, p0)
            check(g_chk == one_p, "p0, q0 coprime")
            y0 = neg_y0.neg()

            sl2_ops = factor_sl2_fppoly(p, x0, y0.neg(), p0.neg(), q0)
            W_unips: list[list[list[LaurentElem]]] = [
                iota_e12(L_const(poly, z_p, -1)) if kind == "12" else iota_e21(L_const(poly, z_p, 1))
                for kind, poly in sl2_ops
            ]
            step_unips = whitehead_ts_unipotents() + W_unips + U_unips
            for u_mat in step_unips:
                check(laurent_is_unipotent(u_mat), "step factor not in U^+(B'_s) union U^-(B'_s)")

            nxt = cur
            for u_mat in reversed(step_unips):
                nxt = laurent_mat_mul(u_mat, nxt)
            k_next = pole_order(nxt)
            check(k_next <= k - 1, f"Pole order failed to drop: {k} -> {k_next}")
            all_left_unipotents = step_unips + all_left_unipotents
            cur = nxt

        check(nontrivial_q0_seen, f"Expected nontrivial y-denominator q0 mod {p}")
        check(pole_order(cur) == 0 and laurent_is_su3(cur), "final matrix in SU_3(B'/B)")
        print(
            f"    char {p} (R'=F_{p**2}[y]): pole order {k_init} -> 0 using "
            f"{len(all_left_unipotents)} verified U^+/U^- unipotents (nontrivial q0 exercised)."
        )


# =============================================================================
# 3. Theorem 4.1: Surjective Stability, Transitivity, and Full SU_2 ~= SL_2
# =============================================================================


def step2_su4_has_solution(x1: int, y1: int, x2: int, y2: int) -> bool:
    """Shared Step 2 existence test for SU_4 over F_2 x F_2."""
    return any(((x1 + a * y1) % 2 != 0) and ((x2 - a * y2) % 2 != 0) for a in (0, 1))


def verify_theorem_4_1() -> None:
    """Verify Theorem 4.1(a)-(c): F_2 x F_2 cases, constructive transitivity, and full SU_2 ~= SL_2."""
    print("[3/4] Verifying Theorem 4.1 (Surjective Stability, Transitivity & SU_2 ~= SL_2)...")

    # 3a. Exhaustive check of SU_4 (m=2) Subcase IIb over F_2 x F_2
    iso_su4_count = 0
    for x1, y1, x2, y2 in itertools.product((0, 1), repeat=4):
        if (x1, y1) == (0, 0) or (x2, y2) == (0, 0):
            continue
        if (x1 * y2 + y1 * x2) % 2 != 0:
            continue
        iso_su4_count += 1
        check(step2_su4_has_solution(x1, y1, x2, y2), f"SU_4 Step 2 failed on isotropic {(x1, y1, x2, y2)}")
    check(iso_su4_count == 3, f"Expected 3 nonzero isotropic pairs over F_2 x F_2, got {iso_su4_count}")

    # 3b. Exhaustive check of SU_5 (m=2) Subcase IIb over F_2 x F_2 (all 4 cases of (z1, z2))
    iso_su5_count = 0
    for x1, y1, z1, x2, y2, z2 in itertools.product((0, 1), repeat=6):
        if (x1, y1, z1) == (0, 0, 0) or (x2, y2, z2) == (0, 0, 0):
            continue
        if (x1 * y2 + y1 * x2 + z1 * z2) % 2 != 0:
            continue
        iso_su5_count += 1
        if z1 == 0 and z2 == 0:
            b1, b2 = 0, 0
            A_cand = next((a for a in (0, 1) if (x1 + a * y1) % 2 and (x2 - a * y2) % 2), None)
            check(A_cand is not None, "SU_5 Case 1 must have a valid A in F_2")
            A = A_cand
        elif z1 == 1 and z2 == 0:
            b1 = 0
            A = 0 if x2 else 1
            b2 = 0 if (x1 + A * y1) % 2 else 1
        elif z1 == 0 and z2 == 1:
            b2 = 0
            A = 0 if x1 else 1
            b1 = 0 if (x2 - A * y2) % 2 else 1
        else:
            A = 0
            if x2 == 1:
                b1 = 0
                b2 = 0 if x1 else 1
            else:
                check(x1 == 1, "SU_5 Case 4 isotropy check")
                b2, b1 = 0, 1
        xp1 = (x1 - b2 * z1 + A * y1) % 2
        xp2 = (x2 - b1 * (z2 + b2 * y2) - A * y2) % 2
        check(xp1 == 1 and xp2 == 1, f"SU_5 Step 2 failed on {(x1, y1, z1, x2, y2, z2)}")
    check(iso_su5_count == 21, f"Expected 21 isotropic configurations for SU_5, got {iso_su5_count}")

    # 3c. Exhaustive check of SU_6 (m=3) rank-1 matrix A = c d^T construction over F_2 x F_2
    for y1 in itertools.product((0, 1), repeat=2):
        if y1 == (0, 0):
            continue
        for x2 in itertools.product((0, 1), repeat=2):
            if x2 == (0, 0):
                continue
            for y2 in itertools.product((0, 1), repeat=2):
                d_cands = [
                    d
                    for d in itertools.product((0, 1), repeat=2)
                    if (d[0] * y1[0] + d[1] * y1[1]) % 2 == 1 and d != x2
                ]
                check(len(d_cands) >= 1, "rank-1 d choice failed over F_2^2")
                d, c = d_cands[0], (1, 0)
                # Explicitly form 2x2 matrix A = c d^T and verify both A y1 != 0 and x2 - A^T y2 != 0
                A_mat = [[(c[i] * d[j]) % 2 for j in range(2)] for i in range(2)]
                Ay1 = tuple((A_mat[i][0] * y1[0] + A_mat[i][1] * y1[1]) % 2 for i in range(2))
                ATy2 = tuple((A_mat[0][i] * y2[0] + A_mat[1][i] * y2[1]) % 2 for i in range(2))
                xp2 = tuple((x2[i] - ATy2[i]) % 2 for i in range(2))
                check(Ay1 != (0, 0) and xp2 != (0, 0), "SU_6 rank-1 matrix action failed")

    # 3d. Constructive matrix 3-step transitivity for SU_4 and SU_5 over F_4/F_2 and F_9/F_3
    def _dot(Q: QuadEtale, row: list[Any], v: list[Any]) -> Any:
        acc = Q.zero
        for a, b in zip(row, v):
            acc = Q.add(acc, Q.mul(a, b))
        return acc

    def check_su4_transitivity(p: int, c_val: int) -> int:
        Q = QuadEtale(ZModRing(p), c_val)
        H4 = [
            [Q.zero, Q.zero, Q.one, Q.zero],
            [Q.zero, Q.zero, Q.zero, Q.one],
            [Q.one, Q.zero, Q.zero, Q.zero],
            [Q.zero, Q.one, Q.zero, Q.zero],
        ]

        def apply_el4(M: list[list[Any]], v: list[Any]) -> list[Any]:
            check(mat_mul(Q, mat_mul(Q, mat_dagger(Q, M), H4), M) == H4, "SU_4 elementary must preserve H4")
            return [_dot(Q, M[i], v) for i in range(4)]

        def su4_up(s00: Any, s01: Any, s11: Any) -> list[list[Any]]:
            return [
                [Q.one, Q.zero, s00, s01],
                [Q.zero, Q.one, Q.neg(Q.conj(s01)), s11],
                [Q.zero, Q.zero, Q.one, Q.zero],
                [Q.zero, Q.zero, Q.zero, Q.one],
            ]

        def su4_um(s00: Any, s01: Any, s11: Any) -> list[list[Any]]:
            return [
                [Q.one, Q.zero, Q.zero, Q.zero],
                [Q.zero, Q.one, Q.zero, Q.zero],
                [s00, s01, Q.one, Q.zero],
                [Q.neg(Q.conj(s01)), s11, Q.zero, Q.one],
            ]

        def su4_hyp(a00: Any, a01: Any, a10: Any, a11: Any) -> list[list[Any]]:
            return [
                [a00, a01, Q.zero, Q.zero],
                [a10, a11, Q.zero, Q.zero],
                [Q.zero, Q.zero, Q.conj(a11), Q.neg(Q.conj(a10))],
                [Q.zero, Q.zero, Q.neg(Q.conj(a01)), Q.conj(a00)],
            ]

        elts = Q.elements()
        rng = random.Random(100 + p)
        iso_vecs: list[list[Any]] = []
        if p == 2:
            for v in itertools.product(elts, repeat=4):
                if all(x == Q.zero for x in v):
                    continue
                val = Q.add(
                    Q.add(Q.mul(v[0], Q.conj(v[2])), Q.mul(v[2], Q.conj(v[0]))),
                    Q.add(Q.mul(v[1], Q.conj(v[3])), Q.mul(v[3], Q.conj(v[1]))),
                )
                if val == Q.zero:
                    iso_vecs.append(list(v))
            check(len(iso_vecs) == 135, "Expected 135 isotropic vectors in (F_4)^4")
        else:
            seen_set: set[tuple[Any, ...]] = set()
            # Explicitly cover all Step 1 x1 = 0 branches
            for seed_v in [
                (Q.zero, Q.one, Q.zero, Q.zero),
                (Q.zero, Q.zero, Q.one, Q.zero),
                (Q.zero, Q.zero, Q.zero, Q.one),
            ]:
                seen_set.add(seed_v)
            while len(seen_set) < 40:
                x1, x2, y2 = rng.choice(elts), rng.choice(elts), rng.choice(elts)
                if x1 == Q.zero:
                    continue
                rhs = Q.neg(Q.add(Q.mul(x2, Q.conj(y2)), Q.mul(y2, Q.conj(x2))))
                x1b_inv = Q.inv(Q.conj(x1))
                check(x1b_inv is not None, "x1 unit")
                y1 = Q.mul(Q.mul(rhs, Q.t), x1b_inv)
                seen_set.add((x1, x2, y1, y2))
            iso_vecs = [list(t) for t in seen_set]

        for v0 in iso_vecs:
            v = list(v0)
            if v[0] == Q.zero:
                if v[1] != Q.zero:
                    v = apply_el4(su4_hyp(Q.one, Q.one, Q.zero, Q.one), v)
                elif v[2] != Q.zero:
                    v = apply_el4(su4_up(Q.omega, Q.zero, Q.zero), v)
                else:
                    v = apply_el4(su4_up(Q.zero, Q.one, Q.zero), v)
            check(v[0] != Q.zero, "SU_4 Step 1 x1 != 0")
            x1_inv = Q.inv(v[0])
            check(x1_inv is not None, "field unit")
            v = apply_el4(su4_hyp(x1_inv, Q.zero, Q.neg(v[1]), v[0]), v)
            check(v[0] == Q.one and v[1] == Q.zero, "SU_4 Step 3 (1,0)")
            v = apply_el4(su4_um(Q.neg(v[2]), Q.conj(v[3]), Q.zero), v)
            check(v == [Q.one, Q.zero, Q.zero, Q.zero], "SU_4 constructive transitivity failed")

        # Verify stabilizer y_2-clearing step on g = diag(I + E_12, (I + E_12)^*-1)
        g_stab = su4_hyp(Q.one, Q.one, Q.zero, Q.one)
        check([_dot(Q, g_stab[i], [Q.one, Q.zero, Q.zero, Q.zero]) for i in range(4)] == [Q.one, Q.zero, Q.zero, Q.zero], "g_stab fixes e_1")
        gf1 = [_dot(Q, g_stab[i], [Q.zero, Q.zero, Q.one, Q.zero]) for i in range(4)]
        check(gf1[3] != Q.zero, "g_stab f_1 has nonzero y_2")
        h_A = su4_hyp(Q.one, Q.conj(gf1[3]), Q.zero, Q.one)
        g_cleared = mat_mul(Q, h_A, g_stab)
        gf1_c = [_dot(Q, g_cleared[i], [Q.zero, Q.zero, Q.one, Q.zero]) for i in range(4)]
        check(gf1_c[2] == Q.one and gf1_c[3] == Q.zero, "h_A failed to clear y_2 in stabilizer")
        return len(iso_vecs)

    def check_su5_transitivity(p: int, c_val: int) -> int:
        Q = QuadEtale(ZModRing(p), c_val)
        H5 = [
            [Q.zero, Q.zero, Q.zero, Q.one, Q.zero],
            [Q.zero, Q.zero, Q.zero, Q.zero, Q.one],
            [Q.zero, Q.zero, Q.one, Q.zero, Q.zero],
            [Q.one, Q.zero, Q.zero, Q.zero, Q.zero],
            [Q.zero, Q.one, Q.zero, Q.zero, Q.zero],
        ]

        def apply_el5(M: list[list[Any]], v: list[Any]) -> list[Any]:
            check(mat_mul(Q, mat_mul(Q, mat_dagger(Q, M), H5), M) == H5, "SU_5 elementary must preserve H5")
            return [_dot(Q, M[i], v) for i in range(5)]

        def su5_um(b0: Any, b1: Any, s00: Any, s01: Any, s10: Any, s11: Any) -> list[list[Any]]:
            return [
                [Q.one, Q.zero, Q.zero, Q.zero, Q.zero],
                [Q.zero, Q.one, Q.zero, Q.zero, Q.zero],
                [b0, b1, Q.one, Q.zero, Q.zero],
                [s00, s01, Q.neg(Q.conj(b0)), Q.one, Q.zero],
                [s10, s11, Q.neg(Q.conj(b1)), Q.zero, Q.one],
            ]

        def su5_up_skew(s00: Any, s01: Any, s11: Any) -> list[list[Any]]:
            return [
                [Q.one, Q.zero, Q.zero, s00, s01],
                [Q.zero, Q.one, Q.zero, Q.neg(Q.conj(s01)), s11],
                [Q.zero, Q.zero, Q.one, Q.zero, Q.zero],
                [Q.zero, Q.zero, Q.zero, Q.one, Q.zero],
                [Q.zero, Q.zero, Q.zero, Q.zero, Q.one],
            ]

        def su5_hyp(a00: Any, a01: Any, a10: Any, a11: Any) -> list[list[Any]]:
            return [
                [a00, a01, Q.zero, Q.zero, Q.zero],
                [a10, a11, Q.zero, Q.zero, Q.zero],
                [Q.zero, Q.zero, Q.one, Q.zero, Q.zero],
                [Q.zero, Q.zero, Q.zero, Q.conj(a11), Q.neg(Q.conj(a10))],
                [Q.zero, Q.zero, Q.zero, Q.neg(Q.conj(a01)), Q.conj(a00)],
            ]

        elts = Q.elements()
        rng = random.Random(200 + p)
        seen5: set[tuple[Any, ...]] = {
            # Explicitly exercise ALL three Step 1 branches when x1 = 0:
            (Q.zero, Q.one, Q.zero, Q.zero, Q.zero),  # x2 != 0
            (Q.zero, Q.zero, Q.zero, Q.one, Q.zero),  # x1=x2=0, y1 != 0
            (Q.zero, Q.zero, Q.zero, Q.zero, Q.one),  # x1=x2=y1=0, y2 != 0
        }
        while len(seen5) < 40:
            x1, x2, z, y2 = rng.choice(elts), rng.choice(elts), rng.choice(elts), rng.choice(elts)
            if x1 == Q.zero:
                continue
            rhs = Q.neg(Q.add(Q.add(Q.mul(x2, Q.conj(y2)), Q.mul(y2, Q.conj(x2))), Q.mul(z, Q.conj(z))))
            x1b_inv = Q.inv(Q.conj(x1))
            check(x1b_inv is not None, "unit")
            y1 = Q.mul(Q.mul(rhs, Q.t), x1b_inv)
            seen5.add((x1, x2, z, y1, y2))

        branch_hits = [0, 0, 0]
        for v0 in seen5:
            v = list(v0)
            if v[0] == Q.zero:
                if v[1] != Q.zero:
                    branch_hits[0] += 1
                    v = apply_el5(su5_hyp(Q.one, Q.one, Q.zero, Q.one), v)
                elif v[3] != Q.zero:
                    branch_hits[1] += 1
                    v = apply_el5(su5_up_skew(Q.omega, Q.zero, Q.zero), v)
                else:
                    branch_hits[2] += 1
                    v = apply_el5(su5_up_skew(Q.zero, Q.one, Q.zero), v)
            x1_inv = Q.inv(v[0])
            check(x1_inv is not None, "unit")
            v = apply_el5(su5_hyp(x1_inv, Q.zero, Q.neg(v[1]), v[0]), v)
            check(v[0] == Q.one and v[1] == Q.zero, "SU_5 Step 3 (1, 0)")
            v = apply_el5(su5_um(Q.neg(v[2]), Q.zero, Q.conj(v[3]), Q.conj(v[4]), Q.neg(v[4]), Q.zero), v)
            check(v == [Q.one, Q.zero, Q.zero, Q.zero, Q.zero], "SU_5 constructive transitivity failed")
        check(all(h >= 1 for h in branch_hits), f"Expected all 3 SU_5 Step 1 branches exercised, got {branch_hits}")
        return len(seen5)

    n_su4_2 = check_su4_transitivity(2, 1)
    n_su4_3 = check_su4_transitivity(3, 2)
    n_su5_2 = check_su5_transitivity(2, 1)
    n_su5_3 = check_su5_transitivity(3, 2)

    # 3e. Characteristic-free Eichler-Siegel identities over Z (c_t = 3) and constructive transitivity
    def q4(v: tuple[int, ...], c_t: int) -> int:
        return (
            v[0] * v[1] + v[2] * v[3] + v[4] * v[5]
            + v[6] * v[6] + v[6] * v[7] + c_t * v[7] * v[7]
        )

    def bq4(v: tuple[int, ...], w: tuple[int, ...], c_t: int) -> int:
        return (
            v[0] * w[1] + v[1] * w[0]
            + v[2] * w[3] + v[3] * w[2]
            + v[4] * w[5] + v[5] * w[4]
            + 2 * v[6] * w[6] + v[6] * w[7] + v[7] * w[6] + 2 * c_t * v[7] * w[7]
        )

    def eichler_e(idx: int, u: tuple[int, ...], v: tuple[int, ...], c_t: int) -> tuple[int, ...]:
        e_vec = tuple(1 if j == 2 * idx else 0 for j in range(8))
        bvu = bq4(v, u, c_t)
        bve = bq4(v, e_vec, c_t)
        qu = q4(u, c_t)
        return tuple(v[j] + bvu * e_vec[j] - bve * u[j] - qu * bve * e_vec[j] for j in range(8))

    def eichler_f(idx: int, u: tuple[int, ...], v: tuple[int, ...], c_t: int) -> tuple[int, ...]:
        f_vec = tuple(1 if j == 2 * idx + 1 else 0 for j in range(8))
        bvu = bq4(v, u, c_t)
        bvf = bq4(v, f_vec, c_t)
        qu = q4(u, c_t)
        return tuple(v[j] + bvu * f_vec[j] - bvf * u[j] - qu * bvf * f_vec[j] for j in range(8))

    rng = random.Random(1234)
    for _ in range(50):
        u1 = (0, 0) + tuple(rng.randint(-4, 4) for _ in range(6))
        u2 = (0, 0) + tuple(rng.randint(-4, 4) for _ in range(6))
        v = tuple(rng.randint(-4, 4) for _ in range(8))
        check(q4(eichler_e(0, u1, v, 3), 3) == q4(v, 3), "Eichler-Siegel failed to preserve q over Z")
        u_sum = tuple(u1[j] + u2[j] for j in range(8))
        check(
            eichler_e(0, u1, eichler_e(0, u2, v, 3), 3) == eichler_e(0, u_sum, v, 3),
            "Eichler-Siegel additivity failed over Z",
        )
        w = (0, 0) + tuple(rng.randint(-4, 4) for _ in range(6))
        v_iso = (1, -q4(w, 3)) + w[2:]
        check(eichler_f(0, w, v_iso, 3) == (1, 0, 0, 0, 0, 0, 0, 0), "Step 3 E_{f1, w} cancellation failed over Z")

    # Exhaustive check of ALL 15 nontrivial Spin Step 2 vectors in F_2^6 (x2 = x3 = 0, tail != 0)
    spin_nontriv = 0
    for y2, y3, z0, z1 in itertools.product((0, 1), repeat=4):
        if (y2, y3, z0, z1) == (0, 0, 0, 0):
            continue
        spin_nontriv += 1
        if y3:
            u = (0, 0, 0, 0, 1, 0, 0, 0)
        elif y2:
            u = (0, 0, 0, 0, 1, 1, 0, 0)
        else:
            u = (0, 0, 0, 0, 0, 0, 1, 0) if z1 else (0, 0, 0, 0, 0, 0, 0, 1)
        out = tuple(c % 2 for c in eichler_e(1, u, (0, 0, 0, y2, 0, y3, z0, z1), 1))
        check(out[2] == 1, f"Spin Step 2 exact e_2 coordinate failed on {(y2, y3, z0, z1)}")
    check(spin_nontriv == 15, f"Expected 15 nontrivial Spin Step 2 vectors in F_2^6, got {spin_nontriv}")

    # Full constructive transitivity of E_SO(H^3 perp N) using ONLY Eichler-Siegel transformations
    def check_so8_transitivity(p: int, c_val: int) -> int:
        def modv(v: tuple[int, ...]) -> tuple[int, ...]:
            return tuple(x % p for x in v)

        def hyp_e12(a: int, v: tuple[int, ...]) -> tuple[int, ...]:
            # e_12(a) on (e1, e2) = E_{e1, a f2}
            return modv(eichler_e(0, (0, 0, 0, a, 0, 0, 0, 0), v, c_val))

        def hyp_e21(a: int, v: tuple[int, ...]) -> tuple[int, ...]:
            # e_21(a) on (e1, e2) = E_{e2, a f1}
            return modv(eichler_e(1, (0, a, 0, 0, 0, 0, 0, 0), v, c_val))

        iso_set: set[tuple[int, ...]] = set()
        if p == 2:
            for v in itertools.product((0, 1), repeat=8):
                if any(v) and q4(v, c_val) % 2 == 0:
                    iso_set.add(v)
            check(len(iso_set) == 119, f"Expected 119 nonzero isotropic vectors in F_2^8, got {len(iso_set)}")
        else:
            iso_set.update([
                (0, 1, 0, 0, 0, 0, 0, 0),
                (0, 0, 0, 1, 0, 0, 0, 0),
                (0, 0, 1, 0, 0, 0, 0, 0),
            ])
            rng3 = random.Random(303)
            while len(iso_set) < 63:
                v_try = tuple(rng3.randint(0, 2) for _ in range(8))
                if any(v_try) and q4(v_try, c_val) % 3 == 0:
                    iso_set.add(v_try)

        for v0 in iso_set:
            v = v0
            if v[0] == 0:
                if v[2] != 0:
                    v = modv(eichler_e(0, (0, 0, 0, 1, 0, 0, 0, 0), v, c_val))
                elif v[3] != 0:
                    v = modv(eichler_e(0, (0, 0, 1, 0, 0, 0, 0, 0), v, c_val))
                elif v[4] != 0:
                    v = modv(eichler_e(0, (0, 0, 0, 0, 0, 1, 0, 0), v, c_val))
                elif v[5] != 0:
                    v = modv(eichler_e(0, (0, 0, 0, 0, 1, 0, 0, 0), v, c_val))
                else:
                    v = modv(eichler_e(0, (0, 0, 1, 1, 0, 0, 0, 0), v, c_val))
            check(v[0] != 0 and q4(v, c_val) % p == 0, f"SO_8 Step 1 failed mod {p}")
            inv_x1 = pow(v[0], -1, p)
            a2 = (-v[2] * inv_x1) % p
            if a2:
                v = hyp_e21(a2, v)
            a3 = (-v[4] * inv_x1) % p
            if a3:
                v = modv(eichler_e(2, (0, a3, 0, 0, 0, 0, 0, 0), v, c_val))
            if v[0] != 1:
                # Apply actual Whitehead product w(inv_x1) * w(-1) = diag(inv_x1, v[0]) via 6 Eichler-Siegel ops
                t = inv_x1
                t_inv = v[0]
                v = hyp_e12((-1) % p, v)
                v = hyp_e21(1, v)
                v = hyp_e12((-1) % p, v)
                v = hyp_e12(t, v)
                v = hyp_e21((-t_inv) % p, v)
                v = hyp_e12(t, v)
            check(v[0] == 1 and v[2] == 0 and v[4] == 0, f"SO_8 Step 3 (1,0,0) failed mod {p}")
            w = (0, 0) + v[2:]
            v = modv(eichler_f(0, w, v, c_val))
            check(v == (1, 0, 0, 0, 0, 0, 0, 0), f"SO_8 Step 3 E_{{f1,w}} failed mod {p}: got {v}")
        return len(iso_set)

    n_so8_2 = check_so8_transitivity(2, 1)
    n_so8_3 = check_so8_transitivity(3, 2)

    # 3f. Exhaustive group isomorphism check SL_2(R) ~= SU_2(R'/R, H) over Z/4 (c_t=2) and F_2[eps]/(eps^2)
    for label, R, c_t in [("Z/4 (c_t=2)", ZModRing(4), 2), ("F_2[eps]/(eps^2) (c_t=eps)", F2TruncPolyRing(2), (0, 1))]:
        Q = QuadEtale(R, c_t)
        H2 = [[Q.zero, Q.one], [Q.one, Q.zero]]
        # Enumerate ALL matrices in SL_2(R)
        sl2_all: list[tuple[Any, Any, Any, Any]] = []
        r_elts = R.elements()
        for a in r_elts:
            for b in r_elts:
                for c in r_elts:
                    for d in r_elts:
                        if R.sub(R.mul(a, d), R.mul(b, c)) == R.one():
                            sl2_all.append((a, b, c, d))

        def phi(m2: tuple[Any, Any, Any, Any]) -> tuple[tuple[Any, Any], tuple[Any, Any]]:
            a, b, c, d = m2
            return (
                (Q.scalar(a), Q.mul(Q.scalar(b), Q.omega_inv)),
                (Q.mul(Q.scalar(c), Q.omega), Q.scalar(d)),
            )

        # Enumerate ALL matrices in SU_2(R'/R, H) directly via g^* H2 g = H2 and det g = 1
        q_elts = Q.elements()
        su2_all: set[tuple[tuple[Any, Any], tuple[Any, Any]]] = set()
        for x00 in q_elts:
            for x01 in q_elts:
                # From g^* H2 g = H2, col 1 isotropic: x00 conj(x10) + x10 conj(x00) = 0
                for x10 in q_elts:
                    if Q.add(Q.mul(x00, Q.conj(x10)), Q.mul(x10, Q.conj(x00))) != Q.zero:
                        continue
                    for x11 in q_elts:
                        if Q.sub(Q.mul(x00, x11), Q.mul(x01, x10)) != Q.one:
                            continue
                        M = [[x00, x01], [x10, x11]]
                        if mat_mul(Q, mat_mul(Q, mat_dagger(Q, M), H2), M) == H2:
                            su2_all.add(((x00, x01), (x10, x11)))

        img_set = {phi(m2) for m2 in sl2_all}
        check(
            len(sl2_all) == 48 and len(img_set) == 48 and img_set == su2_all,
            f"Full bijection SL_2 ~= SU_2 failed in {label}: |SL_2|={len(sl2_all)}, |SU_2|={len(su2_all)}",
        )
        # Exhaustive homomorphism check phi(A B) == phi(A) phi(B) on ALL 48 x 48 = 2304 pairs
        phi_map = {m2: phi(m2) for m2 in sl2_all}
        for A in sl2_all:
            pA = phi_map[A]
            pA_m = [list(pA[0]), list(pA[1])]
            for B in sl2_all:
                AB = (
                    R.add(R.mul(A[0], B[0]), R.mul(A[1], B[2])),
                    R.add(R.mul(A[0], B[1]), R.mul(A[1], B[3])),
                    R.add(R.mul(A[2], B[0]), R.mul(A[3], B[2])),
                    R.add(R.mul(A[2], B[1]), R.mul(A[3], B[3])),
                )
                pB = phi_map[B]
                pApB = mat_mul(Q, pA_m, [list(pB[0]), list(pB[1])])
                check((tuple(pApB[0]), tuple(pApB[1])) == phi_map[AB], f"phi homomorphism failed in {label}")

    print(
        f"    SU_4 (F_2xF_2: 3 iso; F_4: {n_su4_2}, F_9: {n_su4_3}), "
        f"SU_5 (F_2xF_2: 21 iso; F_4: {n_su5_2}, F_9: {n_su5_3}), "
        f"SO(H^3 perp N) (F_2: {n_so8_2}, F_3: {n_so8_3}, Z: 50), "
        f"Spin Step 2 (15/15 nontrivial), full SL_2 ~= SU_2 (48 elts each): ALL PASSED."
    )


# =============================================================================
# 4. Real-Code-Path Non-Tautological Negative Controls
# =============================================================================


def verify_negative_controls() -> None:
    """Pass invalid inputs through real verification paths to confirm non-tautological failures."""
    print("[4/4] Verifying explicit non-tautological negative controls...")

    # NC1a (odd char F_9/F_3): naive sign u^-(-beta, -gamma) fails Hermitian preservation in is_in_su3
    Q_f9 = QuadEtale(ZModRing(3), 2)
    beta3 = Q_f9.one
    # gamma = -t = (0, 2); conj(0, 2) = (2, 1), so gamma + conj(gamma) = (2, 0) = -1 = -N(1) mod 3
    gamma3 = Q_f9.neg(Q_f9.t)
    check(is_in_su3(Q_f9, u_minus(Q_f9, beta3, gamma3)), "valid u^-(beta, gamma) over F_9/F_3")
    good_inv3 = u_minus(Q_f9, Q_f9.neg(beta3), Q_f9.conj(gamma3))
    check(
        is_in_su3(Q_f9, good_inv3) and mat_mul(Q_f9, good_inv3, u_minus(Q_f9, beta3, gamma3)) == mat_id(Q_f9, 3),
        "good inverse over F_9/F_3",
    )
    naive3 = [
        [Q_f9.one, Q_f9.zero, Q_f9.zero],
        [Q_f9.neg(beta3), Q_f9.one, Q_f9.zero],
        [Q_f9.neg(gamma3), Q_f9.conj(beta3), Q_f9.one],
    ]
    check(not is_in_su3(Q_f9, naive3), "NC1a: naive u^-(-beta, -gamma) MUST fail is_in_su3 in char 3")

    # NC1b (char 2 F_4/F_2): naive u^-(-beta, -gamma) = u^-(beta, gamma) stays in SU_3 yet fails Step 2 clearing
    Q_f4 = QuadEtale(ZModRing(2), 1)
    beta2, gamma2 = Q_f4.one, Q_f4.t
    naive2 = u_minus(Q_f4, Q_f4.neg(beta2), Q_f4.neg(gamma2))
    check(is_in_su3(Q_f4, naive2), "in char 2, -gamma = gamma so naive2 is still in SU_3")
    check(
        mat_mul(Q_f4, naive2, u_minus(Q_f4, beta2, gamma2)) != mat_id(Q_f4, 3),
        "NC1b: naive u^-(-beta, -gamma) MUST fail inverse cancellation in char 2",
    )

    # NC2: Shared step2_su4_has_solution helper confirms non-isotropic obstruction pairs fail Step 2
    failed_non_iso = []
    for x1, y1, x2, y2 in itertools.product((0, 1), repeat=4):
        if (x1, y1) == (0, 0) or (x2, y2) == (0, 0):
            continue
        ok = step2_su4_has_solution(x1, y1, x2, y2)
        if (x1 * y2 + y1 * x2) % 2 == 0:
            check(ok, "every isotropic pair must succeed")
        elif not ok:
            failed_non_iso.append((x1, y1, x2, y2))
    check(
        (0, 1, 1, 1) in failed_non_iso and (1, 1, 0, 1) in failed_non_iso,
        "NC2: expected non-isotropic obstruction pairs to fail Step 2 of SU_4",
    )

    # NC3: Pass ramified c_t = 1 over Z/3 (1 - 4*1 = 0 mod 3) into real QuadEtale constructor -> MUST reject
    rejected = False
    try:
        QuadEtale(ZModRing(3), 1)
    except RuntimeError:
        rejected = True
    check(rejected, "NC3: QuadEtale constructor MUST reject ramified c_t = 1 over Z/3")

    # NC4: Through actual QuadEtale.norm, inert covers F_4/F_2 and F_9/F_3 have ZERO nonzero norm-0 elements,
    # contrasting with split covers (c_t = 0) which DO exhibit nonzero norm-0 elements under the same norm check.
    for p, c_inert in [(2, 1), (3, 2)]:
        Q_inert = QuadEtale(ZModRing(p), c_inert)
        nz_inert = [x for x in Q_inert.elements() if x != Q_inert.zero and Q_inert.norm(x) == 0]
        check(len(nz_inert) == 0, f"NC4: inert QuadEtale.norm mod {p} must have no nonzero isotropic vectors")
        Q_split = QuadEtale(ZModRing(p), 0)
        nz_split = [x for x in Q_split.elements() if x != Q_split.zero and Q_split.norm(x) == 0]
        check(len(nz_split) > 0, f"NC4: split QuadEtale.norm mod {p} must exhibit nonzero isotropic vectors")

    print("    All 4 negative controls (NC1-NC4) confirmed through real code paths.")


def main() -> None:
    verify_theorem_3_1()
    verify_theorem_3_2()
    verify_theorem_4_1()
    verify_negative_controls()
    print("ALL PRIMARY VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
