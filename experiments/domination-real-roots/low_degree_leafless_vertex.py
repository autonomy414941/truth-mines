"""Check the computations behind Theorem 4 in isolated-leafless-vertex.md.

For a leafless vertex w of degree delta whose neighbours carry m_v leaves,
h_w(x) = (1+x) prod_v f_{m_v}(x) - x^K has degree d = 1 + sum m_v and
h_w(0) != 0.  Its reversal is

    h^rev(z) = z^d h_w(1/z) = (1+z) prod_v g_{m_v}(z) - z^(delta+1),
    g_m(z) = (1+z)^m + z = prod_i (1 + beta_i z).

If h_w had only real roots x_i, the power sums p_k of the beta_i = -x_i would
make the Hankel matrix (p_{i+j}) for 0 <= i, j <= 2 positive semidefinite.
The script checks, with exact arithmetic in PARI:
1. the power sums pi_k(m) of g_m for k <= 4 and m <= 60;
2. the power sums of h^rev, including the correction from z^(delta+1),
   against the series of h^rev for random leaf counts;
3. the degree-5 part of the Hankel determinant for delta = 2 and 3, and the
   identity that bounds it;
4. a bound N such that the determinant is negative when sum m_v >= N;
5. every leaf-count vector with a count of at least 4 and sum m_v < N: the
   determinant is negative, or Sturm's theorem finds a non-real root.

    python3 low_degree_leafless_vertex.py
"""
import functools
import itertools
import operator
import random

import cypari2

pari = cypari2.Pari()
x, z, m = pari("x"), pari("z"), pari("m")
VARS = [pari("a"), pari("b"), pari("c")]

PI = {
    1: m + 1,
    2: 3 * m + 1,
    3: (3 * m**2 + 11 * m + 2) / 2,
    4: (2 * m**3 + 18 * m**2 + 25 * m + 3) / 3,
}


def series_power_sums(poly, K):
    """Power sums p_1..p_K of beta for poly(z) = prod (1 + beta z), poly(0) = 1."""
    L = pari.log(poly + pari(f"O(z^{K + 1})"))
    return [pari.polcoef(L, k) * k * (-1) ** (k + 1) for k in range(1, K + 1)]


def h(ms):
    product = functools.reduce(operator.mul, [(1 + x) ** k + x ** (k - 1) for k in ms], pari(1))
    return (1 + x) * product - x ** sum(k - 1 for k in ms)


def power_sums(ms):
    """p_0..p_4 from the formulas, with the correction for z^(delta+1)."""
    delta = len(ms)
    p = [1 + sum(ms)] + [1 + sum(pari.subst(PI[k], m, v) for v in ms) for k in range(1, 5)]
    if delta == 2:
        p[3] -= 3
        p[4] -= 4 * p[1]
    elif delta == 3:
        p[4] += 4
    return p


def hankel_det(ms):
    p = power_sums(ms)
    return pari.matdet(pari.matrix(3, 3, [p[i + j] for i in range(3) for j in range(3)]))


def real_roots(p):
    total, g = 0, p
    while pari.poldegree(g) >= 1:
        total += int(pari.polsturm(g))
        g = pari.gcd(g, pari.deriv(g))
    return total


def check_formulas(rng):
    for k_m in range(1, 61):
        exact = series_power_sums((1 + z) ** k_m + z, 4)
        assert exact == [pari.subst(PI[k], m, k_m) for k in range(1, 5)], k_m
    for _ in range(300):
        ms = [rng.randint(1, 12) for _ in range(rng.randint(2, 6))]
        hrev = pari.subst(pari.polrecip(h(ms)), x, z)
        assert pari.polcoef(hrev, 0) == 1
        exact = [1 + sum(ms)] + series_power_sums(hrev, 4)
        assert exact == power_sums(ms), ms
    print("power sums agree with the series of h^rev for m <= 60 and 300 random vectors")


def leading_bound(delta):
    """Check the degree-5 part and return kappa with -(degree-5 part) >= kappa * sigma^5."""
    v = VARS[:delta]
    D = hankel_det(v)
    s1, s2, s3 = (sum(t**k for t in v) for k in (1, 2, 3))
    top = s1 * ((4 * s1 * s3) / 3 - (9 * s2**2) / 4)
    e1 = s1
    e2 = sum(v[i] * v[j] for i in range(delta) for j in range(i + 1, delta))
    e3 = v[0] * v[1] * v[2] if delta == 3 else 0
    assert (9 * s2**2) / 4 - (4 * s1 * s3) / 3 == pari(11) / 12 * e1**4 - 5 * e1**2 * e2 + 9 * e2**2 - 4 * e1 * e3
    t = pari("t")
    scaled = pari.subst(pari.subst(pari.subst(D, v[0], t * v[0]), v[1], t * v[1]), v[2], t * v[2]) if delta == 3 \
        else pari.subst(pari.subst(D, v[0], t * v[0]), v[1], t * v[1])
    assert pari.polcoef(scaled, 5, t) == top
    assert pari.poldegree(scaled, t) == 5
    lower = scaled - top * t**5
    kappa = pari(11) / 48 if delta == 2 else pari(7) / 69
    return kappa, [pari.polcoef(lower, k, t) for k in range(5)]


def positive_part_bound(poly_in_vars, delta, sigma):
    """Sum of c * sigma^deg over the monomials c * a^i b^j c^l of poly with c > 0."""
    total = pari(0)
    stack = [(poly_in_vars, 0, 0)]
    while stack:
        p, idx, deg = stack.pop()
        if idx == delta:
            if p > 0:
                total += p * sigma**deg
            continue
        var = VARS[idx]
        for e in range(int(pari.poldegree(p, var)) + 1):
            coef = pari.polcoef(p, e, var)
            if coef != 0:
                stack.append((coef, idx + 1, deg + e))
    return total


def bound_N(delta):
    kappa, lower_parts = leading_bound(delta)
    lower = functools.reduce(operator.add, lower_parts, pari(0))
    N = 1
    while kappa * N**5 <= positive_part_bound(lower, delta, N):
        N += 1
    print(f"deg w = {delta}: degree-5 part at most -{kappa} sigma^5, determinant negative for sigma >= {N}")
    return N


def det12(ms):
    """12 times the Hankel determinant, in integers (2 p_3 and 3 p_4 are integers)."""
    delta = len(ms)
    p0 = 1 + sum(ms)
    p1 = 1 + sum(k + 1 for k in ms)
    p2 = 1 + sum(3 * k + 1 for k in ms)
    P3 = 2 + sum(3 * k * k + 11 * k + 2 for k in ms)
    P4 = 3 + sum(2 * k**3 + 18 * k * k + 25 * k + 3 for k in ms)
    if delta == 2:
        P3 -= 6
        P4 -= 12 * p1
    elif delta == 3:
        P4 += 12
    return (p0 * (4 * p2 * P4 - 3 * P3 * P3) - p1 * (4 * p1 * P4 - 6 * p2 * P3)
            + p2 * (6 * p1 * P3 - 12 * p2 * p2))


def vectors(delta, N):
    """Sorted leaf-count vectors with a count of at least 4 and sum below N."""
    if delta == 2:
        for a in range(1, N):
            for b in range(max(a, 4), N - a):
                yield (a, b)
    else:
        for a in range(1, N):
            for b in range(a, N - a):
                for c in range(max(b, 4), N - a - b):
                    yield (a, b, c)


def finite_check(delta, N, rng):
    for _ in range(200):
        ms = sorted(rng.randint(1, 60) for _ in range(delta))
        assert 12 * hankel_det(ms) == det12(ms), ms
    exceptions, checked = [], 0
    for ms in vectors(delta, N):
        checked += 1
        if det12(ms) >= 0:
            p = h(list(ms))
            assert real_roots(p) < pari.poldegree(p), ms
            exceptions.append(ms)
    rest = f"; the exceptions {exceptions} have non-real roots by Sturm" if exceptions else ""
    print(f"deg w = {delta}: {checked} vectors with a count >= 4 and sigma < {N}; "
          f"determinant negative for all but {len(exceptions)}{rest}")


def main():
    check_formulas(random.Random(4))
    rng = random.Random(5)
    for delta in (2, 3):
        finite_check(delta, bound_N(delta), rng)


if __name__ == "__main__":
    main()
