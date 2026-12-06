#!/usr/bin/env python3
# Blind verifier for twisted Drinfeld double data D^omega(A), A = F_3^3.
# Trilinear cocycles: omega_k(x, y, z) = zeta_3^{k * x1 * y2 * z3}, k = 1, 2.
# Phases are exact integer exponents: zeta_3^n is stored as n mod 3, zeta_9^t as t mod 9.
from itertools import product
from collections import Counter

A = list(product(range(3), repeat=3))
ZERO = (0, 0, 0)
E = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]


def add(x, y):
    return tuple((i + j) % 3 for i, j in zip(x, y))


def scale(s, x):
    return tuple((s * i) % 3 for i in x)


def trilinear_omega(k):
    return lambda x, y, z: k * x[0] * y[1] * z[2] % 3


def carry_omega(x, y, z):
    # Type-I cocycle on the first Z_3 factor: zeta_3^{x1 * carry(y1 + z1)},
    # where carry = 1 iff y1 + z1 >= 3 as integers in {0, 1, 2}.
    return x[0] * ((y[0] + z[0]) // 3) % 3


def non_cocycle_omega(x, y, z):
    # x1^2 is not additive in x, so this fails the cocycle identity.
    return x[0] * x[0] * y[1] * z[2] % 3


def cocycle_fails(om, z_values):
    # Exponent of (d omega)(w, x, y, z); z is restricted to the given values.
    for w, x, y in product(A, repeat=3):
        for z in z_values:
            d = (om(x, y, z) - om(add(w, x), y, z) + om(w, add(x, y), z)
                 - om(w, x, add(y, z)) + om(w, x, y)) % 3
            if d:
                return True
    return False


def beta(om, a):
    # 2-cocycle of the twisted group algebra C^{beta_a}[A] at flux a.
    return lambda x, y: (om(a, x, y) - om(x, a, y) + om(x, y, a)) % 3


def commutator(om, a, x, y):
    # e_x e_y = zeta_3^{commutator} e_y e_x in C^{beta_a}[A].
    b = beta(om, a)
    return (b(x, y) - b(y, x)) % 3


def cube_exponent(om, a):
    # e_a e_a e_a = zeta_3^m e_0, multiplying left to right: (e_a e_a) e_a.
    b = beta(om, a)
    return (b(a, a) + b(scale(2, a), a)) % 3


def cube_root_exponents(m):
    # lambda = zeta_9^t with lambda^3 = zeta_3^m  <=>  3t = 3m mod 9  <=>  t = m + 3j mod 9.
    roots = {(m + 3 * j) % 9 for j in range(3)}
    for t in roots:
        if (3 * t - 3 * m) % 9:
            raise RuntimeError("cube root exponent %d does not cube to zeta_3^%d" % (t, m))
    return roots


def conjugation_trace_nonzero(om, a, b):
    # Trace of e_b (.) e_b^{-1} on C^{beta_a}[A] is sum_x zeta_3^{commutator(b, x)};
    # it vanishes iff the three phase classes have equal size.
    counts = Counter(commutator(om, a, b, x) for x in A)
    return len({counts[0], counts[1], counts[2]}) != 1


def radical(om, a):
    return [x for x in A if all(commutator(om, a, x, y) == 0 for y in A)]


def twist_spectrum(om):
    # Counter of (twist exponent t of zeta_9, dimension) over simple objects.
    spec = Counter()
    for a in A:
        rad = radical(om, a)
        if a == ZERO:
            if len(rad) != 27:
                raise RuntimeError("zero-flux algebra is not commutative")
            spec[(0, 1)] += 27
            continue
        if sorted(rad) != sorted(scale(s, a) for s in range(3)):
            raise RuntimeError("radical at flux %s is not span(a)" % (a,))
        # Center = span{e_0, e_a, e_2a}: three central characters, each carrying one
        # irrep of dimension sqrt(27 / 3) = 3, on which e_a acts by a cube root.
        for t in cube_root_exponents(cube_exponent(om, a)):
            spec[(t, 3)] += 1
    return spec


def main():
    om1, om2 = trilinear_omega(1), trilinear_omega(2)

    # Cocycle checks. Trilinear omega is additive in z, so basis values of z suffice;
    # the carry cocycle depends only on first coordinates, so z in Z_3 x 0 x 0 suffices.
    for om in (om1, om2):
        if cocycle_fails(om, E):
            raise RuntimeError("trilinear omega failed the cocycle identity")
    if cocycle_fails(carry_omega, [scale(s, E[0]) for s in range(3)]):
        raise RuntimeError("carry omega failed the cocycle identity")
    if not cocycle_fails(non_cocycle_omega, E):
        raise RuntimeError("negative control: non-cocycle was not detected")

    # Trace support: nonzero exactly for zero flux, or b in span(a).
    expected_support = {(ZERO, b) for b in A} | {
        (a, scale(s, a)) for a in A if a != ZERO for s in range(3)}
    for om in (om1, om2):
        support = {(a, b) for a in A for b in A if conjugation_trace_nonzero(om, a, b)}
        if support != expected_support or len(support) != 105:
            raise RuntimeError("trace support is not {b in span(a)}: %d pairs" % len(support))

    # Dimensions and twists: both trilinear cocycles have m = 0 at every flux.
    expected_spectrum = Counter({(0, 1): 27, (0, 3): 26, (3, 3): 26, (6, 3): 26})
    s1, s2 = twist_spectrum(om1), twist_spectrum(om2)
    if s1 != expected_spectrum or s2 != expected_spectrum:
        raise RuntimeError("twist spectra: %s vs %s" % (dict(s1), dict(s2)))
    if sum(d * d * n for (_, d), n in s1.items()) != 27 * 27:
        raise RuntimeError("global dimension is not |A|^2")

    # Nonzero-m control: the carry cocycle has e_a^3 = zeta_3 at a = e1,
    # so its twists at that flux are primitive ninth roots zeta_9^{1, 4, 7}.
    m_carry = cube_exponent(carry_omega, E[0])
    if m_carry != 1 or cube_root_exponents(m_carry) != {1, 4, 7}:
        raise RuntimeError("carry control: m = %d" % m_carry)

    # Oriented three-flux phase in the fixed labeling (e1; e2, e3) separates k = 1 from k = 2.
    p1 = commutator(om1, E[0], E[1], E[2])
    p2 = commutator(om2, E[0], E[1], E[2])
    if (p1, p2) != (1, 2):
        raise RuntimeError("basis three-flux phases: %d, %d" % (p1, p2))
    if commutator(trilinear_omega(0), E[0], E[1], E[2]) != 0:
        raise RuntimeError("negative control: untwisted phase is nonzero")

    print("ok: 105 nonvanishing flux pairs, equal twist spectra", dict(s1),
          "carry m", m_carry, "basis phases", p1, p2)


if __name__ == "__main__":
    main()
