"""Check Lemma 2.1 of arXiv:2612.02284v1 on small parameters.

Lemma 2.1 says that a polynomial of weighted degree < D = (m + 1) q that
vanishes on V is zero, when q is prime, v_i = i mod m and K = D + q. Full
rank modulo a prime proves full rank over the rationals, so every PASS line
is a proof for that case. A rank defect modulo a prime proves nothing over the
rationals, so every statement that the map is not injective comes with an
exact non-zero rational polynomial that vanishes on V and is re-evaluated:
the two controls, which drop a hypothesis, and the value K - 1 below each
least K (V grows with K, so smaller K fail as well).
"""
import sys
import time

from lattice_points import (
    monomial_row,
    rank_mod_prime,
    rational_kernel_vector,
    region,
    weighted_exponents,
)

CASES = [
    (2, 2, (0, 1)),
    (2, 2, (0, -1)),
    (2, 2, (2, 1)),
    (2, 2, (-2, 3)),
    (2, 3, (0, 1)),
    (2, 3, (2, -3)),
    (2, 5, (0, 1)),
    (2, 5, (4, -5)),
    (2, 7, (0, 1)),
    (3, 2, (0, 1, 2)),
    (3, 2, (0, 1, -1)),
    (3, 2, (3, -2, 2)),
]
LARGE_CASES = [(3, 3, (0, 1, 2)), (3, 3, (0, 1, -1))]


def evaluation_rank(m, q, v, bound, degree):
    exponents = list(weighted_exponents(m, q, degree))
    points = region(m, q, v, bound)
    rows = (monomial_row(point, exponents, modulus=(1 << 61) - 1) for point in points)
    return rank_mod_prime(rows, len(exponents)), len(exponents), len(points)


def is_injective(m, q, v, bound=None):
    degree = (m + 1) * q
    bound = degree + q if bound is None else bound
    rank, dimension, _ = evaluation_rank(m, q, v, bound, degree)
    return rank == dimension


def vanishing_polynomial(m, q, v, bound):
    """A non-zero rational polynomial of weighted degree < D that vanishes on V, or None."""
    degree = (m + 1) * q
    exponents = list(weighted_exponents(m, q, degree))
    points = region(m, q, v, bound)
    rows = [monomial_row(point, exponents) for point in points]
    vector = rational_kernel_vector(rows, len(exponents))
    if vector is None:
        return None
    if len(vector) != len(exponents) or not any(vector):
        raise SystemExit("FAIL: kernel vector is zero or has the wrong length")
    if any(sum(c * e for c, e in zip(vector, row)) != 0 for row in rows):
        raise SystemExit("FAIL: kernel vector does not vanish on V")
    return {exponent: coefficient for exponent, coefficient in zip(exponents, vector) if coefficient}


def least_injective_bound(m, q, v):
    """The least K with full rank modulo the prime; the caller certifies K - 1 exactly."""
    degree = (m + 1) * q
    for bound in range(1, degree + q + 1):
        if is_injective(m, q, v, bound):
            return bound
    return None


def main(argv):
    cases = CASES + (LARGE_CASES if "--large" in argv else [])
    failures = 0
    for m, q, v in cases:
        started = time.time()
        degree = (m + 1) * q
        rank, dimension, points = evaluation_rank(m, q, v, degree + q, degree)
        tight = is_injective(m, q, v, degree + q - 1)
        ok = rank == dimension and tight
        failures += not ok
        print(
            f"m={m} q={q} v={v}: dim P_D={dimension} |V|={points} rank={rank} "
            f"K=D+q-1 injective={tight} {'PASS' if ok else 'FAIL'} ({time.time() - started:.1f}s)"
        )
    for m, q, v in [(2, 2, (0, 1)), (2, 3, (0, 1)), (2, 5, (0, 1)), (3, 2, (0, 1, 2))]:
        started = time.time()
        least = least_injective_bound(m, q, v)
        degree = (m + 1) * q
        witness = None if least is None else vanishing_polynomial(m, q, v, least - 1)
        ok = least is not None and least <= degree + q - 1 and bool(witness)
        failures += not ok
        print(
            f"m={m} q={q} v={v}: least K with injectivity = {least} (D={degree}, D+q={degree + q}); "
            f"exact vanishing polynomial at K={None if least is None else least - 1} with "
            f"{0 if not witness else len(witness)} terms {'PASS' if ok else 'FAIL'} ({time.time() - started:.1f}s)"
        )

    control = vanishing_polynomial(2, 2, (0, 0), 8)
    ok = bool(control)
    failures += not ok
    print(f"control v=(0,0) (not i mod m): vanishing polynomial with {0 if control is None else len(control)} terms found: {'PASS' if ok else 'FAIL'}")
    control = vanishing_polynomial(2, 2, (0, 1), 6)
    ok = bool(control)
    failures += not ok
    print(f"control K=D (too small) for m=2 q=2 v=(0,1): vanishing polynomial found: {'PASS' if ok else 'FAIL'}")
    sound = vanishing_polynomial(2, 2, (0, 1), 8)
    ok = sound is None
    failures += not ok
    print(f"exact rational elimination for m=2 q=2 v=(0,1), K=D+q: no vanishing polynomial: {'PASS' if ok else 'FAIL'}")

    print("RESULT:", "PASS" if failures == 0 else f"FAIL ({failures})")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
