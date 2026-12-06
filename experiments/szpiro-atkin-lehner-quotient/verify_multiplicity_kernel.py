"""Check the pieces of the multiplicity lemma and of the final estimate in proof.md.

1. The kernel Phi_K(theta; theta_0) = F_K(theta - theta_0) + F_K(theta + theta_0)
   built from the Fejer kernel F_K: its cosine expansion, its sign and its
   value at theta = theta_0.
2. The inequality  K^r * (joint multiplicity) <= sum of the traces  on real
   Hecke operators: for levels 11..60, every rational newform f and r = 1 to
   4 primes, the left side is the exact dimension of the joint eigenspace.
   For r = 1, 2 the right side is summed term by term from exact traces of
   T_n on S_2(Gamma_0(N)).  For every r it is also computed as the trace of
   the product over the primes of the operator sum_k u_k C_k(l), which is the
   same number because the trace is linear; the two agree for r = 1, 2.
3. The elementary inequalities used in the proof: the factor 8 per prime, the
   genus bound g - 1 < psi(N)/12, psi(N)/2^omega(N) <= N (3/4)^omega(N), the
   bound for the fourth prime not dividing N, and the bound p_n < n^2 with
   the counting inequality pi(2m) >= 2m log 2/log(2m) - 1 behind it.
4. A table that compares the shape of the new bound with the shape N log l of
   the earlier one on products of the first k primes.

Controls: the trace inequality with a wrong operator for 2 cos(k theta), the
factor 7.9 in place of 8, 13 in place of 12 in the genus bound, the bound
p_n < n^1.5, and the counting inequality without its term -1 must fail.
"""

import sys
import time
from fractions import Fraction
from math import acos, cos, log, pi, sin, sqrt

from modular_symbols import (
    CuspidalSymbols,
    genus_formula,
    is_prime,
    kernel_of_all,
    minus_scalar,
    multiply,
    prime_factors,
    rational_newforms,
)

DEGREE = 4
MOST_PRIMES = 4
LEVELS = range(11, 61)
TOLERANCE = 1e-7
PRIMES = [p for p in range(2, 200) if is_prime(p)]


def fejer(degree, x):
    if abs(sin(x / 2)) < 1e-12:
        return float(degree)
    return (sin(degree * x / 2) / sin(x / 2)) ** 2 / degree


def weight(degree, k, theta_0):
    """Coefficient of 2 cos(k theta) (of 1 for k = 0) in Phi_K(theta; theta_0)."""
    if k == 0:
        return 2.0
    return (1 - k / degree) * 2 * cos(k * theta_0)


def kernel_from_expansion(degree, theta, theta_0):
    return sum(weight(degree, k, theta_0) * (1 if k == 0 else 2 * cos(k * theta)) for k in range(degree))


def check_kernel():
    worst_gap, least, least_peak = 0.0, 1.0, 1e9
    for degree in (1, 2, 3, 4, 7, 12):
        for i in range(61):
            theta_0 = pi * i / 60
            least_peak = min(least_peak, kernel_from_expansion(degree, theta_0, theta_0) - degree)
            for j in range(61):
                theta = pi * j / 60
                expansion = kernel_from_expansion(degree, theta, theta_0)
                closed = fejer(degree, theta - theta_0) + fejer(degree, theta + theta_0)
                worst_gap = max(worst_gap, abs(expansion - closed))
                least = min(least, expansion)
    return worst_gap, least, least_peak


def trace(matrix):
    return sum(matrix[i][i] for i in range(len(matrix)))


def hecke_powers(operator, prime, degree):
    """The matrices of T_{l^k} for 0 <= k < degree, from T_{l^(k+1)} = T_l T_{l^k} - l T_{l^(k-1)}."""
    size = len(operator)
    powers = [[[int(i == j) for j in range(size)] for i in range(size)], operator]
    while len(powers) < degree:
        product = multiply(operator, powers[-1])
        powers.append([[product[i][j] - prime * powers[-2][i][j] for j in range(size)] for i in range(size)])
    return powers[:degree]


def cosine_terms(prime, k, correct=True):
    """2 cos(k theta) as a combination of l^(-e/2) T_{l^e}: a list of (coefficient, e)."""
    if k == 0:
        return [(1.0, 0)]
    terms = [(prime ** (-k / 2), k)]
    if k >= 2 and correct:
        terms.append((-(prime ** (-(k - 2) / 2)), k - 2))
    return terms


def trace_sum(powers, primes, angles, degree, correct=True):
    """Sum over (k_1..k_r) of the weights times the trace on S_2 of the product of the cosine operators."""
    total = 0.0
    indices = [[]]
    for _ in primes:
        indices = [head + [k] for head in indices for k in range(degree)]
    for ks in indices:
        coefficient = 1.0
        for k, theta_0 in zip(ks, angles):
            coefficient *= weight(degree, k, theta_0)
        expansions = [[]]
        for prime, k in zip(primes, ks):
            expansions = [head + [term] for head in expansions for term in cosine_terms(prime, k, correct)]
        for expansion in expansions:
            factor, matrix = 1.0, None
            for prime, (c, e) in zip(primes, expansion):
                factor *= c
                matrix = powers[prime][e] if matrix is None else multiply(matrix, powers[prime][e])
            total += coefficient * factor * trace(matrix) / 2
    return total


def factored_trace_sum(powers, primes, angles, degree, correct=True):
    """The same sum as trace_sum, as the trace of the product over the primes of sum_k u_k C_k(l)."""
    product = None
    for prime, theta_0 in zip(primes, angles):
        size = len(powers[prime][0])
        kernel = [[0.0] * size for _ in range(size)]
        for k in range(degree):
            u = weight(degree, k, theta_0)
            for c, e in cosine_terms(prime, k, correct):
                matrix = powers[prime][e]
                for i in range(size):
                    for j in range(size):
                        kernel[i][j] += u * c * matrix[i][j]
        product = kernel if product is None else multiply(product, kernel)
    return trace(product) / 2


def check_trace_inequality():
    rows = []
    for level in LEVELS:
        symbols = CuspidalSymbols(level)
        free = [p for p in PRIMES if level % p][:5]
        hecke = {p: symbols.hecke(p) for p in free}
        powers = {p: hecke_powers(hecke[p], p, DEGREE) for p in free[:MOST_PRIMES]}
        for system, _ in rational_newforms(symbols, hecke):
            for r in range(1, MOST_PRIMES + 1):
                primes = free[:r]
                angles = [acos(system[p] / (2 * sqrt(p))) for p in primes]
                shifted = [minus_scalar(hecke[p], system[p]) for p in primes]
                multiplicity = len(kernel_of_all(shifted, symbols.rank)) // 2
                row = {
                    "level": level, "r": r, "multiplicity": multiplicity,
                    "sum": factored_trace_sum(powers, primes, angles, DEGREE),
                    "wrong": factored_trace_sum(powers, primes, angles, DEGREE, correct=False),
                }
                if r <= 2:
                    row["expanded"] = trace_sum(powers, primes, angles, DEGREE)
                rows.append(row)
    return rows


def psi(n):
    value = Fraction(n)
    for p in prime_factors(n):
        value *= Fraction(p + 1, p)
    return value


def fourth_free_prime(n):
    return [p for p in PRIMES if n % p][3]


def main():
    start = time.time()
    ok = True

    gap, least, least_peak = check_kernel()
    good = gap < 1e-9 and least > -1e-9 and least_peak > -1e-9
    print("kernel: expansion equals F_K(theta - theta_0) + F_K(theta + theta_0) (gap %.1e), is >= 0 (least %.1e), and is >= K at theta_0: %s" % (
        gap, least, "PASS" if good else "FAIL"))
    ok &= good

    rows = check_trace_inequality()
    holds = all(row["sum"] >= DEGREE ** row["r"] * row["multiplicity"] - TOLERANCE for row in rows)
    tight = min(row["sum"] / (DEGREE ** row["r"] * row["multiplicity"]) for row in rows)
    print("trace inequality K^r * multiplicity <= sum of traces, K = %d, %d cases (r = 1, ..., %d) on levels %d..%d: %s (least ratio %.3f)" % (
        DEGREE, len(rows), MOST_PRIMES, LEVELS[0], LEVELS[-1], "PASS" if holds and len(rows) >= 120 else "FAIL", tight))
    ok &= holds and len(rows) >= 120
    four = [row for row in rows if row["r"] == MOST_PRIMES]
    print("of these, %d cases have r = %d, the number of primes that Theorem 3 uses; least ratio there %.3f" % (
        len(four), MOST_PRIMES, min(row["sum"] / (DEGREE ** row["r"] * row["multiplicity"]) for row in four)))
    expanded = [row for row in rows if "expanded" in row]
    gap = max(abs(row["sum"] - row["expanded"]) for row in expanded)
    print("the product form of the sum equals the term by term sum of traces in the %d cases with r <= 2 (largest gap %.1e): %s" % (
        len(expanded), gap, "PASS" if gap < TOLERANCE and expanded else "FAIL"))
    ok &= gap < TOLERANCE and bool(expanded)
    broken = [row for row in rows if row["wrong"] < DEGREE ** row["r"] * row["multiplicity"] - TOLERANCE]
    print("control: with l^(-k/2) T_(l^k) in place of the operator for 2 cos(k theta) the inequality fails in %d cases: %s" % (
        len(broken), "PASS" if broken else "FAIL"))
    ok &= bool(broken)

    def factor(p):
        return 2 + Fraction(2 * (p + 1), p - 1)

    per_prime = all(factor(p) <= 8 for p in PRIMES)
    print("factor per prime 2 + 2(l+1)/(l-1) <= 8 for the primes below 200: %s" % ("PASS" if per_prime else "FAIL"))
    ok &= per_prime
    sharp = any(factor(p) > Fraction(79, 10) for p in PRIMES)
    print("control: the bound 7.9 fails (at l = 2 the factor is %s): %s" % (factor(2), "PASS" if sharp else "FAIL"))
    ok &= sharp

    genus_ok, genus_sharp, product_ok, prime_ok = True, False, True, True
    for n in range(1, 3001):
        genus, _ = genus_formula(n)
        genus_ok &= 12 * (genus - 1) < psi(n)
        genus_sharp |= 13 * (genus - 1) >= psi(n)
        omega = len(prime_factors(n))
        product_ok &= psi(n) / 2 ** omega <= n * Fraction(3, 4) ** omega
        prime_ok &= fourth_free_prime(n) <= PRIMES[omega + 3]
    print("g(X_0(N)) - 1 < psi(N)/12 for N <= 3000: %s" % ("PASS" if genus_ok else "FAIL"))
    print("control: g(X_0(N)) - 1 < psi(N)/13 fails for some N <= 3000: %s" % ("PASS" if genus_sharp else "FAIL"))
    print("psi(N)/2^omega(N) <= N (3/4)^omega(N) for N <= 3000: %s" % ("PASS" if product_ok else "FAIL"))
    print("the fourth prime not dividing N is at most the (omega(N)+4)-th prime for N <= 3000: %s" % ("PASS" if prime_ok else "FAIL"))
    ok &= genus_ok and genus_sharp and product_ok and prime_ok

    many = [p for p in range(2, 3000) if is_prime(p)]
    below_square = all(many[n - 1] < n * n for n in range(2, len(many) + 1))
    counted = all(
        sum(1 for p in many if p <= 2 * m) >= 2 * m * log(2) / log(2 * m) - 1
        for m in range(1, 1500)
    )
    print("the n-th prime is below n^2 for 2 <= n <= %d, and pi(2m) >= 2m log 2/log(2m) - 1 for 2m < 3000: %s" % (
        len(many), "PASS" if below_square and counted else "FAIL"))
    sharper_fails = [n for n in range(2, len(many) + 1) if not many[n - 1] ** 2 < n ** 3]
    count_fails = [
        m for m in range(1, 1500) if not sum(1 for p in many if p <= 2 * m) >= 2 * m * log(2) / log(2 * m)
    ]
    print("control: p_n < n^1.5 fails for %d of these n, and the counting inequality without the term -1 fails for %d values of m: %s" % (
        len(sharper_fails), len(count_fails), "PASS" if sharper_fails and count_fails else "FAIL"))
    ok &= below_square and counted and bool(sharper_fails) and bool(count_fails)

    print("shape of the bounds on N = product of the first k primes (constants left out):")
    print("  k  log N   2^k <= (log N)^2   old: N log l_1   new: psi(N) 2^-k Lambda(N)   new/old")
    smaller = True
    n = 1
    for k in range(1, 16):
        n *= PRIMES[k - 1]
        free = [p for p in PRIMES if n % p]
        small_case = 2 ** k <= log(n) ** 2
        scale = log(4 * sqrt(free[3])) if small_case else log(n)
        old = n * log(free[0])
        new = float(psi(n)) / 2 ** k * scale
        print("  %2d  %5.1f   %-16s   %14.4e   %25.4e   %.5f" % (k, log(n), small_case, old, new, new / old))
        if k >= 4:
            smaller &= new < old
    print("for k >= 4 the new shape is below the old one: %s" % ("PASS" if smaller else "FAIL"))
    ok &= smaller

    print("time: %.1f s" % (time.time() - start))
    print("RESULT: %s" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
