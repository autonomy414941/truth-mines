"""Numerical checks of the explicit statements of proof.md.

Section numbers refer to proof.md. Every block prints what it measured and
ends in PASS or FAIL. The blocks check: the counting constants of the height
inequality (Lemma H), the proof steps and the count of the arcs lemma
(Lemma F) on exact instances, the prime count (Lemma P), the elementary bound
for the number of prime factors, and the arithmetic that turns Theorem 2 into
Corollary 3. The last block tabulates the bound of Theorem 4 for growing R.
"""
import cmath
import math
import sys

ERROR_CONSTANT = 3.1
SMALL_PRIMES = [2, 3, 5, 7, 11, 13, 29, 101, 1009, 10007, 1000003]


def row_counts(m, q):
    """(N_0, N_1): numbers of rows A_{r,nu} with q r + |nu| < D and C_beta with |beta| < D/2."""
    degree = (m + 1) * q
    count_a = sum(math.comb(degree - q * r - 1 + m, m) for r in range(m + 1))
    count_c = math.comb((degree + 1) // 2 - 1 + m, m)
    return count_a, count_c


def height_error_term(m, q):
    """The bracket that Lemma H bounds by 3.1 (m + 1) 2^m, from exact row counts."""
    degree = (m + 1) * q
    bound = degree + q
    count_a, count_c = row_counts(m, q)
    size = count_a + count_c
    return (
        size / count_c * math.log(size) / (2 * degree)
        + count_a / count_c * (2 * bound + 4) * math.log(2) / degree
        + bound * math.log(2) / degree
    )


def fejer_length(xi_num, xi_den):
    """L = ceil(1 / (2 xi^2)) for xi = xi_num / xi_den."""
    return -(-(xi_den * xi_den) // (2 * xi_num * xi_num))


def is_bad_multiplier(modulus, residues, r, xi_num, xi_den):
    """True when some arc of radius xi contains none of the points r j / A modulo 1."""
    points = sorted({(r * j) % modulus for j in residues})
    gaps = [b - a for a, b in zip(points, points[1:])] + [points[0] + modulus - points[-1]]
    return max(gaps) * xi_den >= 2 * modulus * xi_num


def exponential_sum(modulus, residues, r, b):
    return abs(sum(cmath.exp(2j * math.pi * ((b * r * j) % modulus) / modulus) for j in residues))


def primes_up_to(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytearray(len(range(p * p, limit + 1, p)))
    return sieve


def elementary_prime_margin(n):
    """(2 log 2 / 3 - 1/4) n - sqrt(2n) log(2n) - log(2n + 1), the margin in the proof of Lemma P."""
    return (2 * math.log(2) / 3 - 0.25) * n - math.sqrt(2 * n) * math.log(2 * n) - math.log(2 * n + 1)


def theta(m):
    return (22 + 24 / m) / (m + 1)


def phi_prime(m, cutoff=8192.0):
    """Phi' = theta' / (1 - theta) with theta' = theta D_0 / (D_0 - 1) and D_0 = cutoff."""
    return theta(m) * cutoff / (cutoff - 1) / (1 - theta(m))


def theorem_two_bound(m, mu, radical_n, radical_rest, omega_rest, cutoff=8192.0):
    """B of Theorem 2 for W_n = radical_n, W' = radical_rest, omega' = omega_rest, D_0 = cutoff."""
    slack = 2 * (m + 2) / (m + 1) * radical_rest / mu + 2 * ERROR_CONSTANT * (m + 1) * 2 ** m
    threshold = (radical_n + 1 + slack) / (1 - theta(m))
    return (
        omega_rest * math.log(mu)
        + theta(m) * cutoff / (cutoff - 1) * threshold
        + slack
        + math.log(16 * radical_rest)
        + math.log(12 * cutoff * m ** 6 * threshold)
    )


def theorem_four_ratio(u, eta, kappa):
    """Leading terms of the Theorem 4 bound divided by W / log W, for W = e^u, W_n = W' = W/2, K_0 = 1, D_0 = W.

    An illustration, not an evaluation of the full formula: the factor D_0 / (D_0 - 1) and the
    1 in X_0 are dropped, and the logarithmic terms are replaced by the envelope 12 u + 40 plus
    two logarithms. For u >= 1000 all of these are below the floating point resolution.
    """
    m = int(u / math.log(2) - 3 * math.log2(u))
    mu = m * m
    phi = theta(m) / (1 - theta(m))
    slack_over_w = (m + 2) / (m + 1) / mu + 2 * ERROR_CONSTANT * (m + 1) * math.exp(m * math.log(2) - u)
    main = (phi / 2 + (1 + phi) * slack_over_w) / (1 - 2 * eta)
    root = math.sqrt(kappa * math.log(mu) / (eta * (1 - 2 * eta))) * math.exp(-u / 2)
    lower = (12 * u + 40 + math.log(8 * mu) + math.log(1 / eta)) * math.exp(-u) / (1 - 2 * eta)
    return m, (main + root + lower) * u


def check_height_constants():
    worst, lowest_ratio, ok = 0.0, float("inf"), True
    for m in range(2, 13):
        for q in SMALL_PRIMES:
            count_a, count_c = row_counts(m, q)
            degree = (m + 1) * q
            size = count_a + count_c
            ok &= count_a <= (m + 1) * 2 ** m * count_c
            ok &= size <= (m + 2) * math.comb(degree + m - 1, m)
            ok &= math.log(size) / (2 * degree) <= 0.64
            worst = max(worst, height_error_term(m, q) / ((m + 1) * 2 ** m))
            if q >= 1009:
                lowest_ratio = min(lowest_ratio, count_a / count_c / 2 ** m)
    ok &= worst <= ERROR_CONSTANT
    print(f"[Lemma H] max of error bracket / ((m+1) 2^m) over m=2..12, 11 primes q: {worst:.4f} <= {ERROR_CONSTANT}: {'PASS' if ok else 'FAIL'}")
    grows = lowest_ratio >= 1 and height_error_term(12, 1000003) > ERROR_CONSTANT * 13 * 1.5 ** 12
    print(f"[Lemma H] N_0 / (2^m N_1) >= {lowest_ratio:.3f} for m=2..12 and the sampled primes q >= 1009; control with 1.5^m in place of 2^m fails at m=12: {'PASS' if grows else 'FAIL'}")
    return ok and grows


def second_moment(modulus, residues, b):
    """The sum over r modulo A of |S_b(r)|^2, exactly: A times the sum of squared fibre sizes of j -> b j."""
    fibres = {}
    for j in residues:
        key = (b * j) % modulus
        fibres[key] = fibres.get(key, 0) + 1
    return modulus * sum(size * size for size in fibres.values())


def subgroup_bad_multipliers(index, order, r_values, xi_num, xi_den):
    """Bad r for J = multiples of `index` modulo index * order: those with gcd(r, order) >= 2 xi order."""
    return [r for r in r_values if math.gcd(r, order) * xi_den >= 2 * order * xi_num]


ARC_INSTANCES = [
    ("random, xi=9/20", 401, [(37 * i * i + 11 * i + 5) % 401 for i in range(260)], range(1, 803), 9, 20, None),
    ("random, xi=7/20", 1009, [(i * i * i + 7 * i) % 1009 for i in range(900)], range(500, 1700), 7, 20, None),
    ("subgroup of order 3, xi=7/20", 600, list(range(0, 600, 200)), range(1, 1201), 7, 20, (200, 3)),
    ("interval, xi=1/4", 2000, list(range(0, 1500)), range(1, 2001), 1, 4, None),
    ("subgroup of order 2520, xi=1/3", 5040, list(range(0, 5040, 2)), range(1, 5041), 1, 3, (2, 2520)),
]


def check_arcs():
    """Lemma F on explicit sets: exact moments, the bad sets, the Fejer step on every bad r, and the count."""
    ok, bound_below_candidates = True, 0
    for name, modulus, residues, r_values, xi_num, xi_den, subgroup in ARC_INSTANCES:
        residues = sorted(set(residues))
        count, length = len(residues), fejer_length(xi_num, xi_den)
        bad = [r for r in r_values if is_bad_multiplier(modulus, residues, r, xi_num, xi_den)]
        expected_ok = subgroup is None or bad == subgroup_bad_multipliers(*subgroup, r_values, xi_num, xi_den)
        moment_ok = all(
            second_moment(modulus, residues, b) <= modulus * count * math.gcd(modulus, b) <= modulus * count * b
            for b in range(1, length)
        )
        sums_ok = True
        for r in bad:
            sums = [exponential_sum(modulus, residues, r, b) for b in range(1, length)]
            sums_ok &= sum(sums) >= count / 4 * (1 - 1e-9)
            sums_ok &= sum(value * value for value in sums) >= count * count / (16 * (length - 1)) * (1 - 1e-9)
        bound = 8 * length ** 3 * (len(r_values) + modulus) / count
        bound_below_candidates += bound < len(r_values)
        good = len(bad) < bound and expected_ok and moment_ok and sums_ok
        ok &= good
        print(
            f"[Lemma F] {name}: A={modulus} N={count} L={length}: {len(bad)} bad of {len(r_values)} multipliers, bound {bound:.1f}"
            f"{' (below the number of multipliers)' if bound < len(r_values) else ''}; "
            f"{'bad set equals the gcd formula; ' if subgroup else ''}exact second moments for b < L and the Fejer step on every bad r hold: "
            f"{'PASS' if good else 'FAIL'}"
        )
    informative = bound_below_candidates >= 1
    print(f"[Lemma F] the count bound is below the number of multipliers in {bound_below_candidates} instance(s): {'PASS' if informative else 'FAIL'}")
    residues = list(range(3000))
    bad = [r for r in [5000] if is_bad_multiplier(5000, residues, r, 9, 20)]
    without_period = 8 * 3 ** 3 * 1 / 3000
    control = len(bad) == 1 and len(bad) > without_period and len(bad) < 8 * 3 ** 3 * (1 + 5000) / 3000
    print(f"[Lemma F] control: the count with X' in place of X' + A ({without_period:.3f}) is exceeded by the single multiplier r = A: {'PASS' if control else 'FAIL'}")
    return ok and informative and control


def check_primes(limit=400000):
    sieve = primes_up_to(limit)
    prefix = [0] * (limit + 1)
    for n in range(1, limit + 1):
        prefix[n] = prefix[n - 1] + sieve[n]
    ok = all(prefix[2 * n] - prefix[n] >= n / (4 * math.log(2 * n)) for n in range(4096, limit // 2 + 1))
    ok &= all(prefix[d] - prefix[d // 2] >= (d - 1) / (8 * math.log(d)) for d in range(8192, limit + 1))
    slope = (2 * math.log(2) / 3 - 0.25) - (math.log(8192) + 2) / math.sqrt(8192) - 2 / 8193
    ok &= elementary_prime_margin(4096) > 0 and slope > 0
    control = elementary_prime_margin(2048) < 0
    print(f"[Lemma P] primes in (n, 2n] >= n / (4 log 2n) for 4096 <= n <= {limit // 2}; margin at 4096 = {elementary_prime_margin(4096):.1f}, slope {slope:.4f}: {'PASS' if ok else 'FAIL'}")
    print(f"[Lemma P] control: the elementary margin is negative at n = 2048 ({elementary_prime_margin(2048):.1f}): {'PASS' if control else 'FAIL'}")
    log_radical, omega, omega_ok = 0.0, 0, True
    for p in range(2, limit + 1):
        if sieve[p]:
            log_radical += math.log(p)
            omega += 1
            if math.log(log_radical) >= 3:
                omega_ok &= omega <= 2 * log_radical / math.log(log_radical)
    print(f"[Corollary 3] omega <= 2 W / log W on the first {omega} primorials with log W >= 3: {'PASS' if omega_ok else 'FAIL'}")
    return ok and control and omega_ok


def check_corollary_three():
    ok, worst = True, 0.0
    for m in range(47, 601):
        w = math.exp(m)
        base = theorem_two_bound(m, m, w / 2, w, 0)
        value = (base + math.log(2 * base) + 2 * math.log(m)) / (w / m)
        worst = max(worst, value)
        ok &= value <= 25
    for m in list(range(47, 5000)) + [10 ** 5, 10 ** 6, 10 ** 9]:
        ok &= phi_prime(m) <= 41.52 / m and phi_prime(m) >= phi_prime(m + 1)
    control = theorem_two_bound(46, 46, math.exp(46) / 2, math.exp(46), 0) / (math.exp(46) / 46) > 25
    print(f"[Corollary 3] upper envelope (W_n <= W/2, W' <= W) of (B_0 + log 2B_0 + 2 log m) / (W / m) at W = e^m, sampled at m = 47..600: max {worst:.3f} <= 25; Phi' <= 41.52 / m: {'PASS' if ok else 'FAIL'}")
    print(f"[Corollary 3] control: at m = 46 the same envelope exceeds 25, so this proof needs m >= 47: {'PASS' if control else 'FAIL'}")
    return ok and control


def check_theorem_four_table():
    target = 11 * math.log(2)
    rows = [(u,) + theorem_four_ratio(u, 0.001, 3.0) for u in (1e3, 1e4, 1e5, 1e6, 1e8, 1e10)]
    for u, m, ratio in rows:
        print(f"[Theorem 4, illustration] log W = {u:.0e}: m = {m}, leading terms of the bound / (W / log W) = {ratio:.4f} (limit 11 log 2 / (1 - 2 eta) = {target / 0.998:.4f})")
    ok = all(a[2] > b[2] for a, b in zip(rows, rows[1:])) and target / 0.998 < rows[-1][2] < target / 0.998 * 1.00001
    print(f"[Theorem 4, illustration] the six sampled values decrease and the last is within 1e-5 of the limit: {'PASS' if ok else 'FAIL'}")
    return ok


def main():
    results = [check_height_constants(), check_arcs(), check_primes(), check_corollary_three(), check_theorem_four_table()]
    print("RESULT:", "PASS" if all(results) else "FAIL")
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
