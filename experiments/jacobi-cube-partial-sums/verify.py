"""Exact checks for the real zeros of the partial sums of Jacobi's cube identity.

With q = z^2 and T_k = k(k+1)/2, p_n(z) = sum_{k<=n} (-1)^k (2k+1) z^{k(k+1)}
equals f_n(q) = sum_{k<=n} (-1)^k (2k+1) q^{T_k}. All arithmetic is on integers.

Usage: python3 -E -B -O verify.py [M K N]
  M  degree bound for the power series checks (default 1500)
  K  largest n for the coefficient checks (default 40)
  N  largest n for the exact zero counts, monotonicity and zero location (default 30)
"""
import sys


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def tri(k):
    return k * (k + 1) // 2


def partial_sum(n, weight=lambda k: 2 * k + 1):
    c = [0] * (tri(n) + 1)
    for k in range(n + 1):
        c[tri(k)] = (-1) ** k * weight(k)
    return c


def cube_product(m):
    """Coefficients of (q;q)_infinity^3 up to degree m."""
    p = [0] * (m + 1)
    p[0] = 1
    for part in range(1, m + 1):
        for _ in range(3):
            for i in range(m, part - 1, -1):
                p[i] -= p[i - part]
    return p


def three_coloured_partitions(m):
    """Coefficients of 1/(q;q)_infinity^3 up to degree m."""
    t = [0] * (m + 1)
    t[0] = 1
    for part in range(1, m + 1):
        for _ in range(3):
            for i in range(part, m + 1):
                t[i] += t[i - part]
    return t


def normalised_tail(f, n, t, m):
    """Coefficients b(1..m) of (-1)^n f(q) / (q;q)_infinity^3, index 0 included."""
    b = [0] * (m + 1)
    for e, x in enumerate(f):
        if x and e <= m:
            for i in range(m + 1 - e):
                b[e + i] += (-1) ** n * x * t[i]
    return b


def sign_variations(c):
    last, v = 0, 0
    for x in c:
        if x:
            if last and (x > 0) != (last > 0):
                v += 1
            last = x
    return v


def taylor_shift_one(c):
    """Coefficients of c(x + 1)."""
    c = list(c)
    d = len(c) - 1
    for i in range(d):
        for j in range(d - 1, i - 1, -1):
            c[j] += c[j + 1]
    return c


def descartes_bound(c):
    """Sign variations of (x+1)^d c(1/(x+1)); bounds the zeros in (0,1) with multiplicity."""
    return sign_variations(taylor_shift_one(c[::-1]))


def zeros_in_unit_interval(c, depth=0, max_depth=200):
    """Number of zeros of c in (0,1), each certified simple; None if not certified."""
    v = descartes_bound(c)
    if v <= 1:
        return v
    if depth >= max_depth:
        return None
    d = len(c) - 1
    left = [x << (d - i) for i, x in enumerate(c)]  # 2^d c(x/2)
    right = taylor_shift_one(left)  # 2^d c((x+1)/2)
    if right[0] == 0:
        return None
    a = zeros_in_unit_interval(left, depth + 1, max_depth)
    b = zeros_in_unit_interval(right, depth + 1, max_depth)
    return None if a is None or b is None else a + b


def jacobi_identity_holds(m, weight=lambda k: 2 * k + 1):
    series = [0] * (m + 1)
    k = 0
    while tri(k) <= m:
        series[tri(k)] = (-1) ** k * weight(k)
        k += 1
    return series == cube_product(m)


def normalised_tail_failure(n, t, m, weight=lambda k: 2 * k + 1):
    """First degree where the coefficient facts used in the proof fail, or None.

    Facts: b(m) = 0 for 1 <= m < T_{n+1}, b(T_{n+1}) = 2n+3, and b(m) >= 0 for m >= 1
    (Guo-Zeng Conjecture 6.4, proved by Mao), with b(m) > 0 for m >= T_{n+1}.
    """
    b = normalised_tail(partial_sum(n, weight), n, t, m)
    for i in range(1, m + 1):
        if i < tri(n + 1) and b[i] != 0:
            return i
        if i == tri(n + 1) and b[i] != 2 * n + 3:
            return i
        if i >= tri(n + 1) and b[i] <= 0:
            return i
    return None


def zero_count_failure(f, n):
    """Description of a mismatch with the theorem for the polynomial f in q, or None."""
    inside = zeros_in_unit_interval(f)
    beyond = zeros_in_unit_interval(f[::-1])
    at_one = sum(f)
    if inside != n % 2 or beyond != 0 or at_one != (-1) ** n * (n + 1):
        return "zeros in (0,1)=%s, in (1,inf)=%s, value at 1=%d" % (inside, beyond, at_one)
    return None


def derivative(c):
    return [i * x for i, x in enumerate(c)][1:]


def value_scaled(c, a, b):
    """2^(b*deg) * c(a / 2^b) as an exact integer."""
    d = len(c) - 1
    return sum(x * a ** i << (b * (d - i)) for i, x in enumerate(c))


def odd_monotonicity_failure(n):
    """For odd n, f_n' < 0 on [0,1]: f_n'(0) < 0, no zero in (0,1), f_n'(1) < 0."""
    g = derivative(partial_sum(n))
    if g[0] >= 0 or sum(g) >= 0 or zeros_in_unit_interval(g) != 0:
        return "f_n' is not negative on [0,1]"
    return None


def zero_bracket(f, bits):
    """Integers lo < hi = lo + 1 with f(lo/2^bits) > 0 >= f(hi/2^bits), for f(0) > 0 > f(1)."""
    lo, hi = 0, 1 << bits
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if value_scaled(f, mid, bits) > 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def location_failure(n, bits=64, bound=lambda n: (2 * n - 1, 2 * n + 1)):
    """For odd n: q_n < q_{n+2}, and q_n^n <= (2n-1)/(2n+1), using a dyadic bracket of q_n.

    Since f_n decreases on [0,1], lo < q_n < hi. The bound is certified by hi, except for
    n = 1, where q_1 = 1/3 attains it.
    """
    lo, hi = zero_bracket(partial_sum(n), bits)
    if value_scaled(partial_sum(n + 2), hi, bits) <= 0:
        return "q_%d < q_%d not certified" % (n, n + 2)
    if n == 1:
        if partial_sum(1) != [1, -3]:
            return "q_1 is not 1/3"
    elif bound(n)[1] * hi ** n > bound(n)[0] << (bits * n):
        return "upper bound for q_%d not certified" % n
    return None


def polynomial_with_roots(roots):
    """Integer coefficients of prod (b x - a) over the rational roots a/b."""
    c = [1]
    for a, b in roots:
        nxt = [0] * (len(c) + 1)
        for i, x in enumerate(c):
            nxt[i] -= a * x
            nxt[i + 1] += b * x
        c = nxt
    return c


def negative_controls(t, m):
    count = 0
    # The zero counter separates close simple roots and refuses to certify a double root.
    check(zeros_in_unit_interval(polynomial_with_roots([(1, 3), (2, 5), (3, 1)])) == 2,
          "control: two simple zeros in (0,1)")
    check(zeros_in_unit_interval(polynomial_with_roots([(1, 3), (1000000003, 3000000000)])) == 2,
          "control: two zeros 1e-9 apart")
    check(zeros_in_unit_interval(polynomial_with_roots([(3, 1), (5, 2)])) == 0,
          "control: no zero in (0,1)")
    check(zeros_in_unit_interval(polynomial_with_roots([(1, 3), (1, 3), (2, 1)]), max_depth=40) is None,
          "control: a double zero is not certified")
    count += 4
    # Altered series must fail the checks that the true series passes.
    plain = lambda k: 2 * k + 1
    check(not jacobi_identity_holds(m, lambda k: (-1) ** k * plain(k)),
          "control: Jacobi identity without signs")
    check(normalised_tail_failure(4, t, m, lambda k: 2 * k + 1 + (k == 3)) is not None,
          "control: weight 8 in place of 7 breaks the coefficient facts")
    check(zero_count_failure(partial_sum(5, lambda k: (-1) ** k * plain(k)), 5) is not None,
          "control: all-positive partial sum has no zero in (0,1)")
    bumped = partial_sum(4)
    bumped[1] -= 10  # adding 10 q (q - 1) keeps the value at q = 1
    bumped[2] += 10  # but makes the even partial sum negative at q = 1/2
    check(zeros_in_unit_interval(bumped) == 2 and zero_count_failure(bumped, 4) is not None,
          "control: two zeros created inside (0,1) for even n")
    count += 4
    # An even partial sum is not monotone on (0,1), and the bracket test sees a reversed order.
    check(zeros_in_unit_interval(derivative(partial_sum(4))) != 0, "control: f_4' changes sign")
    lo, hi = zero_bracket(partial_sum(5), 64)
    check(value_scaled(partial_sum(3), hi, 64) < 0, "control: q_3 < q_5 seen from the other side")
    check(location_failure(3, bound=lambda n: (1, 7)) is not None, "control: q_3^3 > 1/7")
    count += 3
    return count


def main(argv):
    if len(argv) not in (1, 4):
        raise SystemExit("usage: verify.py [M K N]")
    m, k_max, n_max = (int(x) for x in argv[1:]) if len(argv) == 4 else (1500, 40, 30)
    check(k_max >= 1 and n_max >= 1 and m >= tri(k_max + 1), "bounds: need M >= T_{K+1}")
    checks = 0

    check(jacobi_identity_holds(m), "Jacobi identity up to degree %d" % m)
    checks += 1

    t = three_coloured_partitions(m)
    for n in range(1, k_max + 1):
        bad = normalised_tail_failure(n, t, m)
        check(bad is None, "coefficient facts for n=%d at degree %s" % (n, bad))
        checks += 1

    for n in range(1, n_max + 1):
        bad = zero_count_failure(partial_sum(n), n)
        check(bad is None, "zero count for n=%d: %s" % (n, bad))
        checks += 1

    for n in range(1, n_max + 1, 2):
        bad = odd_monotonicity_failure(n)
        check(bad is None, "monotonicity for n=%d: %s" % (n, bad))
        checks += 1
        if n + 2 <= n_max:
            bad = location_failure(n)
            check(bad is None, "zero location for n=%d: %s" % (n, bad))
            checks += 1

    checks += negative_controls(three_coloured_partitions(200), 200)
    odd_top = n_max - 1 + n_max % 2
    print("passed %d checks: Jacobi identity to degree %d; normalised truncations for n <= %d "
          "to degree %d; exact zero counts for n <= %d; monotonicity for odd n <= %d; "
          "zero location for odd n <= %d; 11 control checks"
          % (checks, m, k_max, m, n_max, odd_top, max(odd_top - 2, 0)))


if __name__ == "__main__":
    main(sys.argv)
