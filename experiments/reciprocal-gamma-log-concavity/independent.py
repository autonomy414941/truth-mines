"""Rigorous enclosure of rho = Gamma(b)Gamma(c) / (Gamma(a)Gamma(d)), b + c = a + d.

Split Gamma(s) = int_0^T + int_T^inf with T = 450, writing each piece as T^s e^-T times a factor:
  int_0^T t^(s-1) e^-t dt   = T^s e^-T * sum_{k>=0} T^k / (s(s+1)...(s+k))
  int_T^inf t^(s-1) e^-t dt = T^s e^-T * R,  R = (1/T) int_0^inf (1+u/T)^(s-1) e^-u du.
For 0 < s <= 1, (1+u/T)^(s-1) <= 1 gives 0 < R <= 1/T; for 1 <= s <= 4, (1+x)^m <= e^(mx)
gives 0 < R <= 1/(T-s+1). Hence 0 < R < 1. So Gamma(s) = T^s e^-T G(s), G = series + R, and
because b + c = a + d the transcendental factors cancel exactly: rho = G(b)G(c) / (G(a)G(d)).
The series is summed in integer fixed point with floor/ceiling rounding.
Each example checks the resulting enclosure width directly.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, lcm

T = 450      # split point of the Gamma integral
P = 640      # fixed-point fraction bits
GUARD = 640  # stop once the series remainder is below sum * 2^-GUARD


@lru_cache(maxsize=None)
def _g_bounds(s):
    """Integers (lo, hi) with lo <= 2^P * G(s) <= hi for rational 0 < s <= 4."""
    p, q = s.numerator, s.denominator
    one = 1 << P
    lo, hi = one * q // p, -(-one * q // p)       # term_0 = 1/s
    slo, shi, k = lo, hi, 0
    while True:
        k += 1
        num, den = T * q, p + k * q               # term_k = term_(k-1) * T / (s + k)
        lo = lo * num // den
        hi = -(-hi * num // den)
        slo += lo
        shi += hi
        # For j > k > 2T the ratio T/(s+j) < 1/2, so the remaining tail is <= term_k <= hi.
        if k > 2 * T and (hi << GUARD) < slo:
            break
    return slo, shi + hi + one                    # "+ one" covers 0 < R < 1


def rho(a, b, c, d):
    """Return (lower, upper) Fractions enclosing Gamma(b)Gamma(c) / (Gamma(a)Gamma(d))."""
    a, b, c, d = (Fraction(x) for x in (a, b, c, d))
    if not all(0 < x <= 4 for x in (a, b, c, d)):
        raise ValueError("arguments must be rationals in (0, 4]")
    if b + c != a + d:
        raise ValueError("require b + c == a + d")
    (al, ah), (bl, bh), (cl, ch), (dl, dh) = map(_g_bounds, (a, b, c, d))
    return Fraction(bl * cl, ah * dh), Fraction(bh * ch, al * dl)


def _self_test():
    eps = Fraction(1, 1 << 560)
    # Functional equation: Gamma(s+1)Gamma(1) / (Gamma(s)Gamma(2)) = s.
    for s in (Fraction(7, 3), Fraction(1, 10), Fraction(997, 1000)):
        lo, hi = rho(s, s + 1, 1, 2)
        if not (lo <= s <= hi and hi - lo < eps):
            raise RuntimeError("functional equation check failed for %s" % s)
    # Legendre duplication at z = 3/4: Gamma(3/4)Gamma(5/4) / (Gamma(3/2)Gamma(1/2)) = 2^(-1/2).
    lo, hi = rho(Fraction(3, 2), Fraction(3, 4), Fraction(5, 4), Fraction(1, 2))
    if not (0 < lo and lo * lo <= Fraction(1, 2) <= hi * hi and hi - lo < eps):
        raise RuntimeError("duplication formula check failed")


def coefficient_sign(a, b, c, d, weights, n, lower, upper):
    """Use integer rising-factorial suffix products, comparing against a gamma ratio."""
    parameters = (a, b, c, d)
    q = lcm(*(u.denominator for u in parameters))

    def suffix(u):
        p = int(q * u)
        s = [1] * (n + 1)
        for i in range(n - 1, -1, -1):
            s[i] = s[i + 1] * (p + i * q)
        return s

    ua, ub, uc, ud = map(suffix, parameters)
    inner = outer = 0
    for i in range(n + 1):
        if weights is None:
            w = 1
        elif i < len(weights) and n - i < len(weights):
            w = weights[i] * weights[n - i]
        else:
            w = 0
        inner += w * ub[i] * uc[n - i]
        outer += w * ua[i] * ud[n - i]
    # Clearing the four rising factorial denominators cancels the common q**n.
    x = inner * ua[0] * ud[0]
    y = outer * ub[0] * uc[0]
    if not y and not x:
        return 0
    if x * upper.denominator > y * upper.numerator:
        return 1
    if x * lower.denominator < y * lower.numerator:
        return -1
    raise ArithmeticError(f"Enclosure does not separate the sign at degree {n}")


def run_examples():
    # Entries give a, alpha, beta and one integer-scaled finite sequence per triple.
    examples = (
        ("1/3", "5/4", "2/7", [comb(6, k) for k in range(7)]),
        ("1/5", "1/2", "9/10", [0, 0, 1, 3, 4, 2]),
        ("1/4", "1/3", "5/12", [factorial(8) // factorial(k) for k in range(9)]),
        ("1/10", "1/2", "2/5", [1] * 41),
        ("3/2", "2/3", "5/4", [0] * 3 + [factorial(9) // factorial(k) for k in range(3, 10)]),
        ("2/7", "3/5", "1/8", [2**k * 3**(10-k) for k in range(11)]),
    )
    checks = 0
    for sa, salpha, sbeta, weights in examples:
        a, alpha, beta = map(Fraction, (sa, salpha, sbeta))
        parameters = (a, a + alpha, a + beta, a + alpha + beta)
        if parameters[-1] < 1:
            raise ArithmeticError("Invalid positive-region example")
        lower, upper = rho(*parameters)
        if upper - lower >= Fraction(1, 1 << 560):
            raise ArithmeticError(f"Gamma enclosure too wide at {parameters}")
        for n in [*range(161), 300]:
            if coefficient_sign(*parameters, None, n, lower, upper) != 1:
                raise ArithmeticError(f"Unit positive-region example at {parameters}, {n}")
            checks += 1
        for n in range(2 * len(weights) - 1):
            occupied = any(weights[i] * weights[n-i] for i in range(max(0, n+1-len(weights)),
                                                                    min(n+1, len(weights))))
            if coefficient_sign(*parameters, weights, n, lower, upper) != int(occupied):
                raise ArithmeticError(f"Finite-support example at {parameters}, {n}")
            checks += 1
    for sa, salpha, sbeta in (("1/10", "1/5", "3/10"), ("1/3", "1/7", "2/9")):
        a, alpha, beta = map(Fraction, (sa, salpha, sbeta))
        parameters = (a, a + alpha, a + beta, a + alpha + beta)
        if parameters[-1] >= 1:
            raise ArithmeticError("Invalid negative-region example")
        lower, upper = rho(*parameters)
        if upper - lower >= Fraction(1, 1 << 560):
            raise ArithmeticError(f"Gamma enclosure too wide at {parameters}")
        degrees = [*range(161), 300, 500]
        signs = [coefficient_sign(*parameters, None, n, lower, upper) for n in degrees]
        if signs[0] != 1 or signs[160:] != [-1] * 3 or signs != sorted(signs, reverse=True):
            raise ArithmeticError(f"Unit negative-region example at {parameters}")
        print(f"a={a}, alpha={alpha}, beta={beta}: first negative degree {signs.index(-1)};"
              " also negative at 300 and 500.")
        checks += len(degrees)
    print(f"{checks} signs and support checks certified by rational gamma enclosures.")


if __name__ == "__main__":
    _self_test()
    run_examples()
