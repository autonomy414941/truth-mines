"""Exact small checks on the moments, polynomial degree and scalar estimates."""

from fractions import Fraction as F
from math import comb, factorial


def check(condition, name):
    if not condition:
        raise ValueError(name)


def taylor_at_zero(num, den, order):
    terms = []
    for k in range(order + 1):
        rhs = num[k] if k < len(num) else 0
        for j in range(1, min(k, len(den) - 1) + 1):
            rhs -= den[j] * terms[k - j]
        terms.append(F(rhs) / den[0])
    return terms


def moments(num, den):
    mass, linear, quadratic = taylor_at_zero(num, den, 2)
    check(mass == 1, "unit mass")
    return -linear, 2 * quadratic - linear**2


def real_numerator(num, den):
    coefficients = [0] * ((len(num) + len(den)) // 2)
    for j, a in enumerate(num):
        for k, b in enumerate(den):
            if (j+k) % 2 == 0:
                coefficients[(j+k)//2] += a*b*(-1)**(k+(j+k)//2)
    while len(coefficients) > 1 and coefficients[-1] == 0:
        coefficients.pop()
    return coefficients


for order in range(1, 17):
    denominator = [comb(order, j) for j in range(order+1)]
    check(moments([1], denominator) == (order, order), "Erlang moments")
    check(len(real_numerator([1], denominator)) <= order, "Erlang root budget")
    numerator = [j+1 for j in range(order)]
    check(len(real_numerator(numerator, denominator)) <= order, "full numerator root budget")

# Positive density 2 exp(-x)(1-cos x) and its nonreal conjugate poles.
check(moments([2], [2, 4, 3, 1]) == (2, 1), "oscillatory density")
check(real_numerator([2], [2, 4, 3, 1]) == [4, -6], "oscillatory real part")
check(moments([4, 4, 3, 1], [4, 8, 6, 2]) == (1, F(3,2)), "half atom at zero")
# Signed all-pass transform has zero formal variance and takes negative values.
check(moments([2, -1], [2, 1]) == (1, 0), "signed negative control")
check(F(2-3, 2+3) < 0, "signed transform fails positivity")
# Polynomial 1+z+z²/2 at radius 1 has probabilities 1/2 at 0 and 2.
check(F(1,2)*2 == 1 and F(1,2)*4-1 == 1, "discrete order two")


def exp_upper(x):
    term = F(1)
    total = term
    for degree in range(1, 11):
        term *= x / degree
        total += term
    return total + term * x / 11 / (1 - x/12)


b = F(17, 20)
check(exp_upper(b/2) < F(31, 20), "small-order exponential bound")
check(exp_upper(1 + b/2) < F(25, 6), "all-order exponential bound")
check(exp_upper(F(5, 4)) < 4, "strictly positive transferred weights")
for m in (4, 5):
    ratio = 2 * factorial(m) * (b*m)**m / factorial(2*m)
    check(ratio * F(31, 20)**m < 1, "error below Poisson signal")
check(b * F(25, 6) / 4 == F(85, 96), "factorial tail base")
check(2 * F(85, 96)**6 < 1, "all-order geometric tail")
check(F(22, 7)**2 < 12 * b * (1-b/72)**2, "order constant twelve")
check(F(2**2, 3) < F(3, 2)**2, "dilation weight multiplicity")
check(2*factorial(4)*4**4*sum(F(2**k, factorial(k)) for k in range(5))
      > factorial(8), "b=1 breaks the fourth-order error test")


def falling(x, degree):
    ans = 1
    for k in range(degree):
        ans *= x-k
    return ans


def poisson_polynomial(values, rate):
    # Newton expansion in falling factorials at 0, 1, ..., degree.
    differences = list(values)
    answer = F(0)
    k = 0
    while differences:
        answer += differences[0] * rate**k / factorial(k)
        differences = [b-a for a, b in zip(differences, differences[1:])]
        k += 1
    return answer


def charlier(x, degree, rate):
    return sum(comb(degree, j) * (-rate)**(degree-j) * falling(x, j)
               for j in range(degree+1))


for rate in (F(1, 3), F(2), F(17, 4)):
    for m in range(1, 9):
        for j in range(m+1):
            values = [charlier(x, m, rate) * charlier(x, j, rate)
                      for x in range(m+j+1)]
            norm = factorial(m)*rate**m if j == m else 0
            check(poisson_polynomial(values, rate) == norm, "Charlier inner product")


def cardinal(k, j, p):
    value = F(1)
    for i in range(p+1):
        if i != j:
            value *= F(k-i, j-i)
    return value


for s in range(2, 12):
    for p in range(2, s+1):
        r = F(s-p+1, 4)
        weights = []
        # Each weight is stored exactly as a + b exp(-r).
        for j in range(p+1):
            values = [int(k == j) for k in range(p+1)]
            a = poisson_polynomial(values, r)
            bcoef = -sum(cardinal(k, j, p)*r**k/factorial(k)
                         for k in range(p+1, s+1))
            weights.append((a, bcoef))
        weights.extend((0, r**k/factorial(k)) for k in range(p+1, s+1))
        for power in range(p+1):
            a = sum(w[0] * falling(k, power) for k, w in enumerate(weights))
            bcoef = sum(w[1] * falling(k, power) for k, w in enumerate(weights))
            check((a, bcoef) == (r**power, 0), "exact factorial moment")
        for k in range(s+1, s+4):
            for j in range(p+1):
                check(abs(cardinal(k, j, p)) ==
                      comb(k, p)*comb(p, j)*F(k-p, k-j), "tail interpolation identity")


for s in range(1, 11):
    den = [F((-1)**j * comb(s, j) * factorial(2*s-j), factorial(2*s))
           for j in range(s+1)]
    num = [a * (-1)**j for j, a in enumerate(den)]
    terms = taylor_at_zero(num, den, 2*s+1)
    check(terms[:2*s+1] == [F(1, factorial(j)) for j in range(2*s+1)], "Pade order")
    check(terms[-1] != F(1, factorial(2*s+1)), "Pade fails next order")
check([cardinal(4,j,2) for j in range(3)] == [3,-8,6], "transferred mass can have either sign")
print("PASS: rational clocks, atoms, zero budgets, Charlier norms, order constants, interpolation and Pade controls")
