"""Exact controls for the finite p-frame transition. Uses Gaussian integer directions."""

from fractions import Fraction
from itertools import product


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def real(vector):
    return tuple((x, 0) for x in vector)


def inner(x, y):
    """Hermitian product of unnormalized Gaussian integer vectors."""
    return (
        sum(a*c + b*d for (a, b), (c, d) in zip(x, y)),
        sum(a*d - b*c for (a, b), (c, d) in zip(x, y)),
    )


def moments(weighted):
    """F2 and the ordered pair sum M, with multiplicities."""
    f2, defect = Fraction(0), Fraction(0)
    norms = [inner(x, x)[0] for _, x in weighted]
    for i, (m, x) in enumerate(weighted):
        for j, (n, y) in enumerate(weighted):
            a, b = inner(x, y)
            s = Fraction(a*a + b*b, norms[i]*norms[j])
            check(0 <= s <= 1, "squared overlap outside its range")
            f2 += m*n*s
            defect += m*n*s*(1-s)
    return f2, defect


def upper_dyadic_power(s, exponent, denominator=4096):
    """Round s**exponent upwards by comparing nonnegative integer powers."""
    a, b = exponent.numerator, exponent.denominator
    target = s.numerator**a * denominator**b
    factor = s.denominator**a
    low, high = 0, denominator
    while low < high:
        middle = (low+high)//2
        if middle**b * factor >= target:
            high = middle
        else:
            low = middle+1
    return Fraction(low, denominator)


def direct_power_test(family, exponent, ceiling):
    energy = Fraction(0)
    powers = {}
    for m, x in family:
        for n, y in family:
            a, b = inner(x, y)
            s = Fraction(a*a + b*b, inner(x, x)[0]*inner(y, y)[0])
            if s not in powers:
                powers[s] = upper_dyadic_power(s, exponent)
            energy += m*n*powers[s]
    check(energy < ceiling, "direct fractional-power competitor")


def simplexes_and_bases(d, k, r):
    # An integer Helmert basis and a centered simplex in the zero-sum hyperplane.
    axes = [real([1]*j + [-j] + [0]*(d-j)) for j in range(1, d+1)]
    simplex = [real([d if i == j else -1 for j in range(d+1)]) for i in range(d+1)]
    n = k*d+r
    balanced = (d-r)*k*k + r*(k+1)**2
    gap = Fraction(r*(d-r), d)
    basis_f2, basis_defect = moments([(k+int(j < r), x) for j, x in enumerate(axes)])
    check((basis_f2, basis_defect) == (balanced, 0), "repeated-basis energy")
    family = [(k-r, x) for x in axes] + [(r, x) for x in simplex]
    check(sum(m for m, _ in family) == n, "wrong competitor size")
    f2, defect = moments(family)
    check(f2 == Fraction(n*n, d) == balanced-gap, "quadratic competitor gap")
    check((defect > 0) == (r > 0), "competitor equality control")
    if r:
        delta = Fraction(d-r, 4*d*(d+1)*n)
        number_of_affected_pairs = n*n - ((k-r)*d)**2
        check(f2 + delta*number_of_affected_pairs <= balanced-gap/2,
              "pair-count certificate fails at the specified exponent")
        if d <= 3 and k == r:
            direct_power_test(family, 1-delta/2, balanced-gap/2)
        if d == 2 and k == 13:
            direct_power_test(family, 1-delta/2, balanced-gap/2)


def rounding(m, scale):
    # Four tilted lines in the overfull cluster, including complex phases.
    x, y = real([1, 0]), real([0, 1])
    phase = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    cluster = [(m-3, x)] + [(1, ((scale, 0), u)) for u in phase]
    n = 2*m+1
    balanced = (m+1)**2 + m*m
    f2, defect = moments(cluster + [(m, y)])
    local_f2, local_defect = moments(cluster)
    transverse = Fraction(4, scale**2 + 1)
    check(local_f2 == (m+1-transverse)**2 + transverse**2, "principal line residual")
    check(balanced-f2 == 2*transverse*(1-transverse) > 0, "strict gain at two")
    check(0 < defect <= Fraction(n, 32768*2**3), "small-defect branch")
    check((m+1)*transverse <= (m+1)**2-local_f2 <= 2*local_defect,
          "cluster trace and pair bounds")
    check(transverse <= 8*defect/n, "global transverse bound")
    check(balanced-f2 < 8192*2**4*defect/n, "quadratic rounding")
    # An exact null transverse mass does not by itself imply orthogonal lines.
    skew_f2, skew_defect = moments([(m+1, x), (m, real([1, scale]))])
    check(skew_f2 > balanced and skew_defect > 0, "nonorthogonal principal lines")


def integer_balancing():
    for d in range(2, 5):
        for counts in product(range(6), repeat=d):
            k, r = divmod(sum(counts), d)
            optimum = (d-r)*k*k + r*(k+1)**2
            energy = sum(n*n for n in counts)
            check(energy >= optimum, "integer balancing")
            check((energy == optimum) == (max(counts)-min(counts) <= 1),
                  "integer equality cases")


def all_dimension_margins():
    # For a polynomial f of degree q, f(2+h) equals the sum of its forward
    # differences at 2 times binom(h,j). Positive constant and nonnegative
    # differences certify strict positivity for every integer h >= 0.
    margins = [
        (2, lambda d: (64*d)**2 - 2*d),               # good-frame coverage
        (1, lambda d: 64*d-d),                       # rank of d+1 low anchors
        (2, lambda d: (64*d)**2-64*d*(d-1)-d),       # all-low impossible
        (2, lambda d: (64*d)**2-5),                  # high anchor unique
        (2, lambda d: (64*d)**2-4*d),                # cluster size
        (2, lambda d: (64*d)**2-8),                  # same-cluster s > 1/2
        (2, lambda d: 32768*d*d-4),                  # transverse mass < 1
        (4, lambda d: 8192*d**4-4*d*(2*d+4)),       # sqrt(d) <= d
        (4, lambda d: 32768*d**4-16*d*d),           # N >= 8d^2
    ]
    for degree, polynomial in margins:
        values = [polynomial(d) for d in range(2, degree+3)]
        check(values[0] > 0, "dimension-two margin")
        while len(values) > 1:
            values = [y-x for x,y in zip(values, values[1:])]
            check(values[0] >= 0, "forward-difference certificate")


def triangle_control():
    # The planar simplex has F_p = 3 + 6 / 2^p versus B = 5.
    # Integer powering compares 2^p with 3 exactly, in opposite directions.
    check(2**5 > 3**3 and 2**3 < 3**2, "triangle at p=5/3 and 3/2")


def main():
    total = 0
    for d in range(2, 9):
        for r in range(d):
            for k in (max(r, 1), 13, 32768*d**4):
                simplexes_and_bases(d, k, r)
                total += 1
    for m in (127, 8193, 2**22):
        rounding(m, 2**18)
    integer_balancing()
    all_dimension_margins()
    triangle_control()
    print(f"PASS: {total} tight frames, three complex perturbations, balancing, "
          "direct rational-power comparisons, polynomial margins and opposite triangle controls.")


if __name__ == "__main__":
    main()
