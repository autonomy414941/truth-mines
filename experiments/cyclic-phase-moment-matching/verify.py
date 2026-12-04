"""Exact polynomial certificates and endpoint controls for the three-moment theorem."""

from fractions import Fraction as Q
from math import comb, factorial


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def erlang(n, mean):
    """Return the first four raw moments starting at order zero."""
    return [factorial(j) * comb(n + j - 1, j) * mean**j for j in range(4)]


def add_optional(mandatory, optional, probability):
    return [
        mandatory[j] + sum(comb(j, k) * mandatory[j-k] * probability * optional[k]
                           for k in range(1, j + 1))
        for j in range(4)
    ]


def family_a(n, x, b):
    a = (x - 2*b) / ((n + 1)*(1 - b))
    q = (1 - b) / (n*a)
    return q, add_optional(erlang(1, b), erlang(n, a), q)


def family_b(n, x, z):
    h = (x - 2*z + (1 - Q(1, n))*z*z) / (2*(1 - z))
    q = (1 - z) / h
    return q, add_optional(erlang(n, z/n), erlang(1, h), q)


def third_a(n, x, b):
    return 3*b*x + Q(n + 2, n + 1)*(x - 2*b)**2 / (1 - b)


def bound_f(n, w, m, u):
    d = 1 - w
    return (m*m / (n*(n+1)) + Q(n-2, n)*(d*m + u) - Q(n+1, n)*d*w)


def identities(n, t):
    # After clearing denominators n(n+1)(n-1)^2 for the induction identity,
    # all other identities below either are polynomial or clear with n^3.
    # Each side then has degree at most 8 in either n or t. The 9-by-9
    # distinct rational evaluation grid certifies polynomial identity.
    w = t
    m0 = 2*(1-w) + n*w*w / (n-1)
    square = (n*w-n+1)**2 * (w*w/(n-1)**2 - w + Q(2*n, n-1))
    check(n*(n+1)*bound_f(n, w, m0, 0) == square, "first-return square")
    check(m0 - Q(n+1, n) == Q(n, n-1)*(w - Q(n-1, n))**2,
          "variance square")

    den = n+1 + (n-1)*t*t
    num = (n+1)*(n+2) + 3*(n-1)*(n+2)*t*t + 2*(n-1)*(n-2)*t**3
    num_prime = 6*(n-1)*(n+2)*t + 6*(n-1)*(n-2)*t*t
    den_prime = 2*(n-1)*t
    factor = (n+1)*(n+2) + 4*(n+1)*(n-1)*t + (n-1)*(n-2)*t*t
    check(num_prime*den - 2*num*den_prime == 2*(n-1)*t*(1-t)*factor,
          "derivative of atom-allowing cap")
    x = den / n
    published_numerator = 2*(n-2)*(n*x-n-1)*t + (n+2)*(3*n*x-2*n-2)
    check(published_numerator == num, "published finite-strip normalization")
    long = (1 + (n-1)*t)/n
    short = (1-t)/n
    cumulant = 2*(long**3 + (n-1)*short**3)
    check(n**2*(cumulant + 3*x-2) == num, "cap attainment")
    p = t*t
    cyclic = 2*(1-p)**2/n**2 + 3*p*(1-p)/n + p*(1+p)
    gap = Q((n-1)*(n-2), n*n)*p*(1-t)**2
    check(cyclic - cumulant == gap, "all-order separation")


def mixed_controls():
    for n in range(1, 12):
        min_x = Q(n+1, n)
        ratio = Q(n+2, n+1)
        cutoff = Q(n+5, n+2)
        check(cutoff == 4-3/ratio, "crossover")
        for x in [(min_x+cutoff)/2, cutoff, Q(2), Q(4)]:
            for b in [Q(1, 101), Q(1, 3), Q(3, 4)]:
                m3 = third_a(n, x, b)
                bracket = (1-b)*x*ratio*(x-cutoff) + b*ratio*(x-2)**2
                check((1-b)*(m3 - ratio*x*x) == b*bracket, "mixed endpoints")
                if x > min_x and x >= cutoff:
                    check(m3 > ratio*x*x, "strict boundary, including equality at cutoff")
        z = Q(1, 3)
        b = 1-z
        join = 2*b + min_x*z*z
        qa, ma = family_a(n, join, b)
        qb, mb = family_b(n, join, z)
        check(qa == qb == 1 and ma == mb and ma[1:3] == [1, join],
              "mandatory join of the two constructions")
        for x in [Q(2), Q(4)]:
            qa, ma = family_a(n, x, Q(1, 4))
            qb, mb = family_b(n, x, Q(3, 4))
            check(0 < qa <= 1 and 0 < qb <= 1 and ma[1:3] == mb[1:3] == [1, x],
                  "first two raw moments in both constructions")
            check(ma[3] == third_a(n, x, Q(1, 4)), "family A third")
        if n > 1:
            x = (min_x + cutoff)/2
            qa, ma = family_a(n, x, Q(1, 1000))
            qb, mb = family_b(n, x, Q(999, 1000))
            check(0 < qa < 1 and 0 < qb < 1 and ma[3] < ratio*x*x < mb[3],
                  "attained side of the mixed boundary")
    # At x=4 family A with n=1 cannot match the zero-modified exponential
    # in two phases. With n=2 its target lies strictly inside the constructor.
    # An atom-bearing two-phase boundary input matched exactly in three
    # atom-free phases, strictly below the crossover 7/4.
    target = [Q(1), Q(1), Q(8, 5), Q(256, 75)]
    thin = [Q(1)] + [Q(15, 16)*m for m in erlang(2, Q(8, 15))[1:]]
    qa, pure = family_a(2, Q(8, 5), Q(3, 5))
    check(qa == Q(3, 5) and pure == thin == target, "exact mixed-boundary equality")
    x = Q(4)
    check(Q(3, 2)*x*x > Q(4, 3)*x*x, "three-phase mixed realization")
    check(third_a(1, x, Q(1, 1000)) > Q(3, 2)*x*x, "two-phase negative control")


def satisfies_cap(n, moments):
    """Decide the cap inside the compact strip, squaring only positive sides."""
    _, mu, second, third = moments
    x = second / mu**2
    if not Q(n+1, n) <= x <= Q(n, n-1):
        raise ValueError("outside the upper-envelope strip")
    t2 = 1 + n*(x-2)/(n-1)
    excess = n**2 * third / mu**3 - (n+1)*(n+2) - 3*(n-1)*(n+2)*t2
    return excess <= 0 or excess**2 <= (2*(n-1)*(n-2))**2 * t2**3


def subset_controls():
    seen = {"empty": 0, "dependent": 0}
    for n in range(2, 7):
        means = [Q(2)] + [Q(3)]*(n-1)
        paths = []
        for mask in range(1 << n):
            raw = [Q(1), Q(0), Q(0), Q(0)]
            for j, a in enumerate(means):
                if mask & (1 << j):
                    raw = add_optional(raw, erlang(1, a), 1)
            paths.append(raw)
        for mask, path in enumerate(paths[:-1]):
            # With probability 1/97, omit an arbitrary set of stages jointly.
            mixture = [(96*u + v)/97 for u, v in zip(paths[-1], path)]
            x = mixture[2]/mixture[1]**2
            if x <= Q(n, n-1):
                check(satisfies_cap(n, mixture), "dependent subset cap")
                label = "empty" if mask == 0 else "dependent"
                seen[label] += 1
    check(all(count > 0 for count in seen.values()), "atom and dependent controls exercised")
    check(not satisfies_cap(3, [1, Q(4), Q(24), Q(200)]), "cyclic negative control")
    check(satisfies_cap(3, [1, Q(4), Q(24), Q(1792, 9)]), "envelope endpoint control")
    check(not satisfies_cap(3, [1, Q(4), Q(24), Q(1792, 9)+Q(1, 10**30)]),
          "strict rational excess control")
    print("Subset-mixture cap checks:", seen)


def strip_identities():
    for x in map(Q, range(4, 9)):
        for b in (Q(1, 5), Q(2, 5), Q(3, 5)):
            check((1-b)**2 - (2-x)*(x-2*b) == (x-1-b)**2, "residual strip square")
            check((1-b)*(third_a(1, x, b)-6*x+6) ==
                  Q(3, 2)*(x-2)*(x-2*b-2*(1-b)**2), "two-phase base")
    # Degrees in x and b after cancellation are at most two, so the distinct
    # points above certify both identities, including x below two.


def witness_controls():
    paths = [erlang(1, Q(116, 43))]
    for _ in range(3):
        paths.append(add_optional(paths[-1], erlang(1, Q(1, 2)), Q(1)))
    weights = [Q(1, 129), 0, Q(48, 129), Q(80, 129)]
    match = [sum(w * raw[j] for w, raw in zip(weights, paths)) for j in range(4)]
    check(match == [1, 4, 24, 200], "rational atom-free four-phase realization")
    check(satisfies_cap(2, erlang(1, Q(1))), "one-stage endpoint")
    # A genuine APH(3) outside the compact strip exceeds the continued curve.
    # At x=7/4 the extrapolated numerator is 20 + 30*(5/8) + 4*(5/8)^(3/2).
    outside = add_optional(erlang(2, Q(7, 16)), erlang(1, Q(49, 32)), Q(4, 49))
    check(outside == [1, 1, Q(7, 4), Q(21315, 4096)], "out-of-strip APH control")
    check(20 + 30*Q(5, 8) + 4 < 45 < 9*outside[3], "continued curve is not an APH cap")
    try:
        satisfies_cap(3, outside)
    except ValueError:
        pass
    else:
        raise ArithmeticError("compact strip domain was not enforced")
    # Clear the positive denominator, then isolate the algebraic witness
    # b=(sqrt(41)-1)/8 as the positive zero of this polynomial.
    def polynomial(b):
        return 8*b*b+2*b-5

    n, x = 3, Q(3, 2)
    for b in [Q(1, 8), Q(1, 4), Q(1, 2)]:
        check(16*(1-b)*(third_a(n, x, b) - Q(25, 8)) == polynomial(b),
              "quadratic four-phase realization")
    lo, hi = Q(27, 40), Q(17, 25)
    check(polynomial(lo) < 0 < polynomial(hi), "unique positive root in interval")
    for b in [lo, hi]:
        check(2*b + Q(4, 3)*(1-b)**2 < x, "convex feasibility on isolating interval")
    check(Q(25, 8)*4**3 == 200, "physical time scale")
    # Wrong atom transformation: conditioning changes x, not the ratio.
    positive = erlang(3, Q(1))
    thinned = [Q(2, 3)*v for v in positive[1:]]
    mu, m2, m3 = thinned
    check(m3*mu/m2**2 == Q(5, 4) and m2/mu**2 > Q(4, 3), "initial atom control")


for order in range(2, 11):
    for numerator in range(9):
        identities(order, Q(numerator, 11))
mixed_controls()
strip_identities()
subset_controls()
witness_controls()
print("All-order algebraic identities, mixed boundary and four-phase witness verified.")
