"""Enclose derivatives directly from positive moments of the original beta integral."""

from fractions import Fraction as F
from math import gcd, lcm


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def beta_series(m, c, e, lam, steps):
    """Bound E[(1-lam*S)^(-m)] with S of law Beta(e,c-e)."""
    require(m >= c > 0 and 0 <= e < c and 0 <= lam < 1, "beta series domain")
    term = F(1)
    total = term
    for j in range(steps):
        term *= lam * (m+j) * (e+j) / ((c+j) * (j+1))
        total += term
    # Each factor is bounded separately for j >= steps.
    ratio = lam * (m+steps)/(c+steps) * max(1, (e+steps)/(1+steps))
    require(ratio < 1, "uncertified geometric tail")
    return total, total + term * ratio / (1-ratio)


def moment_ratio(u, e, b, z, shift, steps=400):
    """I_(M+shift) / I_M at w=1, where I_m=E[(1+z*T)^(-m)]."""
    c = u+e
    m = c+b
    lam = z/(1+z)
    lo, hi = beta_series(m, c, e, lam, steps)
    upper_lo, upper_hi = beta_series(m+shift, c, e, lam, steps)
    return upper_lo/hi/(1+z)**shift, upper_hi/lo/(1+z)**shift


def conditional_score(y):
    w = 1+y
    lo, hi = moment_ratio(F(40), F(1, 2), F(25), 100/w, 1)
    m = F(131, 2)
    return 24/y-m*hi/w, 24/y-m*lo/w


def conditional_controls():
    for y, floor in ((16, 12054), (24, -3516), (36, 1504), (50, -18794)):
        lo, hi = conditional_score(F(y))
        require(floor < 10**6*lo <= 10**6*hi < floor+1, "raw conditional score")
    for left, sign in ((19744, 1), (31395, -1), (39327, 1)):
        for endpoint, s in ((left, sign), (left+1, -sign)):
            lo, hi = conditional_score(F(endpoint, 1000))
            require((lo > 0 if s == 1 else hi < 0), "raw root enclosure")
    print("Raw beta integral: four signed intervals and six isolating endpoints")


def gamma_score_polynomial(y):
    """Clear positive denominators in the finite sum obtained by expanding (D+E)^25."""
    w, total = 1+y, 101+y
    weight = F(1)
    result = F(0)
    for j in range(26):
        term = weight * total**j * w**(25-j)
        result += term * (24*w*total - (65-j)*y*w - (F(1, 2)+j)*y*total)
        weight *= (25-j)*(F(1, 2)+j)/((j+1)*(64-j))
    return result


def sturm_counts(coefficients):
    """Positive rescaling after each pseudo-division preserves the Sturm signs."""
    denominator = lcm(*(c.denominator for c in coefficients))
    poly = [int(c * denominator) for c in coefficients]
    chain = [poly, [i*poly[i] for i in range(1, len(poly))]]
    while len(chain[-1]) > 1:
        divisor = chain[-1]
        remainder = chain[-2][:]
        orientation = -1
        while len(remainder) >= len(divisor):
            highest = remainder[-1]
            shift = len(remainder) - len(divisor)
            remainder = [divisor[-1]*c for c in remainder]
            if divisor[-1] < 0:
                orientation = -orientation
            for i, c in enumerate(divisor):
                remainder[shift+i] -= highest*c
            while remainder and remainder[-1] == 0:
                remainder.pop()
        require(remainder, "stationary polynomial has a repeated root")
        common = gcd(*remainder)
        chain.append([orientation*c//common for c in remainder])

    def variations(y):
        values = [p[-1] if y is None else sum(c*y**i for i, c in enumerate(p))
                  for p in chain]
        values = [v for v in values if v]
        return sum((a > 0) != (b > 0) for a, b in zip(values, values[1:]))

    counts = [variations(y) for y in (0, 16, 24, 36, 50, None)]
    return [a-b for a, b in zip(counts, counts[1:])]


def gamma_coefficient_signs():
    # The positive-sum expression has degree at most 27 after clearing denominators.
    # Recover its monomial coefficients from values at the 28 integer nodes.
    differences = [gamma_score_polynomial(i) for i in range(28)]
    basis = [F(1)]
    coefficients = [F(0)]*28
    for k in range(28):
        for i, value in enumerate(basis):
            coefficients[i] += differences[0]*value
        differences = [b-a for a, b in zip(differences, differences[1:])]
        # binom(y,k+1) = (y-k)*binom(y,k)/(k+1)
        basis = [(a-k*b)/(k+1) for a, b in zip([0]+basis, basis+[0])]
    signs = [(value > 0) - (value < 0) for value in coefficients]
    require(signs == [1]*11 + [-1]*9 + [1]*6 + [-1]*2, "gamma coefficient signs")
    for y in (F(1, 2), F(35), F(99, 2)):
        require(sum(v*y**i for i, v in enumerate(coefficients)) == gamma_score_polynomial(y),
                "off-grid interpolation check")
    require(sturm_counts(coefficients) == [0, 1, 1, 1, 0], "Sturm root counts")
    print("Original gamma integral: 28 coefficient signs, three off-grid evaluations,"
          " Sturm counts 0, 1, 1, 1, 0")


def dependence_controls():
    # R = M*(1-I_(M+1)/I_M). Overshooting U precludes concavity at infinity.
    for b, z in ((F(1, 4), 32), (F(1, 2), 8), (F(2), 4)):
        u, e = F(1), F(1, 2)
        _, hi = moment_ratio(u, e, b, F(z), 1)
        require((u+e+b)*(1-hi) > u, "elasticity overshoot")
    # At w=1, z*R'/M = r1 + M*r1^2 - (M+1)*r2, r_j=I_(M+j)/I_M.
    for e in (F(0), F(1, 2), F(1), F(3, 2)):
        u, b, z = F(3), F(2), F(16)
        m = u+e+b
        lo, hi = moment_ratio(u, e, b, z, 1)
        lo2, hi2 = moment_ratio(u, e, b, z, 2)
        lower = lo + m*lo**2 - (m+1)*hi2
        upper = hi + m*hi**2 - (m+1)*lo2
        require((upper < 0 if e == F(1, 2) else lower > 0), "mixed derivative sign")
    print("Raw beta integral: three endpoint regimes and four mixed derivative signs")


if __name__ == "__main__":
    conditional_controls()
    gamma_coefficient_signs()
    dependence_controls()
