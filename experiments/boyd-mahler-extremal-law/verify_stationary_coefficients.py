"""Check Boyd curvature extrema and Condon coefficients with rational arithmetic."""

from fractions import Fraction as F


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cosine_jet(a, b):
    # g(v) = 2*pi/3 + (a*v^2+b*v^4)/sqrt(3); return nonconstant terms.
    return -a/2, -b/2 + a*a/12


def multiply(left, right):
    result = [0]*(len(left)+len(right)-1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    return result


def derivative(poly):
    return [i*c for i, c in enumerate(poly) if i]


def value(poly, x):
    total = 0
    for c in reversed(poly):
        total = total*x + c
    return total


def optimal_ratio():
    from math import comb

    e, t = [-1, 6, -1], [-1, 13, -5, 1]
    # Logarithmic derivative numerator of z*E^(3/2)/T.
    first = multiply([(2+3*i)*c for i, c in enumerate(e)], t)
    second = [0]+multiply([2*c for c in e], derivative(t))
    j = [(a-b)/F(2) for a, b in zip(first, second)]
    shifted = [sum(c*comb(i, k)*2**(i-k) for i, c in enumerate(j) if i >= k)
               for k in range(len(j))]
    require(shifted == [99, -31, -108, -36, -3, -1], "support curvature derivative")
    lo, hi = F(27447014, 10**7), F(27447015, 10**7)
    require(value(j, lo) > 0 > value(j, hi), "optimal exponent bracket")
    # E increases here. Bound the defining fraction without cancellation.
    ratio_lo = (4-hi)*(lo+1)**2/(hi*value(e, hi))
    ratio_hi = (4-lo)*(hi+1)**2/(lo*value(e, lo))
    require((1-2*F(5049, 100000))**2 < ratio_lo <= ratio_hi
            < (1-2*F(5048, 100000))**2, "optimal slope interval")
    require(value(j, 4) < 0 < value(j, F(5, 2)), "endpoint optimum passed")


def main():
    optimal_ratio()
    target = (F(1, 2), -F(1, 24))
    a = -2*target[0]
    b = 2*(a*a/12 - target[1])
    require(cosine_jet(a, b) == target and (a, b) == (-1, F(1, 4)), "cosine jet")
    # Scale c and q by sqrt(3). The inverse quadratic coordinate has
    # v = y + (q/c)*y^3; its Jacobian has quadratic coefficient 3*q/c.
    scaled_c, scaled_q = -2*a, b
    inverse_cubic = scaled_q / scaled_c
    require(scaled_c * inverse_cubic == scaled_q, "quadratic phase cancellation")
    stationary_over_sqrt_three = 3*inverse_cubic / scaled_c
    support_over_sqrt_three = 1/(2*scaled_c)
    ratio = stationary_over_sqrt_three / support_over_sqrt_three
    require((stationary_over_sqrt_three, support_over_sqrt_three, ratio)
            == (F(3, 16), F(1, 4), F(3, 4)), "stationary and support corrections")
    low, high, third = F(707, 1000), F(708, 1000), F(578, 1000)
    require(2*low**2 < 1 < 2*high**2 and 3*third**2 > 1, "square-root intervals")
    upper_eta = F(1, 2) + (1-low)/4 + (1-2*low+third)/4
    lower_eta = 1-high/4
    require(ratio*lower_eta > upper_eta, "coefficient sign")
    require(cosine_jet(a, -b) != target, "reversed quartic passed the jet check")
    require(not (ratio/2*lower_eta > upper_eta), "halved correction passed sign check")
    print("PASS: extremizing exponent ratio, inverse cosine jet, stationary amplitude, positive eta separation,"
          " 2 negative controls")


if __name__ == "__main__":
    main()
