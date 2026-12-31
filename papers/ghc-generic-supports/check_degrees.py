#!/usr/bin/env python3
"""Integer tests for intersection coefficients in the single-support construction."""
from math import comb, factorial, gcd, prod


def require(condition, data):
    if not condition:
        raise ArithmeticError(data)


def multis(degrees):
    return factorial(sum(degrees)) // prod(factorial(i) for i in degrees)


def matrix_test():
    count = 0
    for a in range(1, 13):
        for q in range(2, 9):
            for s in range(a+1):
                vol = [i*i+1 for i in range(1, q+1)]
                ratio = comb(a, s)
                for i in range(q):
                    for k in range(q):
                        exponents = [a]*q
                        exponents[i] -= a-s
                        exponents[k] -= s
                        term = multis(exponents)*prod(vol)//vol[i]
                        degree = multis([a]*(q-1))*prod(vol)//vol[i]
                        require(term == degree*(1 if i == k else ratio),
                                (a, q, s, i, k))
                det = (1-ratio)**(q-1)*(1+(q-1)*ratio)
                require(bool(det) == (0 < s < a), (a, s, q))
                count += 1
    return count


def elementary(weights, degree):
    # Compute [z^degree] product(1+w_i*z) independently of the closed formulas.
    poly = [1]+[0]*degree
    for w in weights:
        for i in range(degree, 0, -1):
            poly[i] += w*poly[i-1]
    return poly[degree]


def slopes_test():
    count = 0
    for a in range(1, 8):
        for r in range(a+1, a+6):
            for b in range(a+1, a+5):
                R = r+a-1
                M = comb(R, a-1)*b**(a-1)
                b2 = M*(a+1)
                b3 = b2+1
                E1 = [b]*R
                E2 = [b2]*r+[b3]*(a-1)
                require(elementary(E1, a-1) == M, (a, r, b))
                require((elementary(E2, a-1)-1) % M == 0, (a, r, b, M))

                # On the fiber, for the test take positive roots downstairs
                # of degrees t+1,...,t+r for E and t for the remaining lines.
                z = b+2
                t = 20*(b3+M+z)
                roots = [t+i for i in range(1, r+1)]+[t]*(a-1)
                def slope(j, zz):
                    return (elementary(roots+[t], a)
                            - elementary(E1+[j], a)
                            - elementary(E2+[zz], a))
                start = b+1
                zz = start+(slope(z, start)-1) % M
                d1, d2 = slope(z-1, zz), slope(z, zz)
                require(d1-d2 == M and (d2-1) % M == 0, (d1, d2, M))
                require(d2 > 0 and gcd(d1, d2) == 1, (d1, d2))
                count += 1
    return count


def line_test():
    # Lines d1*x + d2*y = D tested against
    # (x-y)(x-2y)(x+y-12)(2x+3y-16) of degree 4.
    count = 0
    for d1 in range(1, 12):
        for d2 in range(1, 12):
            if gcd(d1, d2) > 1:
                continue
            lo = 4
            for D in range(1750, 1800):
                x0 = lo+((D-d1*lo)*pow(d1, -1, d2)) % d2
                bad = 0
                for i in range(5):
                    x = x0+i*d2
                    y = (D-x*d1)//d2
                    require(x >= lo and y >= lo and d1*x+d2*y == D,
                            (D, d1, d2, x, y))
                    bad += int((x-y)*(x-2*y)*(x+y-12)*(2*x+3*y-16) == 0)
                require(bad <= 4, (d1, d2, D))
                count += 1
    return count


if __name__ == "__main__":
    print("matrix cases", matrix_test())
    print("exceptional degree cases", slopes_test())
    print("degree lines", line_test())
