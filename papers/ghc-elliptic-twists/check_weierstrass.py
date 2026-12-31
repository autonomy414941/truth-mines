#!/usr/bin/env python3
"""Small-field trace convention for the three Weierstrass twists."""
from math import isqrt


def rhs(e, u, f):
    if e == 3:
        return u**3 + f*f
    if e == 4:
        return u**3 + f*u
    if e == 6:
        return u**3 + f
    raise ValueError(e)


def trace(p, e, f):
    return -sum({0: 0, 1: 1, p-1: -1}[pow(rhs(e, u, f), (p-1)//2, p)]
                for u in range(p))


def check_primes(e, bound):
    cases = 0
    for p in range(5, bound+1):
        if (p-1) % e or any(p % q == 0 for q in range(2, isqrt(p)+1)):
            continue
        a = trace(p, e, 1)
        quot = {}
        for f in range(1, p):
            b = trace(p, e, f)
            z = pow(f, (p-1)//e, p)
            if (b-z*a) % p or quot.setdefault(z, b) != b:
                raise ArithmeticError((p, e, f, a, b, z))
            cases += 1
        if len(quot) != e or sum(quot.values()):
            raise ArithmeticError((p, e, quot))
    print("exponent", e, "nonzero fibers", cases)


if __name__ == "__main__":
    for n in (3, 4, 6):
        check_primes(n, 199)
