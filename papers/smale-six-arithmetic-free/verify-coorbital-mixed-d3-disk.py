#!/usr/bin/env python3
"""Exact rational majorants for the wide d=3 Rouché chart."""
from fractions import Fraction as Q

a, h = Q(1, 9), Q(1, 1000)
small, wide = Q(1, 2000), Q(1, 250)


def high_order(k):
    return (
        h**2 * (2 + 5*k + 136*k*k + 63*k**3)
        + h**3 * (1 + 10*k + 23*k*k)
        + h**4 * 2*k
    )


assert (
    h * (3 + 49*small + 153*small**2 + 405*small**3)
    + high_order(small)
    < 648*small*(a-small)**2
)
assert (
    h * (288*wide**2 + 405*wide**3)
    + high_order(a+wide)
    < 648*(a-wide)*wide**2
)
u = Q(1, 20)
assert (3+h)*small*(u+small) < u*u*(1-u)
assert u*u/(1-2*u)**2 < Q(3, 100)
v = Q(11, 50)
e1 = 3*wide + h*(a+wide)
e0 = 3*wide*(2*a+wide) + h*(a+wide)**2
assert e1*(Q(1, 3)+v) + e0 < v**3
assert v*v < Q(1, 18)
print("Verified all six rational inequalities for the d=3 disk")
