"""Exact rational nonidentity witnesses for the connected O6+A5 pole."""
from fractions import Fraction as Q
from itertools import product

m = tuple(map(Q, (2, 3, 5, 7)))  # O,A,B,C
d, a, b, c = m
total = sum(m)
count = 0
for signs in product((-1, 0, 1), repeat=4):
    plus = sum(w for w, s in zip(m, signs) if s == 1)
    minus = sum(w for w, s in zip(m, signs) if s == -1)
    if not plus or not minus:
        continue
    r = plus / minus
    z = Q(0), Q(1), -r, (r*b-a)/c
    lam = total / (plus+minus)
    normal = [w*({1:lam, 0:0, -1:-r*lam}[s])/2 for w, s in zip(m, signs)]
    lhs = sum(w*zi for w, zi in zip(normal,z))
    rhs = Q(3,2)*sum(w*zi**2 for w,zi in zip(m,z)) - total*r
    assert lhs != rhs, (signs, lhs, rhs)
    count += 1
assert count == 50
print("50 exact rational violations of the necessary mixed-eleven moment")
