#!/usr/bin/env python3
"""Exact norm and reciprocal gcd for the type 693 double/double branch."""
from sympy import Poly, QQ, Symbol, cancel, denom, fraction, lcm
from sympy import factor_list

s = Symbol("s")
K, J = 1+s, 1+1/s
V, Z = (1+J)/2, (1+J)/(2*J)
U = cancel(V*(1+K*J)/(K*(J-1)))
Dq = cancel(V*(J+K)/(J-1))
# Order: B, P, Q, S, T. A is the origin.
positions = [(U,U), (V,U), (Dq,U), (V,U/V), (V,U/J)]
distances2 = [U,V,Dq,1,Z]
masses = [1/(1+s)**2, 1/s**2, 1, 1/(2*s+1)**2, 1/(1+s)**2]
cx, cy = (cancel(sum(m*q[i] for m,q in zip(masses,positions))) for i in range(2))
coeffs = []
radicals = []
for (x,y), a, mass in zip(positions, distances2, masses):
    n, d = fraction(cancel(a))
    coeffs.append(cancel(mass*(x*cy-y*cx)/(a*a*d)))
    radicals.append(Poly(n*d, s, domain=QQ))

common = lcm([denom(c) for c in coeffs])
poly = lambda e: Poly(cancel(e),s,domain=QQ)
terms = {1<<i:poly(common*c) for i,c in enumerate(coeffs)}
terms[0] = terms.pop(1<<3)  # AS^2=1, so no extension for bit 3.
for bit_index in [0,1,2,4]:
    bit = 1 << bit_index
    product = {}
    for a, x in terms.items():
        for b, y in terms.items():
            c = a^b
            cross = a&b
            elem = x*y
            for i, r in enumerate(radicals):
                if cross & (1<<i):
                    elem *= r
            if b & bit:
                elem = -elem
            product[c] = product.get(c, poly(0))+elem
    terms = {i:x for i,x in product.items() if not x.is_zero}
    assert all(not(i&bit) for i in terms)
assert set(terms)=={0}
norm = terms[0].clear_denoms()[1].primitive()[1]
reverse = Poly.from_list(norm.all_coeffs()[::-1],s,domain=QQ)
gcd = norm.gcd(reverse)
print("norm degree",norm.degree())
print("reciprocal gcd",factor_list(gcd.as_expr()))
print("common denominator",factor_list(common))
assert gcd == poly((s+1)**16*(s*s+3*s+1)**8)
assert poly(common) == poly(4*(2*s+1)**3*s**4*(s+1)**8*(s*s+3*s+1))
assert norm.degree()==288
