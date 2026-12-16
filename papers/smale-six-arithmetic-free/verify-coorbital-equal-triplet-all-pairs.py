"""Exclude equal-triplet regular poles for arbitrary opposite pair."""
from itertools import product
import sympy as sp

x, p = sp.symbols("x p", real=True)
rad = sp.sqrt(3)
field = sp.QQ.algebraic_field(rad)

def is_negative(value):
    b = value.coeff(rad)
    a = value-b*rad
    if not (a.is_Rational and b.is_Rational):
        raise SystemExit(f"not a rational surd: {value}")
    if a <= 0 and b <= 0:
        return a != 0 or b != 0
    if a >= 0 and b >= 0:
        return False
    if a > 0:
        return a*a < 3*b*b
    return a*a > 3*b*b

for A, B in product((1, -1), repeat=2):
    L = A*p*x**3*(1-x*x)/(2*(1+x*x)**2)
    H2 = (2*L-p*(1-x**4))/3
    D0 = p*(sp.I+x**3)
    D1 = p*(sp.I-x**5)
    a = B*17*rad/16
    b = 9*D0/8
    c = -B*5*rad*H2/4+3*L
    d = 3*D1-sp.Rational(3,2)*D0*H2
    disc = b**2*c**2-4*a*c**3-4*b**3*d-27*a**2*d**2+18*a*b*c*d
    re, im = sp.expand_complex(disc/p**2).as_real_imag()
    cols = [sp.Poly(sp.fraction(sp.together(v))[0], p, x, domain=field)
            for v in (re, im)]
    if any(col.degree(p) != 3 for col in cols):
        raise SystemExit("unexpected p degree")
    res = cols[0].resultant(cols[1])
    if res.degree() != 129:
        raise SystemExit("unexpected resultant degree")
    for f, power in [(x, 9), (x-1, 3), (x+1, 3), (x*x+1, 8)]:
        res = res.exquo(sp.Poly(f**power, x, domain=field))
    n = res.degree()
    if n != 98:
        raise SystemExit("unexpected residual degree")
    coeffs = list(reversed(res.all_coeffs()))
    transformed = [sp.expand(sum(sp.binomial(n-j,k-j)*coeffs[j]
                                 for j in range(k+1))) for k in range(n+1)]
    if not all(is_negative(v) for v in transformed):
        raise SystemExit(f"real interval sign check failed: {A}, {B}")
    print(f"A={A:+d}, B={B:+d}: degree 129; 99 negative transformed coefficients.")
print("PASS: no common discriminant zero on 0 < x < 1.")
