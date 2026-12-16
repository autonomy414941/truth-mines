"""Exact equal-triplet critical identities and eight cubic discriminant gcds."""
from itertools import product
import sympy as sp

t, x = sp.symbols("t x", real=True)
w = [sp.S.One, t, -1-t]
edges = [(0, 1), (0, 2), (1, 2)]
g2, ell, e = [], [], []
for i, j in edges:
    u, v = w[i], w[j]
    g2.append(-u*v/(u-v)**2)
    ell.append((u+v)*(u*sp.diff(v, t)-v*sp.diff(u, t))/(2*u*v*(u-v)))
    e.append(sp.factor(g2[-1]*ell[-1]**2))
V2 = sum(g2) + sum((e[3-i-j]-e[i]-e[j])/(ell[i]*ell[j]) for i, j in edges)
N, D = (1+t+t*t)**3, t*t*(1+t)**2
J = N/D
if sp.cancel(V2-(324*J**2+6237*J+2187)/(4*J-27)**2) != 0:
    raise SystemExit("critical value identity failed")

a, b, c, d = 1024, 39168, 381024, 111537
# X_i = -4*(G_i')^2, with the explicit edge denominators in the equal-phase note.
nums = ((1+t)**2, t*t, 1)
dens = (t*(1-t)**4, (-1-t)*(2+t)**4, t*(-1-t)*(1+2*t)**4)
cleared = [nums[i]*dens[(i+1) % 3]*dens[(i+2) % 3] for i in range(3)]
numerator = sum(cleared)**2-4*sum(cleared[i]*cleared[j] for i, j in edges)
expected = D*(1+t+t*t)**2*(a*N**3+b*N**2*D+c*N*D**2+d*D**3)
if sp.expand(numerator-expected) != 0:
    raise SystemExit("critical shape cubic identity failed")
jvar = sp.symbols("J")
f = a*jvar**3+b*jvar**2+c*jvar+d
if any(f.subs(jvar, i) % 5 == 0 for i in range(5)):
    raise SystemExit("cubic is not irreducible mod 5")
if not (sp.discriminant(f, jvar) < 0 and f.subs(jvar, -sp.Rational(1,3)) < 0
        and f.subs(jvar, -sp.Rational(1,4)) > 0):
    raise SystemExit("critical cubic real root check failed")

for A, B, W in product((1, -1), repeat=3):
    L = A*x**3*(1-x*x)/(2*(1+x*x)**2)
    H2 = (2*L-1+x**4)/3
    C0 = sp.I+W*x**3
    C1 = sp.I-W*x**5
    p = B*17*sp.sqrt(3)/16
    q = 9*C0/8
    r = -B*5*sp.sqrt(3)*H2/4+3*L
    s = 3*C1-sp.Rational(3,2)*C0*H2
    disc = q**2*r**2-4*p*r**3-4*q**3*s-27*p**2*s**2+18*p*q*r*s
    re, im = map(sp.together, sp.expand_complex(disc).as_real_imag())
    re_poly = sp.Poly(sp.fraction(re)[0], x, extension=sp.sqrt(3))
    im_poly = sp.Poly(sp.fraction(im)[0], x, extension=sp.sqrt(3))
    if sp.gcd(re_poly, im_poly).degree() != 0:
        raise SystemExit(f"discriminant gcd failed: {A, B, W}")
    print(f"{A:+d} {B:+d} {W:+d}: degrees {re_poly.degree()}, "
          f"{im_poly.degree()}, gcd 1")
print("PASS: equal-triplet identities and all eight discriminant gcds.")
