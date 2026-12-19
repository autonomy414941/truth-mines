"""Symbolic checks for the three-eigenvalue proof of E_{3,3} (refined BMV, OQP 40).

3S(x,y,z) = x^3+y^3+z^3 + sum_sym x^2 y - 9xyz is 3 times the S_3-symmetrisation of
K(x,y,z) = x^3 + 2x^2 y - 3xyz, the three-cycle kernel of V + 2E - 3C.
"""
import sympy as sp

x, y, z, a, m = sp.symbols('x y z a m', nonnegative=True)
S3 = lambda x, y, z: (x**3 + y**3 + z**3 + x**2*(y + z) + y**2*(x + z) + z**2*(x + y)
                      - 9*x*y*z)

# (1) symmetrisation of K
K = lambda x, y, z: x**3 + 2*x**2*y - 3*x*y*z
perm = [(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)]
assert sp.expand(sum(K(*p) for p in perm) / 2 - S3(x, y, z)) == 0

# (2) diagonal: 3S(a,a,m) = (a-m)^2 (m+4a)
assert sp.expand(S3(a, a, m) - (a - m)**2 * (m + 4*a)) == 0

# (3) polynomial three-cycle decomposition: 3S = sum_m (o1-m)(o2-m)(m+2o1+2o2)
G0 = lambda m, p, q: (p - m)*(q - m)*(m + 2*p + 2*q)
assert sp.expand(G0(x, y, z) + G0(y, x, z) + G0(z, x, y) - S3(x, y, z)) == 0

# (4) R - 3S = (y-x)(z-y) Phi for x<y<z, with
#     R = D_x(y)D_x(z) + D_y(x)D_y(z) + D_z(x)D_z(y), D_m(a) = |a-m| sqrt(m+4a).
P, Q, P2, Q2 = x + 4*y, x + 4*z, z + 4*x, z + 4*y
sq = sp.sqrt
R = ((y - x)*(z - x)*sq(P*Q) + (y - x)*(z - y)*sq((y + 4*x)*(y + 4*z))
     + (z - x)*(z - y)*sq(P2*Q2))
Phi = (sq((y + 4*x)*(y + 4*z)) + y + 2*x + 2*z
       - 8*(z - x)*(z - y)/(sq(P) + sq(Q))**2 - 8*(z - x)*(y - x)/(sq(P2) + sq(Q2))**2)
diff = R - S3(x, y, z) - (y - x)*(z - y)*Phi
import random
for _ in range(200):
    vals = sorted(sp.Rational(random.randint(0, 10**6), 10**5) for _ in range(3))
    v = diff.subs({x: vals[0], y: vals[1], z: vals[2]}).evalf(50)
    assert abs(v) < 1e-30, v
# exact form of the AM-GM step used in (4)
p, q = sp.symbols('p q', positive=True)
assert sp.simplify(sp.sqrt(p*q) - (p + q)/2 + (q - p)**2/(2*(sp.sqrt(p) + sp.sqrt(q))**2)) == 0

# (5) lower bound Phi >= 2x on random sorted triples (proof: fractions <= 2z and <= 2y)
for _ in range(2000):
    vals = sorted(sp.Rational(random.randint(1, 10**6), 10**random.randint(0, 6)) for _ in range(3))
    v = (Phi - 2*x).subs({x: vals[0], y: vals[1], z: vals[2]}).evalf(30)
    assert v >= -1e-20, (vals, v)
print("all identities verified")
