"""Exact scalar-Hessian exclusions for the unrestricted Euler primary branch."""

from collections import defaultdict
from itertools import product
from math import comb

# The replay uses explicit failures even when invoked under python -O.
if not __debug__:
    raise RuntimeError('run without -O so that exact checks are enabled')

import sympy as s

x, y, z, u = s.symbols("x y z u", positive=True)
a, b, c = s.symbols("a b c", real=True)
d, e, span = a + c, b - c, a + b
q1 = (1 + b*c) / (d*span)
q2 = (a*b - 1) / (d*e)
q3 = (1 - a*c) / (span*e)
assert s.cancel(q1 + q2 + q3 - 1) == 0
assert s.cancel(-a*q1 + c*q2 + b*q3) == 0
assert s.cancel(a*a*q1 + c*c*q2 + b*b*q3 - 1) == 0

sigma1, sigma2, sigma3 = -a + b + c, -a*b - a*c + b*c, -a*b*c
m3 = sigma1 + sigma3
m4 = sigma1*m3 - sigma2
m5 = sigma1*m4 - sigma2*m3 + sigma3
cov_num = 2*m5 + m3*(1-m4)
g = (-x**3*z**3 - x**2*z**3 - x*y**2*z**2 + x*y**2*z
     + x*y*z**3 - x*y*z + x*z**2 + y**3*z**3 - y**3*z
     + y**2*z - y**2 + 1)
under = {a:u, b:1/(u*z), c:y/u}
assert s.cancel((u*z)**3*cov_num.subs(under) - g.subs(x,u*u)) == 0

# Conservative upper bound for the left adjacent gap multiplier.
# The distant contribution has a minus sign, so its radical is bounded below.
upper = (
    (q1*(1+a*a)**2*(a+1/(2*a)) + q2*(1+c*c)**2*(1+c*c/2))/d**3
    - q3*b*(1+b*b)**2*(2*b+a-c)/(e*e*span*span)
)
D, E, T = 1+x*y, 1-y*z, z+x
A = (z+x*y)*(1+x)**2*(2+x)/(2*D**4*T)
J = (1-z)*(1+x*y*y)**2*(2+x*y*y)/(2*D**4*E)
C = (1-y)*(z*z+x)**2*(2*x+z*(1-x*y))/(T**3*E**3)
over = {a:1/u, b:u/z, c:u*y}
assert s.cancel(upper.subs(over) - ((A-C).subs(x,u*u)+u**3*J.subs(x,u*u))) == 0
p = s.cancel(2*D**4*E**3*T**3*(2-A-x*J+C))


def transform(poly, axis, half):
    """Multiply by (2+2t)^n after x_i=t/(2+2t) or 1-t/(2+2t)."""
    n = max(k[axis] for k in poly)
    kernels = {}
    for k in range(n+1):
        result = defaultdict(int)
        for j in range(n-k+1):
            weight = comb(n-k,j)*2**(n-k)
            if half == 0:
                result[k+j] += weight
            else:
                for i in range(k+1):
                    result[i+j] += weight*comb(k,i)*2**(k-i)
        kernels[k] = result
    out = defaultdict(int)
    for k,c in poly.items():
        for i,w in kernels[k[axis]].items():
            out[k[:axis]+(i,)+k[axis+1:]] += c*w
    return out


def check_positive(expr, samples, expected):
    poly = {k:int(v) for k,v in s.Poly(expr,x,y,z).terms()}
    actual = []
    for halves in product(range(2), repeat=3):
        out = poly
        for axis,half in enumerate(halves):
            out = transform(out,axis,half)
        assert all(w >= 0 for w in out.values()), halves
        actual.append(sum(w>0 for w in out.values()))
    assert actual == expected, actual
    # In homogeneous Bernstein coordinates, on each product of open
    # half-intervals and their endpoints the same monomials vanish.
    # One exact positive evaluation in each admissible stratum suffices.
    for point in product(*samples):
        assert sum(v*s.prod(t**n for t,n in zip(point,k)) for k,v in poly.items()) > 0, point
    print(actual)


interior = tuple(s.Rational(k,4) for k in (1,2,3))
check_positive(g, (interior,(0,*interior),interior), [64,64,52,64,64,60,51,57])
check_positive(p, ((*interior,1),(0,*interior),interior),
               [450,504,450,480,504,504,504,480])
print("Euler scalar exclusions: exact identities and strict signs verified")
