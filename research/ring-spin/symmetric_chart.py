"""Cancellations in a symmetric chart with independent variables T and s."""
import sympy as sp
from ring_metric import l, n, x, y, G, H, Z

g0 = 2*(1-l+n)
K = sp.cancel((x-y)**2 * Z(y, x)/(x+1))
assert sp.cancel(K.subs(x, -1)*g0 - 8*H(-1, y)*H(y, -1)/(1-n)**2) == 0
assert sp.expand(H(-1, -1) - (1-n)*(1-l+n)**2) == 0
print("Elementary flatness on the two axes, arbitrary parameters OK")

# s = (w1-w2)/2, T = (w1+w2)/2, where wi are inverted squared radii.
T, s, U, d, b, u1, d1, b1 = sp.symbols("T s U d b u1 d1 b1")
X = U + T*d + T**2*b
Y = U - T*d + T**2*b
w = s+T
z = s-T
assert sp.expand((X+1-w*(d-z*b)).subs(U, -1+s*d-s**2*b)) == 0
assert sp.expand((Y+1-z*(d-w*b)).subs(U, -1+s*d-s**2*b)) == 0

def V(expr, sign):
    return sp.expand(T*expr.diff(T)+(2*s+sign*T)*sum(
        expr.diff(k)*v for k,v in ((U,u1),(d,d1),(b,b1))))

assert sp.expand(V(X,1).subs({T:-s,u1:d+s*d1-2*s*b-s**2*b1})) == 0
assert sp.expand(V(Y,-1).subs({T:s,u1:d+s*d1-2*s*b-s**2*b1})) == 0

# Exact through quadratic order, leaving G and the second derivative symbolic.
g, gp, gpp = sp.symbols("g gp gpp")
A = 2*s*u1
B = d+2*s*d1
gx = g + T*d*gp + T**2*(b*gp + d**2*gpp/2)
gy = gx.subs(T,-T)
for i in (-1,1):
    for j in (-1,1):
        q = sp.Poly(V(X,i)*V(X,j)*gy - V(Y,i)*V(Y,j)*gx,T)
        assert q.nth(0) == 0
        assert sp.expand(q.nth(1) - 2*A*(2*B*g-A*d*gp)) == 0
        assert sp.expand(q.nth(2) + 2*(i+j)*d*u1*g
                         - 2*(i+j)*u1*(2*B*g-A*d*gp)) == 0
print("Both axial divisors and all four radial cancellations OK")
