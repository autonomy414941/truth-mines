"""Four-dimensional projected spinor equation, exact complex and Clifford checks."""
import sympy as s
from nut_spin import g, eq, axes, E, M, I, zeros, combinations
from itertools import product

z=s.symbols("z")
U=M([1,I,-z,I*z]); V=M([z,-I*z,1,I])
e=M([1,0,0,z])
y=M([0,*s.symbols("u v"),0])
r=M([[-z,0,0,1]])
def C(W):return sum((w*c for w,c in zip(W,g)),zeros(4))
W=M(s.symbols("w:4"))
def dot(a,b): return (a.T*b)[0,0]
for P in U,V:
    eq(C(P)*e)
    eq(r*C(P))
    eq(r*C(W)*C(P)*(e+y))
    eq(r*C(P)*C(W)*(e+y))
    eq(dot(P,U));eq(dot(P,V))
for a,b in combinations(axes,2):
    eq(-(r*g[a]*g[b]*e)[0,0] - (U[a]*V[b]-U[b]*V[a]))
print("Pure line, annihilator, dual row, wedge and projected curvature identity OK")
Z=M(s.symbols("b:4"))
rem=Z-(Z[0]-I*Z[1])*U/2-(Z[2]-I*Z[3])*V/2
eq(rem[0]-I*rem[1]);eq(rem[2]-I*rem[3])
eq(C(Z)*e-C(rem)*e)
eq(C(rem)*e-M([0,2*I*rem[2],2*I*rem[0],0]))
print("Clifford map on the quotient by the null plane has full rank OK")

def proj(A):return (r*A*e)[0,0]
def first(A):return (r*A*E[:,3])[0,0]
A=M(4,4,s.symbols("a:16"))
B=M(4,4,s.symbols("b:16"))
for i,j in product(axes,repeat=2):
    if (i in (0,3))!=(j in (0,3)):
        A[i,j]=B[i,j]=0
eq(proj(A*B-B*A)-proj(A).diff(z)*proj(B)+proj(B).diff(z)*proj(A))
print("Commutator and derivative of the projected connection OK")
a,b=s.symbols("a b")
# a = derivative of z in P, b = derivative of z in Q
eq(proj(A).diff(z)*b-proj(B).diff(z)*a
   -proj(A).diff(z)*(b+proj(B))+proj(B).diff(z)*(a+proj(A))
   +proj(A*B-B*A))
print("Exterior derivative of the projective connection OK")
# Test the leading projected law with arbitrary constants and all vector inputs.
def axes_vec(a):return E[:,a]
for a in axes:
    T=C(axes_vec(a))
    for P in U,V:
        eq(r*C(P)*(e+y))
        for L in (C(P)*T, T*C(P), dot(P,axes_vec(a))*E):
            eq(r*L*(e+y))
print("Scalar and vector correction tests OK")

# Gauge-covariant product rule. At an arbitrary point in a coordinate
# frame chosen normal for h, the local spin frame need not be parallel.
# The components of the Clifford commutator then have derivative -[Omega,T].
pv=s.symbols("p0:4");dz=s.symbols("z0:4")
def block(i):
    b,c,d=s.symbols(f"b{i} c{i} d{i}")
    return M([[b,0,0,c],[0,0,0,0],[0,0,0,0],[d,0,0,-b]])
O=[block(i) for i in axes]
p=[proj(b) for b in O]
d=[q.diff(z) for q in p]
a=[p[i]+dz[i] for i in axes]
S=0
for i,j in combinations(axes,2):
    T=-g[i]*g[j]
    P=proj(T)
    def DP(t):return P.diff(z)*dz[t]-proj(O[t]*T-T*O[t])
    for t in i,j: eq(DP(t)-a[t]*P.diff(z)+d[t]*P)
    # antisymmetrize the derivative of a, ignoring the dOmega term
    # on both sides of the differential identity
    S+=DP(i)*a[j]-DP(j)*a[i]+P*(d[j]*dz[i]-d[i]*dz[j])
    S+=2*P*(d[i]*a[j]-d[j]*a[i])-P*proj(O[i]*O[j]-O[j]*O[i])
eq(S)
print("Exact divergence including projective weight 2 and arbitrary spin frame OK")
