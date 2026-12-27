"""Exact chiral and projective tests for the null-direction transport argument."""
import sympy as s
from itertools import product
from nut_spin import g, axes, M, eq, I, zeros

a,b=s.symbols("a b")
def dot(x,y):return (x.T*y)[0]
def tilt(x,y,k):
    return s.eye(4)+(k-1)*x*y.T+(1/k-1)*y*x.T

H=M(4,4,s.symbols("h0:16"))
for tau,(u,v) in [(1,(0,3)),(-1,(1,2))]:
    P=M([a,I*a,-b,tau*I*b])
    Q=M([b,-I*b,a,tau*I*a])
    col=zeros(4,1);col[u]=a;col[v]=b
    row=zeros(1,4);row[0,u]=-b;row[0,v]=a
    for i,j in product(axes, repeat=2):
        eq((row*(-g[i]*g[j])*col)[0]-(P[i]*Q[j]-Q[i]*P[j]))
    for eps in (1,-1):
        alpha=a-eps*I*b
        n=M([1,0,eps*I,0]);w=M([0,1,0,tau*eps*I])
        U=P/alpha
        Z=-eps*I*alpha*(a+eps*I*b)*n+eps*alpha**2*w
        eq(Z-dot(n,P)*Q+dot(n,Q)*P)
        eq(P*Q.T-Q*P.T-U*Z.T+Z*U.T)
        m0=M([0,1,0,-tau*eps*I])/(2*eps*alpha**2)
        m=m0-dot(m0,U)*n
        basis=U.row_join(Z).row_join(n).row_join(m)
        eq(basis.T*basis-s.eye(4)[:,[2,3,0,1]])
        Omega=sum((Z[k]*(n[j]*H[k,i]-n[i]*H[k,j])*(P[i]*Q[j]-P[j]*Q[i])/8
                   for i,j,k in product(axes,repeat=3)))
        eq(Omega+dot(Z,H*Z)/4)
        for x,y,order in [(Z,m,[1,2,1,s.Rational(1,2)]),(U,n,[2,1,s.Rational(1,2),1])]:
            eq(tilt(x,y,s.Integer(2))*basis-basis*s.diag(*order))
        print("chiral and radial signs",tau,eps,"OK")
