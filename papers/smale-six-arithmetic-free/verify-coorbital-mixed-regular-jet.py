#!/usr/bin/env python3
"""Exact Rouché and Taylor bounds at the regular mixed triplet."""
import sympy as S
from sympy.polys.rings import ring
from fractions import Fraction as F
H=S.sqrt(3)*S.I
K=S.QQ.algebraic_field(H)
R,X,Y=ring("X,Y",K)
I0=K.from_sympy(H)
om=K.from_sympy((-1+H)/2)
def P(t,u,a=1,b=1):
 return (1+t*t)*t**3*(1-u*u)**2*(t*t-u*u)**2+a*(1+u*u)*u**3*(1-t*t)**2*(t*t-u*u)**2+b*(t*t+u*u)*t**3*u**3*(1-t*t)**2*(1-u*u)**2
Z=P(X+om,Y+om**2)
N=14
def tr(z,n=N):
 return R.from_dict({k:v for k,v in z.items() if sum(k)<=n})
def iv(a):
 f=K.one/a.get((0,0))
 w=R.one-tr(a*f);b=R.one;z=R.one
 for _ in range(N):
  b=tr(b*w);z+=b
 return tr(z*f)
def conj(c):
 w=c.to_list()
 return c if len(w)<2 else K([-w[0],w[1]])
def cj(z):
 return R.from_dict({(j,i):conj(v) for (i,j),v in z.items()})
u=-X
for n in range(2,N+1):
 q=sum(c*X**i*tr(u**j,n) for (i,j),c in Z.items() if i+j<=n)
 u+=X**n*q.get((n,0),K.zero)/K(27)
T=X+om; U=u+om**2
v=iv(tr(T*T));w=iv(tr(U*U))
det=iv(tr(v*cj(w)-cj(v)*w))
B=tr((w-cj(w))*det);C=tr((cj(v)-v)*det)
G=tr((1+B*T)*cj(1+B*T)-C*C*U*cj(U))
R0=tr(B*T*iv(tr(T*T-1))-C*U*iv(tr(U*U-1))+B*C*T*U*iv(tr(U*U-T*T)))
E=tr((R0+cj(R0))/K(2))
def absv(a):
 w=a.to_list()
 return F(w[-1].numerator,w[-1].denominator).__abs__( )+(2*F(w[0].numerator,w[0].denominator).__abs__() if len(w)==2 else 0)
def bounds(P,d):
 return sum(absv(v) for k,v in P.items() if sum(k)==d)
def coeffsize(P,r,s,low):
 return sum(absv(v)*r**i*s**j for (i,j),v in P.items() if i+j>=low)
R0=F(1,100); D0=F(1,100)
assert Z.get((1,0))==Z.get((0,1))==K(-27)
assert coeffsize(Z,R0,R0+D0,2)<27*D0
for a,b in [(1,-1),(-1,1),(-1,-1)]:
 Q=P(X+om,Y+om**2,a,b)
 assert coeffsize(Q,R0,R0+D0,1)<9
 const=K.to_sympy(Q[(0,0)])
 assert abs(S.re(const))>=9
assert tr(G,2)==K(12)*(1-I0)*X**2+K(12)*(1+I0)*Y**2
assert tr(E,3)==-(K(17)/K(6))*(X**3+Y**3)
r=F(1,500)
a=r/R0
tail=20*(N+2)*a**(N+1)/(1-a)**2
phase=sum(bounds(G,i)*r**(i-2) for i in range(3,N+1))+tail/r**2
energy=sum(bounds(E,i)*r**(i-3) for i in range(4,N+1))+tail/r**3
assert phase<F(13,10) and energy<F(23,10)
print('regular mixed phase: radius 1/500; phase error < 1.3, energy error < 2.3')
