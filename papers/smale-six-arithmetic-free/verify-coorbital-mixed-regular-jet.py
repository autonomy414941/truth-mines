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
N=18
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
r=F(1,280)
a=r/R0
tail=20*(N+2)*a**(N+1)/(1-a)**2
phase=sum(bounds(G,i)*r**(i-2) for i in range(3,N+1))+tail/r**2
energy=sum(bounds(E,i)*r**(i-3) for i in range(4,N+1))+tail/(40*r**3)
# Center-subtracted Cauchy majorant for the energy, on the same bidisc.
g=F("1.732"); dv=F(".021"); dw=F(".043")
det_change=2*(dv+dw+dv*dw)
assert g-det_change>F("1.6")
b=F(".14"); c=F(".11")
assert (2*dw+det_change)/F("1.6")<b
assert (2*dv+det_change)/F("1.6")<c
dt=F(".01"); du=F(".02")
d1=2*dt+dt*dt; d2=2*du+du*du; d3=d1+d2
assert g-d3>F("1.67")
m=F("1.67")
b1=(b+(1+b)*dt)/m+d1/(g*m)
b2=(c+(1+c)*du)/m+d2/(g*m)
b3=(b+c+b*c+(1+b)*(1+c)*(dt+du+dt*du))/m+d3/(g*m)
assert b1+b2+b3<F("1/2")
assert phase<3 and energy<F("3.4")
assert F(".064")-F(".064")**3/6>F(1,16)
assert F(".706")**2<F(1,2) and F(17,3)*(F(".706")-F(".096"))>F("3.4")
print('regular mixed phase: radius 1/280; phase error <3, energy error <3.4')
