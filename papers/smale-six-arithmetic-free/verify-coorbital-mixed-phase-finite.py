#!/usr/bin/env python3
"""Exact specializations for the mixed-phase conjugate-energy eliminants."""
from sympy.polys.rings import ring
from sympy.polys.domains import GF
P=101
R,k=ring('k',GF(P))
S,x=ring('x',R)
def stationary(t,u,a,h):
 return (1+t*t)*t**3*(1-u*u)**2*(t*t-u*u)**2 + a*(1+u*u)*u**3*(1-t*t)**2*(t*t-u*u)**2 + h*(t*t+u*u)*t**3*u**3*(1-t*t)**2*(1-u*u)**2
def fixture(t,u,a,h):
 assert all(d%P for d in (t,u,t*t-1,u*u-1,u*u-t*t,1-t**3))
 assert stationary(t,u,a,h)%P==0
 D=t**3-k*u**3; N=t*t*(k*u**3-1); C=R(u*u*(1-t**3))
 V=-k*(D+N*x)
 # reflected stationary multiplied by C^9
 f=(1+x*x)*x**3*(C*C-V*V)**2*(C*C*x*x-V*V)**2*C + a*(C*C+V*V)*V**3*(1-x*x)**2*(C*C*x*x-V*V)**2 + h*(C*C*x*x+V*V)*x**3*V**3*(1-x*x)**2*(C*C-V*V)**2
 # C^9 scaling: first term's power is C^(9-8)=C, last two C^(9-9)=1.
 g=(D*x*x+N)*k*k*(D+N*x)**2+C**3*x*x
 d1=x*x-1; d2=V*V-C*C; d3=V*V-C*C*x*x
 E0=N*D*t*pow(t*t-1,-1,P)-a*C*D*u*pow(u*u-1,-1,P)+h*N*C*t*u*pow(u*u-t*t,-1,P)
 E=E0*d1*d2*d3+N*D*x*d2*d3-a*C*C*D*V*d1*d3+h*N*C*C*x*V*d1*d2
 A=g.resultant(f); B=g.resultant(E)
 base=k**8*N**5*D**5
 AA,BB=A.exquo(base),B.exquo(base)
 assert (A.degree(),B.degree())==(116,53)
 assert (AA.degree(),BB.degree())==(98,35)
 assert AA.gcd(BB).degree()==0
 print(f'curve signs {a:+},{h:+}: degrees 98 and 35; mod 101 gcd 1')
for t,u,a,h in [(2,6,1,1),(3,40,1,-1),(3,34,-1,1),(2,95,-1,-1)]:
 fixture(t,u,a,h)
