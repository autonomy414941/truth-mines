#!/usr/bin/env python3
"""Symbolic cubic quotient and rigorously checked neighbourhood seeds."""
import json
from pathlib import Path
from subprocess import run
import numpy as np
import sympy as sp
from sympy.polys.domains import ZZ
from sympy.polys.rings import ring
x,y,z=sp.symbols("x y z")
tt=(x,y,z); edges=((0,1),(0,2),(1,2))
ns=[(tt[i]**2+tt[j]**2)*tt[i]**3*tt[j]**3 for i,j in edges]
ds=[(tt[i]**2-tt[j]**2)**2 for i,j in edges]
P=sp.expand(sum(ns[i]*sp.prod(ds[j] for j in range(3) if i!=j) for i in range(3)))
S,extra,ss=sp.symmetrize(P,tt,formal=True)
assert extra==0
p,q,r=[s[0] for s in ss]
assert sp.factor(S.subs(p,0))==-q**2*(q**3+7*r*r)*(2*q**3+9*r*r)
assert sp.factor(S.subs(q,0))==-p*r**4*(2*p**3+27*r)
for axis in (p,q):
 diff=sp.Poly(sp.cancel((S-S.subs(axis,0))/axis),p,q,r)
 assert sum(abs(v)*3**(i+j) for (i,j,k),v in diff.terms())<10**8
R,d=ring("d",ZZ); A,k=ring("k",R)
F=-2*k*d**4+(1+14*k-23*k*k)*d**3+(-7-13*k+71*k*k-63*k**3)*d*d+(12-35*k+42*k*k-27*k**3)*d-2*k
assert sp.expand(S.subs({p:1,q:d.as_expr()*k.as_expr(),r:d.as_expr()*k.as_expr()**2})
                 -d.as_expr()**4*k.as_expr()**7*F.as_expr())==0
G=25*d**7-254*d**6+1094*d**5-2440*d**4+2697*d**3-778*d*d-1040*d-24
assert F.discriminant()==4*d*(d-3)**2*(d+1)**4*G
assert F.LC==-9*d*(7*d+3)
J=d-4+d*k*(18-4*d)-27*d*k*k
assert F.resultant(J)==36*(d-4)*d*d*(d-3)**4*(d+1)**4
cf=[int(G.get((i,),0)) for i in range(7,-1,-1)]
dr=np.roots(cf)
dc=[[float(w.real),float(w.imag)] for w in dr]
misc=[3,-1,-3/7,4]
out=[]
def rts(coefs):
 return [[float(w.real),float(w.imag)] for w in np.roots(coefs)]
for a in list(dr)+misc:
 if a==3: ks=[[0],[1/9,1/9]]
 elif a==-1: ks=[[1,1],[-5/9]]
 else:
  co=[-63*a*a-27*a,-23*a**3+71*a*a+42*a,-2*a**4+14*a**3-13*a*a-35*a-2,a**3-7*a*a+12*a]
  if a==-3/7:co=co[1:]
  ks=[]
  for v in np.roots(co):
   g=next((g for g in ks if abs(g[0]-v)<.0001),None)
   if g is None:ks.append([v])
   else:g.append(v)
 line=[]
 for g in ks:
  v=sum(g)/len(g)
  if a==3 and v==0:ts=[[0,0,2],[1,0,1]]
  elif a==3:ts=[[1/3,0,3]]
  elif a==-1 and v==1:ts=[[1,0,2],[-1,0,1]]
  elif a==4 and abs(v)<.00001:ts=[[0,0,2],[1,0,1]]
  else:ts=[z+[1] for z in rts([1,-1,a*v,-a*v*v])]
  line.append([float(v.real),float(v.imag),len(g),ts])
 out.append(line)
pzero=[[[float(t.real),float(t.imag)] for t in np.roots([1,0,1,-1j*v])]
       for v in [np.sqrt(2)/3,1/np.sqrt(7)]]
from fractions import Fraction as Q
rr, rho = Q(25,10**8), Q(17,10**4)
assert rr*Q(43,100) < Q(476,10**5)**3
assert rr*rr/Q(2,5) < Q(55,10**6)**3
assert Q(476,10**5)*(1+rho)+Q(55,10**6)*(1+rho)**2 < Q(1,200)
assert rho*(Q(1732,1000)-rho)**2 > Q(1,200)
assert Q(1732,1000)**2 < 3
assert 2*rho/(1-rho)<Q(1,280)
assert Q(2,5)**2 < (Q(3,7)-Q(14,10**9))**2
assert (Q(3,7)+Q(14,10**9))**2+Q(14,10**9)**2 < Q(43,100)**2
name = ("verify-coorbital-mixed-cubic-quotient-dyadic.js" if "--dyadic" in __import__("sys").argv
        else "verify-coorbital-mixed-cubic-quotient.js")
run(["node",str(Path(__file__).with_name(name))],
 input=json.dumps([cf,dc,out,pzero]),text=True,check=True)
