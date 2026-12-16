#!/usr/bin/env python3
"""Factor the stationary projection and seed rigorously checked root disks."""
import json
from pathlib import Path
from subprocess import run
import mpmath as mp
import numpy as np
import sympy as sp
from sympy.polys.domains import ZZ
from sympy.polys.rings import ring
R,t=ring("t",ZZ)
A,u=ring("u",R)
P=(1+t*t)*t**3*(1-u*u)**2*(t*t-u*u)**2+(1+u*u)*u**3*(1-t*t)**2*(t*t-u*u)**2+(t*t+u*u)*t**3*u**3*(1-t*t)**2*(1-u*u)**2
assert P.degree()==9 and P.get((9,))==(1-t*t)**2*(1+t**3)
D=P.discriminant()
content,D=D.primitive()
assert content==16 and D.degree()==139
F=D.exquo(t**45*(t-1)**28*(t+1)**24*(t*t+1)**2)
assert F.degree()==38 and F.gcd(F.diff(t)).degree()==0
Qt=P.resultant(A.from_dict({m:c.diff(t) for m,c in P.items()}))
assert D.gcd(Qt)==t**45*(t-1)**28*(t+1)**24
uv=sp.Symbol("u")
P_i=sp.Poly(P.as_expr().subs({t.as_expr():sp.I,u.as_expr():uv}),uv,extension=sp.I)
assert P_i.gcd(P_i.diff())==sp.Poly(uv**2,uv,extension=sp.I)
cf=[int(F.get((j,),0)) for j in range(38,-1,-1)]
assert all(abs(n)<2**53 for n in cf)
mp.mp.dps=70
tc=[]
for q in np.roots(cf):
 z=mp.mpc(q.real,q.imag)
 z=mp.findroot(lambda a:mp.polyval(cf,a),(z,z+mp.mpc(".000001",".000001")),tol=mp.mpf("1e-63"))
 tc.append([mp.nstr(z.real,19),mp.nstr(z.imag,19)])
coeff=[]
for j in range(9,-1,-1):
 c=P.get((j,),R.zero)
 coeff.append([float(c.get((n,),0)) for n in range(max(0,c.degree()),-1,-1)])
pc=[];special=[]
for a,b in tc:
 z=complex(float(a),float(b))
 p=np.array([np.polyval(c,z) for c in coeff])
 pc.append([[float(w.real),float(w.imag)] for w in np.roots(p)])
for sg in [1,-1]:
 z=complex(.5,sg*np.sqrt(3)/2)
 p=np.array([np.polyval(c,z) for c in coeff])
 special.append([[float(w.real),float(w.imag)] for w in np.roots(p[1:])])
run(["node",str(Path(__file__).with_name("verify-coorbital-mixed-projection-branches.js"))],
    input=json.dumps([cf,tc,pc,special]),text=True,check=True)
