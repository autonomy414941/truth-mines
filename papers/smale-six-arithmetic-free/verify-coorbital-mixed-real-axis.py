#!/usr/bin/env python3
"""Exact real discriminant and input for the validated quotient tube test."""
from pathlib import Path
from subprocess import run
import json
import numpy as np
import sympy as sp
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
R,d=ring("d",ZZ);A,k=ring("k",R)
F=-2*k*d**4+(1+14*k-23*k*k)*d**3+(-7-13*k+71*k*k-63*k**3)*d*d+(12-35*k+42*k*k-27*k**3)*d-2*k
G=25*d**7-254*d**6+1094*d**5-2440*d**4+2697*d**3-778*d*d-1040*d-24
assert F.discriminant()==4*d*(d-3)**2*(d+1)**4*G
gg=sp.Poly(G.as_expr(),d.as_expr())
iso=sp.polys.polytools.intervals(gg,eps=sp.Rational(1,10**15))
assert len(iso)==3 and all(m==1 for _,m in iso)
limits=[("-.411575221","-.411575219"),("-.023525435","-.023525433"),
        ("2.882219503","2.882219505")]
for ((a,b),m),(x,y) in zip(iso,limits):
 assert sp.Rational(x)<a<b<sp.Rational(y)
qa=[[i,j,int(v)] for (j,),c in F.items() for (i,),v in c.items()]
# Run the earlier radius-1e-9 discriminant-box certificate first.
base=Path(__file__).with_name("verify-coorbital-mixed-cubic-quotient.py")
import sys
dyadic = "--dyadic" in sys.argv
run([sys.executable,str(base)] + (["--dyadic"] if dyadic else []),check=True)
seed=np.roots([int(G.get((i,),0)) for i in range(7,-1,-1)])
exc=sorted(float(z.real) for z in seed if z.imag==0)
assert len(exc)==3
for c,((a,b),_) in zip(exc,iso):
 assert max(abs(sp.Rational(c)-a),abs(sp.Rational(c)-b))<sp.Rational(1,10**12)
name = ("verify-coorbital-mixed-real-axis-dyadic.js" if dyadic
        else "verify-coorbital-mixed-real-axis.js")
run(["node",str(Path(__file__).with_name(name))],
    input=json.dumps([qa,exc]),text=True,check=True)
