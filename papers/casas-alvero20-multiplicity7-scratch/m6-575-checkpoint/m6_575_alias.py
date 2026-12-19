from weighted_pivot import initial_forms
import sympy as S
from math import comb
ks=[7,8,9,10,11,12,16]
a,b,c,d,e,f,r,x=vars=S.symbols('a b c d e f r x')
T=[(16,),(11,16),(10,11,16),(9,10,11,16),(8,9,10,11,16)]
for m in T:
 al=dict(zip(ks,range(7)))
 for k in m:al[k]=5
 H,Q=initial_forms(575,al,[1]*8,6,13,7)
 w=min(k[0] for k in H)
 V={}
 for (ww,p,ex),v in H.items():
  if ww==w:V[p]=V.get(p,0)+v*S.prod(x**k for x,k in zip(vars,ex))
 print(m,w,{p:S.Poly(v,*vars,modulus=19).as_expr() for p,v in V.items()})
