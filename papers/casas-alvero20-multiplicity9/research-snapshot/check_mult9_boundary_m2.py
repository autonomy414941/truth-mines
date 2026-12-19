"""Finite initial system for the four exact-multiplicity-nine m=2 masks."""
import sympy as S
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from weighted_pivot import initial_forms,show
from check_outer_111 import gd,cv
v,x=S.symbols('v x')
D=13+11*v
Q=D*(x**10-2*x+1)+2*(x*x+13*x-14)
V=S.Poly(v*Q.subs(x,v),v,modulus=19)
print('components',[g.as_expr() for g,j in V.factor_list()[1]],flush=True)
for s in (91,363,563,795):
 ks=[k for k in range(9,19) if s>>(k-9)&1]
 H,T=initial_forms(s,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),8,10,9)
 print(s,ks,'H1-9',show(H,9),'H1-10',show(H,10),flush=True)
for g,_ in V.factor_list()[1]:
 E=MonogenicFiniteExtension(g.monic());Y=E.convert(v)
 if not E.convert(D):continue
 q=cv(Q,x,E)
 deg=len(gd(q[:],[E.convert(k)*q[k] for k in range(1,len(q))],E))-1
 print(g.as_expr(),'Q repeated degree',deg,'zero?',not q[0],flush=True)
