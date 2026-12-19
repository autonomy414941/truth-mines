import sympy as S
from math import comb
from itertools import product
# H12's residue e=1; classify distinct nonzero ratios of H8..H11,
# with Q(e)=Q'(e)=0. Range all collisions without dividing by a possibly zero value.
X=S.symbols('a b c d')
t,k=S.symbols('t k')
Blist=[(0,0,0,0),(1,1,1,1),(2,2,2,2),(2,2,2,3),(2,2,3,4),(2,3,4,5)]
for B in Blist:
 A=[(0,1,*X)[i] for i in B]+[1];V=[x for x in X if x in A]
 q=[0]*5+[1]
 for i in reversed(range(5)):q[i]=S.Poly(-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,6)),t,*V,modulus=19).as_expr()
 Q=S.Poly(-sum(q)*t**11+sum(v*t**i for i,v in enumerate(q)),t,*V,modulus=19)
 P,r=Q.div(S.Poly(t-1,t,*V,modulus=19));assert r.is_zero
 F=[P.as_expr().subs(t,1)]
 P,r=P.div(S.Poly(t-1,t,*V,modulus=19))
 for u in V:
  P,r=P.div(S.Poly(t-u,t,*V,modulus=19));F.append(r.as_expr())
 if A[0]==0:F += [q[1]]
 print('start',B,[S.Poly(f,t,*V,modulus=19).total_degree() if f else None for f in F],flush=True)
 if V:
  G=S.groebner(F,*V,order='grevlex',modulus=19)
  print('done',B,[p.total_degree() for p in G.polys],flush=True)
 else:print('done',B,[int(f)%19 for f in F],flush=True)
