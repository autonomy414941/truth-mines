import sympy as S
from itertools import combinations
from math import comb
x,y,z=S.symbols('x y z');F=S.GF(19)
for b in combinations(range(1,5),3):
 i,j,k=b;V=[0]+[dict(zip(b,[1,y,z])).get(l,0) for l in range(1,5)]
 q=[0]*5+[15]
 for l in range(4,0,-1):
  for m in range(l+1,6):q[l]-=comb(7+m,7+l)*q[m]*V[l]**(m-l)
 K=-sum(q[1:]);E=K*x**12+sum(q[l]*x**l for l in range(6))
 eqs=[S.Poly(p,z,domain=F.poly_ring(y)) for p in [E.subs(x,y),E.subs(x,z)]+([q[1]] if i==1 else [])]
 Y=S.Poly(eqs[0].resultant(eqs[1]),y,modulus=19)
 for f in eqs[2:]:
  R=S.Poly(eqs[0].resultant(f),y,modulus=19)
  if not R.is_zero:Y=S.gcd(Y,R)
 if Y.is_zero:print('ZERO',i,j,k,flush=True);continue
 fac=S.factor_list(Y)[1];print('MODE',i,j,k,Y.degree(),[(u.degree(),m) for u,m in fac],flush=True)
 for g,m in fac:print('FACTOR',g.degree(),*(int(g.nth(l))%19 for l in range(1+g.degree())),flush=True)
 for f in eqs:
  T=S.Poly(f.as_expr(),z,y,modulus=19);print('TERMS',len(T.terms()),flush=True)
  for (u,v),m in T.terms():print(u,v,int(m)%19)
