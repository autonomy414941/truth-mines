import sympy as S
from itertools import combinations
from math import comb
x,y,z=S.symbols('x y z');F=S.GF(19)
for i,j in combinations(range(1,5),2):
 V=[1]+[y if k==i else z if k==j else 0 for k in range(1,5)]
 q=[0]*5+[15]
 for k in range(4,0,-1):
  for l in range(k+1,6):q[k]-=comb(7+l,7+k)*q[l]*V[k]**(l-k)
 K=S.expand(sum((comb(7+k,7)-1)*q[k] for k in range(1,6)))
 q[0]=-K-sum(q[1:])
 Q=K*x**12+sum(q[k]*x**k for k in range(6))
 P=S.Poly(Q.subs(x,y),z,domain=F.poly_ring(y));R=S.Poly(Q.subs(x,z),z,domain=F.poly_ring(y))
 Y=S.Poly(P.resultant(R),y,modulus=19)
 if Y.is_zero:
  print('ZERO',i,j,flush=True);continue
 fac=S.factor_list(Y)[1];print('MODE',i,j,Y.degree(),[(u.degree(),m) for u,m in fac],flush=True)
 for g,m in fac:print('FACTOR',g.degree(),*(int(g.nth(k))%19 for k in range(1+g.degree())),flush=True)
 for f in [P.as_expr(),R.as_expr()]:
  T=S.Poly(f,z,y,modulus=19);print('TERMS',len(T.terms()),flush=True)
  for (u,v),k in T.terms():print(u,v,int(k)%19)
