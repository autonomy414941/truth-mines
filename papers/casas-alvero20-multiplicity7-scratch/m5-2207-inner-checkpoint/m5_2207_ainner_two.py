import sympy as S
from itertools import combinations
from math import comb
x,y=S.symbols('x y')
for i,j in combinations(range(1,5),2):
 V=[0]+[1 if k==i else y if k==j else 0 for k in range(1,5)]
 q=[0]*5+[15]
 for k in range(4,0,-1):
  for l in range(k+1,6):q[k]-=comb(7+l,7+k)*q[l]*V[k]**(l-k)
 K=-sum(q[1:])
 Q=K*x**12+sum(q[k]*x**k for k in range(6))
 Y=S.gcd(S.Poly(Q.subs(x,y),y,modulus=19),S.Poly(q[1],y,modulus=19))
 fac=S.factor_list(Y)[1];print('MODE',i,j,Y.degree(),[(u.degree(),m) for u,m in fac],flush=True)
 for g,m in fac:print('FACTOR',g.degree(),*(int(g.nth(k))%19 for k in range(1+g.degree())),flush=True)
