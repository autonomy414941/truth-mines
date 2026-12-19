import sympy as S
from itertools import combinations
from math import comb
x,y=S.symbols('x y')
for i,j in combinations(range(5),2):
 w=[0]*6;w[i]=1;w[j]=y;q=[0]*6+[-1]
 for k in range(5,-1,-1):q[k]=-sum((comb(7+m,7+k)%19)*q[m]*w[k]**(m-k) for m in range(k+1,7))
 K=-sum(q);Q=lambda z:K*z**12+sum(q[k]*z**k for k in range(7))
 P=lambda p:S.Poly(p,y,modulus=19);G=S.gcd(P(Q(y)),P(q[0]));G=S.gcd(G,P(q[1])) if i else G
 if i in (2,3):G=S.gcd(G,P(q[i]))
 while G.degree()>0:
  h=S.gcd(G,P(y*K))
  if h.degree()<=0:break
  G=G.exquo(h)
 print(i,j,'candidates',[(g.degree(),m) for g,m in S.factor_list(G)[1]],flush=True)
 for g,m in S.factor_list(G)[1]:print('factor',g.degree(),*(int(g.nth(l))%19 for l in range(1+g.degree())),flush=True)
