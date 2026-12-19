import sympy as S
from itertools import combinations
from math import comb
y,z=S.symbols('y z');F=S.GF(19)
for ijk in combinations(range(5),3):
 i,j,k=ijk;w=[0]*6;w[i]=1;w[j]=y;w[k]=z;q=[0]*6+[-1]
 for n in range(5,-1,-1):q[n]=-sum((comb(7+m,7+n)%19)*q[m]*w[n]**(m-n) for m in range(n+1,7))
 K=-sum(q);Q=lambda v:K*v**12+sum(q[n]*v**n for n in range(7))
 P=lambda p:S.Poly(p,z,domain=F.poly_ring(y)); U,V,W=map(P,[Q(y),Q(z),q[i]])
 R=lambda a,b:S.Poly(a.resultant(b),y,modulus=19)
 G=R(U,V);G=S.gcd(G,R(U,W));G=S.gcd(G,R(V,W))
 print(ijk,G.degree(),[(f.degree(),m) for f,m in S.factor_list(G)[1]],flush=True)
 for u in range(1,19):
  if int(G.eval(u))%19:continue
  pol=lambda f:S.Poly(f.as_expr().subs(y,u),z,modulus=19)
  P0=S.gcd(S.gcd(pol(U),pol(V)),pol(W));kr=S.Poly(z*K.subs(y,u),z,modulus=19)
  while P0.degree()>0:
   g=S.gcd(P0,kr)
   if g.degree()<=0:break
   P0=P0.exquo(g)
  for f,m in S.factor_list(P0)[1]:print('fiber',ijk,u,f.degree(),S.factor_list(f),flush=True)
