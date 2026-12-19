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
 for f,m in S.factor_list(G)[1]: print('factor',f.degree(),*(int(f.nth(j))%19 for j in range(1+f.degree())))
 for p in (U,V,W):
  T=S.Poly(p.as_expr(),z,y,modulus=19);print('terms',len(T.terms()))
  for (j,k),v in T.terms():print(j,k,int(v)%19)
