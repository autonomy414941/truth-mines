import sympy as S
from math import comb
import sys
for m in map(int,sys.argv[1:]):
 R=S.symbols(f'x:{m}');t=S.symbols('t')
 for j in range(m):
  A=[0]*j+[1]+list(R[j+1:]);g=[0]*m+[1]
  for i in reversed(range(m)):
   g[i]=S.expand(-sum(comb(8+h,8+i)*g[h]*A[i]**(h-i) for h in range(i+1,m+1)))
  Q=sum(v*t**k for k,v in enumerate(g));E=[Q.subs(t,a)*a for a in A if a!=0]
  if j:E.append(g[1])
  b=S.groebner(E,*[v for v in A if v not in (0,1)],modulus=19) if j+1<m else None
  if b is None:print(m,j,[int(v)%19 for v in E],flush=True);continue
  print(m,j,[(p.total_degree(),len(p.terms())) for p in b.polys],flush=True)
  if max(p.total_degree() for p in b.polys)<18:print(list(b),flush=True)
  open(f'mult8-inner-{m}-{j}.gb','w').write(str(list(b)))
