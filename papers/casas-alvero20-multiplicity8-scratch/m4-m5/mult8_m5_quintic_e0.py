import sympy as S
from itertools import product
from math import comb
from pathlib import Path
b,c,t=S.symbols('b c t')
for B,C in product(range(4),repeat=2):
 if B==3 or C==3:
  # b,c both independent only in the canonical B=2,C=3 chart.
  if (B,C)!=(2,3):continue
 elif B==2 and C==2:pass
 u,v=[(0,1,b,c)[i] for i in (B,C)]
 V=tuple(dict.fromkeys(j for j in (u,v) if j not in (0,1)))
 for d in ([1,0] if not V and (u,v) in ((1,0),(0,1),(1,1)) or len(V)==1 and 1 in (u,v) else [1]):
  if not d and v!=1 and (u,v)!=(1,0):continue
  z=-2*d
  q=[0]*3+[z,0,1];A=[0,u,v,d,0]
  for i in (2,1):q[i]=S.Poly(-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,6)),t,*V,modulus=19).as_expr()
  q[0]=-sum(q)
  Q=S.Poly(sum(w*t**i for i,w in enumerate(q)),t,*V,modulus=19)
  P=Q.exquo(S.Poly(t-1,t,*V,modulus=19)).as_expr()
  F=[]
  for x in V:
   y,S0=S.Poly(P,t,*V,modulus=19).div(S.Poly(t-x,t,*V,modulus=19));F.append(S0.as_expr());P=y.as_expr()
  if not F:print(d,B,C,'constant',flush=True);continue
  G=S.groebner(F,*V,modulus=19)
  print(d,B,C,[(w.total_degree(),len(w.terms())) for w in G.polys],flush=True)
  Path(f'mult8-m5-quintic-e0-{d}{B}{C}.txt').write_text(str(list(G)))
