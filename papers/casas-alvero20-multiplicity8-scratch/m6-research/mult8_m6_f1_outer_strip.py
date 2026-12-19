from pathlib import Path
from itertools import combinations
import sympy as S
import sys
b,c,d,e=S.symbols('b c d e');V=(b,c,e,d)
k=int(sys.argv[1]);g=1+k*(e-1)
L,X,Y,*P=S.sympify(Path(f'mult8-m6-f1-outer-{k}.txt').read_text())
cut=[b,c,d,e,g]+[x-y for x,y in combinations((1,b,c,d,e,g),2)]+[L]
O=[]
for i,f in enumerate(P):
 q=S.Poly(f,*V,modulus=19);r=[]
 for g in cut:
  s=S.Poly(g,*V,modulus=19)
  while not s.is_zero:
   z,h=q.div(s)
   if not h.is_zero:break
   q=z;r.append(s.as_expr())
 O.append(q.as_expr())
 print(i,r,q.total_degree(),len(q.terms()),flush=True)
Path(f'mult8-m6-f1-outer-{k}-stripped.in').write_text('\n'.join(str(w).replace('**','^') for w in O)+'\n')
