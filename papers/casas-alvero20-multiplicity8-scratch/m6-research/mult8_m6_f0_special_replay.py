import sympy as S
from pathlib import Path
from itertools import product
import sys
x,z=S.symbols('x z')
g=int(sys.argv[1])
for B,C in product(range(4),repeat=2):
 q=Path(f'mult8-m6-f0-{g}-special{B}{C}.txt')
 if not q.exists():continue
 A,B0,N,W=S.sympify(q.read_text())
 V=z if max(B,C)<3 else x
 for j,(f,m) in enumerate(S.Poly(N,V,modulus=19).factor_list()[1]):
  d=f.degree()
  if V==z:Z=S.Poly(z,z,modulus=19)%f;bb=S.Poly((0,1,g)[B],z,modulus=19);cc=S.Poly((0,1,g)[C],z,modulus=19)
  else:
   if f in [S.Poly(x-i,x,modulus=19) for i in (0,1,g)]:continue
   AA=S.Poly(A,x,modulus=19)%f;BB=S.Poly(B0,x,modulus=19)%f
   if AA.is_zero:
    if BB.is_zero:print('special denom',g,B,C,j,f.as_expr(),file=sys.stderr,flush=True)
    continue
   Z=(-BB*S.invert(AA,f))%f
   bb=S.Poly((0,1,g,x)[B],x,modulus=19);cc=S.Poly((0,1,g,x)[C],x,modulus=19)
  print(' '.join(map(str,[f'{B}{C}:{j}',d,*[int(f.nth(i))%19 for i in range(d+1)],*[int(k.nth(i))%19 for k in (bb,cc,Z) for i in range(d)]])),flush=True)
