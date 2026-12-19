import sympy as S
from pathlib import Path
from itertools import product
u,z=S.symbols('u z')
for B,C in product(range(3),repeat=2):
 A,B0,N,W=S.sympify(Path(f'mult8-m5-quintic-e1-special{B}{C}.txt').read_text())
 V=z if max(B,C)<2 else u
 for j,(f,m) in enumerate(S.Poly(N,V,modulus=19).factor_list()[1]):
  d=f.degree()
  if V==z:Q=S.Poly(z,z,modulus=19)%f
  else:
   if f in [S.Poly(u,u,modulus=19),S.Poly(u-1,u,modulus=19)]:continue
   A0=S.Poly(A,u,modulus=19)%f;C0=S.Poly(B0,u,modulus=19)%f
   if A0.is_zero:
    if C0.is_zero:print('special denominator',B,C,j, f.as_expr(),flush=True, file=__import__('sys').stderr)
    continue
   Q=(-C0*S.invert(A0,f))%f
  print(' '.join(map(str,[f'{B}{C}:{j}',d,B,C,*[int(f.nth(i))%19 for i in range(d+1)],*[int(Q.nth(i))%19 for i in range(d)]])),flush=True)
