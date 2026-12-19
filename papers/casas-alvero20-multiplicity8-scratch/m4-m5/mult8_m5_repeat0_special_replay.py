import sympy as S
from pathlib import Path
from itertools import product
from math import comb
u,c,z=S.symbols('u c z')
def write(label,f,b,c,q):
 V=f.gens[0];d=f.degree()
 return print(' '.join(map(str,[label,d,b,c,*[int(f.nth(i))%19 for i in range(d+1)],*[int(q.nth(i))%19 for i in range(d)]])),flush=True)
def lifts(b,c,A,B,E,F,R,inner=False):
 for j,(f,m) in enumerate(S.Poly(R,u,modulus=19).factor_list()[1]):
  if f in [S.Poly(u,u,modulus=19),S.Poly(u-1,u,modulus=19)]:continue
  a0,b0,e0,f0=[S.Poly(p,u,modulus=19)%f for p in (A,B,E,F)]
  if a0.is_zero:
   if not b0.is_zero:continue
   a0,b0=e0,f0
  if a0.is_zero:
   if b0.is_zero:print('special denominator',b,c,j,f.as_expr(),flush=True,file=__import__('sys').stderr)
   continue
  q=(-b0*S.invert(a0,f))%f
  write(f'{"I" if inner else "O"}{b}{c}:{j}',f,b,c,q)
for b,c in product(range(3),repeat=2):
 if max(b,c)<2:
  A,B={ (0,0):(-6,-5),(0,1):(-7,7),(1,0):(-7,1),(1,1):(-6,8)}[b,c]
  q=S.Poly((-B*pow(A,-1,19))%19,u,modulus=19)
  write(f'O{b}{c}:0',S.Poly(u,u,modulus=19),b,c,q)
 else:
  A,B,E,F,R=S.sympify(Path(f'mult8-m5-repeat0-outer-special{b}{c}.txt').read_text())
  lifts(b,c,A,B,E,F,R)
A,B,E,F,R=S.sympify(Path('mult8-m5-repeat0-inner-data').read_text())
A,B,E,F,R=[r.subs(S.Symbol('c'),u) for r in (A,B,E,F,R)]
lifts(1,2,A,B,E,F,R,True)
for c in [0,1]:
 a=S.Poly(A.subs(u,c),z,modulus=19) if False else int(A.subs(u,c))%19
 b=int(B.subs(u,c))%19
 if not a:print('inner constant special',c,b,file=__import__('sys').stderr);continue
 q=S.Poly((-b*pow(a,-1,19))%19,u,modulus=19)
 write(f'I1{c}:0',S.Poly(u,u,modulus=19),1,c,q)
