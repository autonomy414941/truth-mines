import sympy as S
from pathlib import Path
from itertools import product
b,c,u=S.symbols('b c u')
def out(n,j,f,bb,cc,z):
 d=f.degree()
 v=lambda g:[int((S.Poly(g,u,modulus=19)%f).nth(i))%19 for i in range(d)]
 print(' '.join(map(str,[f'{n}:{j}',d,*[int(f.nth(i))%19 for i in range(d+1)],*v(bb),*v(cc),*v(z)])),flush=True)
for d in (0,1):
 for B,C in product((0,1),repeat=2):
  if d==0 and B!=1 and C!=1:continue
  out(f'{d}{B}{C}',0,S.Poly(u,u,modulus=19),B,C,-2*d)
for p in sorted(Path('.').glob('mult8-m5-quintic-e0-*.txt')):
 n=p.stem.rsplit('-',1)[-1];d,B,C=map(int,n)
 G=S.sympify(p.read_text())
 if len(G)==1:
  for i,(f,m) in enumerate(S.Poly(G[0].subs(b,u),u,modulus=19).factor_list()[1]):
   if f in [S.Poly(u,u,modulus=19),S.Poly(u-1,u,modulus=19)]:continue
   out(n,i,f,(0,1,u)[B],(0,1,u)[C],-2*d)
 else:
  assert n=='123'; assert S.diff(G[0],b)==1 and b not in G[1].free_symbols
  bb=(-G[0]+b).subs(c,u)
  for i,(f,m) in enumerate(S.Poly(G[1].subs(c,u),u,modulus=19).factor_list()[1]):
   if f in [S.Poly(u,u,modulus=19),S.Poly(u-1,u,modulus=19)]:continue
   if bb in (0,1,u):continue
   out(n,i,f,bb,u,-2*d)
