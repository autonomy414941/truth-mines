import sympy as S
from pathlib import Path
import sys
b,c,z,x=S.symbols('b c z x');g=int(sys.argv[1])
A,B,E,F,R,*rest=S.sympify(Path(f'mult8-m6-f0-{g}-raw-data').read_text());W=rest[-1]
def out(label,bb,cc,P):
 for k,(f,m) in enumerate(P.factor_list()[1]):
  d=f.degree();Z=S.Poly(z,z,modulus=19)%f
  print(' '.join(map(str,[f'{label}:{k}',d,*[int(f.nth(i))%19 for i in range(d+1)],bb,*([0]*(d-1)),cc,*([0]*(d-1)),*[int(Z.nth(i))%19 for i in range(d)]])),flush=True)
for bb,cc in ({6:[(5,10),(10,17)],13:[(9,2),(8,4),(8,3)]}[g]):
 a,h,e,f=[int(k.subs({b:bb,c:cc}))%19 for k in (A,B,E,F)]
 T=S.Poly(W.subs({b:bb,c:cc}),z,modulus=19)
 for n,dd in ((a,h),(e,f)):
  if n or dd:T=S.gcd(T,S.Poly(n*z+dd,z,modulus=19))
 out(f'R{bb},{cc}',bb,cc,T)
if g==13:
 _,_,_,N=S.sympify(Path('mult8-m6-f0-13-special33.txt').read_text())
 out('S8,8',8,8,S.Poly(N.subs(x,8),z,modulus=19))
