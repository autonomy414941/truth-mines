import sys
import sympy as S
from pathlib import Path
g=int(sys.argv[1]);b,c=S.symbols('b c')
A,B,E,F,R,*_=S.sympify(Path(f'mult8-m6-f0-{g}-raw-data').read_text())
M,mb,mc,*P=map(int,Path(f'mult8-m6-f0-{g}-raw.in').read_text().split())
def rectangles(P):
 i=0
 while i<len(P):
  dc,db=P[i:i+2];i+=2
  yield [S.Poly.from_dict({(j,):P[i+(db+1)*k+j] for j in range(db+1)},b,modulus=19) for k in range(dc+1)]
  i+=(db+1)*(dc+1)
R,_,_,*W=list(rectangles(P));W.reverse()
def coeffs(F):
 P=S.Poly(F,c)
 return [S.Poly(P.nth(i),b,modulus=19) for i in range(P.degree()+1)]
L=[R,coeffs(A),coeffs(B),coeffs(E),coeffs(F)]
for j,l in enumerate(Path(f'mult8-m6-f0-{g}-factors').read_text().splitlines()):
 deg,m,*f=map(int,l.split())
 P=S.Poly.from_dict({(i,):v for i,v in enumerate(f)},b,modulus=19)
 if P in tuple(S.Poly(b-i,b,modulus=19) for i in (0,1,g)):continue
 data=[j,deg,*[len(R)-1 for R in L],M,*f]
 def emit(R):
  for a in R:
   r=a%P;data.extend(int(r.nth(i))%19 for i in range(deg))
 for R in L:emit(R)
 for R in W:data.append(len(R)-1);emit(R)
 print(' '.join(map(str,data)),flush=True)
