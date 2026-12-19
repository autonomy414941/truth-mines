import sympy as S
from pathlib import Path
import subprocess
b,c,d,t=S.symbols('b c d t')
A,B,E,F,R,*rest=S.sympify(Path('mult8-m5-quintic-e1-generic-data').read_text())
d1,n1,d2,n2,*P=map(int,Path('mult8-m5-quintic-e1-generic.in').read_text().split())
def rect(d,n,pos):return [S.Poly.from_dict({(j,):P[pos+(n+1)*i+j] for j in range(n+1)},b,modulus=19) for i in range(d+1)]
def coeffs(F):
 P=S.Poly(F,c)
 return [S.Poly(P.nth(i),b,modulus=19) for i in range(P.degree()+1)]
W=[rect(d1,n1,0),rect(d2,n2,(d1+1)*(n1+1)),coeffs(A),coeffs(B),coeffs(E),coeffs(F)]
for j,l in enumerate(Path('mult8-m5-quintic-e1-generic-factors').read_text().splitlines()):
 deg,m,*f=map(int,l.split())
 P=S.Poly.from_dict({(i,):v for i,v in enumerate(f)},b,modulus=19)
 if P in (S.Poly(b,b,modulus=19),S.Poly(b-1,b,modulus=19)):continue
 data=[j,deg,*[len(L)-1 for L in W],*f]
 for L in W:
  for a in L:
   r=a%P;data.extend(int(r.nth(i))%19 for i in range(deg))
 print(' '.join(map(str,data)),flush=True)
