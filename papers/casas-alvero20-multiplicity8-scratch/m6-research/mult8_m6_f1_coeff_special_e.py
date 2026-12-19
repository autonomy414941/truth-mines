import sympy as S
from math import comb
from pathlib import Path
import sys
t,x,z,l,e,c=S.symbols('t x z l e c')
k=int(sys.argv[1])
for E in [0,(1-pow(k,-1,19))%19] if k else [0,1]:
 g=(1+k*(E-1))%19 if k else 1
 h=(E or g) if k else 1
 assert not k or h not in (0,1)
 for j,C in enumerate([x,0,1]+([h] if h!=1 else [])):
  q=[0,0,0,z,11*E+4*E*E,5,1]
  q[2]=S.Poly(-sum(comb(8+i,10)*q[i]*C**(i-2) for i in range(3,7)),x,z,modulus=19).as_expr()
  L=sum(t**i for i in range(11))
  N=sum(q[i]*sum(t**j for j in range(i)) for i in range(2,7))
  if C==x:
   den=S.Poly(L.subs(t,x)-L.subs(t,h),x,modulus=19)
   num=S.Poly(N.subs(t,h)-N.subs(t,x),x,z,modulus=19)
   # x=h is a separate chart (or x=1 when h=1).
   phi=S.Poly(x-h,x,modulus=19);A=den.exquo(phi).as_expr()
   B=num.exquo(S.Poly(x-h,x,z,modulus=19)).as_expr()
  else:A=1;B=l
  q=list(map(lambda u:A*u,q))
  q[1]=-A*N.subs(t,h)-B*L.subs(t,h)
  q[0]=-B-sum(q)
  P=B*t**11+sum(w*t**i for i,w in enumerate(q))
  H=[sum(comb(8+i,j0)*q[i]*t**(i-j0+8) for i in range(j0-8,7)) for j0 in (8,9,11)]
  out=[P,*H,q[0],q[1],q[3],A,1,x,x-1,x-h,1,1,1,1] if C==x else [P,*H,q[0],q[1],q[3],1,1]+[1]*7
  O=[S.Poly(S.sympify(w).subs(({x:e,z:c}) if C==x else ({l:e,z:c})),t,e,c,modulus=19).as_expr() for w in out]
  Path(f'mult8-m6-f1-coeff-{k}-es{E}-{j}.in').write_text('\n'.join(str(w).replace('**','^') for w in O)+'\n')
