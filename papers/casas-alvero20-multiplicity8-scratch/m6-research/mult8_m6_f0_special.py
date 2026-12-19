import sympy as S
from pathlib import Path
from math import comb
from itertools import product
import sys
x,t,z=S.symbols('x t z');p=19
for g in map(int,sys.argv[1:]):
 for B,C in product(range(4),repeat=2):
  b,c=[(0,1,g,x)[j] for j in (B,C)]
  q=[0]*3+[z,4,0,1];A=[0,b,c,0,0,0]
  for i in (2,1):q[i]=S.Poly(-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,7)),x,z,modulus=p).as_expr()
  l=-sum(w*(pow(g,j,p)-1) for j,w in enumerate(q) if j)*pow((pow(g,11,p)-1)%p,-1,p);q[0]=-l-sum(q)
  Q=S.Poly(l*t**11+sum(v*t**j for j,v in enumerate(q)),t,x,z,modulus=p)
  P=Q.exquo(S.Poly((t-1)*(t-g),t,x,z,modulus=p)).as_expr()
  L=S.Poly(t**3-3*t+13*z,t,x,z,modulus=p)
  J=Q.rem(L)
  U,V,W=[S.Poly.from_dict({(m,i):v for (h,i,m),v in J.terms() if h==k},(z,x),modulus=p) for k in (2,1,0)]
  Z=S.Poly(z,z,x,modulus=p);D=W+3*U
  N=Z*(W*(D*D-V*(3*V-13*Z*U))+13*Z*U*(V*D-U*(3*V-13*Z*U))-13*Z*V*(V*V-U*D))
  if x in (b,c):
   H=S.Poly(P.subs(t,x),z);A0,B0=H.nth(1),H.nth(0)
   M=N.degree(z);a=S.Poly(A0,x,modulus=p);d=S.Poly(-B0,x,modulus=p)
   aa=[S.Poly(1,x,modulus=p)];bb=aa[:]
   for j in range(M):aa.append(aa[-1]*a);bb.append(bb[-1]*d)
   l=[S.Poly.from_dict({(i,):v for (m,i),v in N.terms() if m==j},x,modulus=p) for j in range(M+1)]
   T=sum((v*aa[M-j]*bb[j] for j,v in enumerate(l)),S.Poly(0,x,modulus=p))
  else:A0=B0=0;T=S.Poly(N.as_expr(),z,modulus=p)
  print(g,B,C,T.degree(),[(f.degree(),m) for f,m in T.factor_list()[1]],flush=True)
  Path(f'mult8-m6-f0-{g}-special{B}{C}.txt').write_text(str([A0,B0,T.as_expr(),N.as_expr()]))
