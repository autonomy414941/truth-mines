from pathlib import Path
from math import comb
import sympy as S
import sys
b,c,z,t=S.symbols('b c z t');p=19
g=int(sys.argv[1]);q=[0]*3+[z,4,0,1];A=[0,b,c,0,0,0]
for i in (2,1):
 q[i]=S.Poly(-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,7)),b,c,z,modulus=p).as_expr()
l=-sum(w*(pow(g,i,p)-1) for i,w in enumerate(q) if i)*pow((pow(g,11,p)-1)%p,-1,p)
q[0]=-l-sum(q)
Q=S.Poly(l*t**11+sum(v*t**i for i,v in enumerate(q)),t,b,c,z,modulus=p)
P=Q.exquo(S.Poly((t-1)*(t-g),t,b,c,z,modulus=p)).as_expr()
F=S.Poly(P.subs(t,b),z).all_coeffs()
G0=S.Poly(P-P.subs(t,b),t,b,c,z,modulus=p).exquo(S.Poly(t-b,t,b,c,z,modulus=p)).as_expr()
G=S.Poly(G0.subs(t,c),z).all_coeffs()
A0,B0=F;E0,F0=G
R=S.Poly(A0*F0-B0*E0,b,c,modulus=p)
L=S.Poly(t**3-3*t+13*z,t,b,c,z,modulus=p)

J=Q.rem(L)
U,V,W=[S.Poly.from_dict({(m,i,j):v for (h,i,j,m),v in J.terms() if h==k},(z,b,c),modulus=p) for k in (2,1,0)]
Z=S.Poly(z,z,b,c,modulus=p);D=W+3*U
N=Z*(W*(D*D-V*(3*V-13*Z*U))+13*Z*U*(V*D-U*(3*V-13*Z*U))-13*Z*V*(V*V-U*D))
M=N.degree(z);a=S.Poly(A0,b,c,modulus=p);d=S.Poly(-B0,b,c,modulus=p)
L=[S.Poly.from_dict({(i,k):v for (m,i,k),v in N.terms() if m==j},(b,c),modulus=p) for j in range(M+1)]
deg=lambda x:max(0,max((v.degree(x)+(M-j)*a.degree(x)+j*d.degree(x) for j,v in enumerate(L) if not v.is_zero),default=0))
mb,mc=deg(b),deg(c);bound=R.degree(b)*mc+R.degree(c)*mb
print(g,'raw bound',R.degree(b),R.degree(c),mb,mc,bound,flush=True)
Ps=[R,a,d,*L];data=[M,mb,mc]
for P in Ps:
  db=0 if P.is_zero else P.degree(b);dc=0 if P.is_zero else P.degree(c)
  data.extend([dc,db])
  for i in range(dc+1):
   for j in range(db+1):data.append(int(P.coeff_monomial(b**j*c**i))%p)
Path(f'mult8-m6-f0-{g}-raw.in').write_text(' '.join(map(str,data))+'\n')
Path(f'mult8-m6-f0-{g}-raw-data').write_text(str([A0,B0,E0,F0,R.as_expr(),*q,l,N.as_expr()]))
