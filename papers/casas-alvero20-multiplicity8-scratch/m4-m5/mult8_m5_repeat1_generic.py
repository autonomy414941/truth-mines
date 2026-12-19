from pathlib import Path
from math import comb
import sympy as S
b,c,z,t=S.symbols('b c z t');p=19
q=[0]*3+[z,6,1];A=[0,b,c,0,1]
for i in (2,1):
 q[i]=S.Poly(-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,6)),b,c,z,modulus=p).as_expr()
l=-7*sum(j*q[j] for j in range(1,6));q[0]=-l-sum(q)
Q=S.Poly(l*t**11+sum(v*t**i for i,v in enumerate(q)),t,b,c,z,modulus=p)
P=Q.exquo(S.Poly((t-1)**2,t,b,c,z,modulus=p)).as_expr()
F=S.Poly(P.subs(t,b),z).all_coeffs()
G0=S.Poly(P-P.subs(t,b),t,b,c,z,modulus=p).exquo(S.Poly(t-b,t,b,c,z,modulus=p)).as_expr()
G=S.Poly(G0.subs(t,c),z).all_coeffs()
A0,B0=F;E0,F0=G
R=S.Poly(A0*F0-B0*E0,b,c,modulus=p)
J=Q.rem(S.Poly(t*t-2*t+10*z,t,b,c,z,modulus=p))
u,v=S.Poly(J.as_expr(),t).all_coeffs()
# Extra factor z is exactly the separate possibility d=0, where no E(d)=0 is required.
W=S.Poly(z*(v*v+2*u*v+10*z*u*u),z,b,c,modulus=p)
M=W.degree(z);a=S.Poly(A0,b,c,modulus=p);d=S.Poly(-B0,b,c,modulus=p)
P1=[S.Poly(1,b,c,modulus=p)];P2=P1[:]
for j in range(M):P1.append(P1[-1]*a);P2.append(P2[-1]*d)
N=S.Poly(0,b,c,modulus=p)
for j in range(M+1):
 x=S.Poly.from_dict({(i,k):v for (m,i,k),v in W.terms() if m==j},(b,c),modulus=p)
 N+=x*P1[M-j]*P2[j]
print('degrees',R.degree(b),R.degree(c),N.degree(b),N.degree(c),'bound',R.degree(b)*N.degree(c)+R.degree(c)*N.degree(b),flush=True)
zval=[R.degree(c),R.degree(b),N.degree(c),N.degree(b)]
for P in [R,N]:
 for i in range(P.degree(c)+1):
  for j in range(P.degree(b)+1):zval.append(int(P.coeff_monomial(b**j*c**i))%p)
Path('mult8-m5-repeat1-generic.in').write_text(' '.join(map(str,zval))+'\n')
Path('mult8-m5-repeat1-generic-data').write_text(str([A0,B0,E0,F0,R.as_expr(),*q,l,u,v]))
