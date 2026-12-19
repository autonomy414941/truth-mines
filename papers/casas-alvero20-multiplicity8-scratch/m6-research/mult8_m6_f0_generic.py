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
J=Q.rem(L);C=[]
for i in range(3):
 P0=(J*S.Poly(t**i,t,b,c,z,modulus=p)).rem(L)
 C.append([P0.as_poly(t).nth(j) for j in range(3)])
W=S.Poly(z*S.Matrix(C).det(),z,b,c,modulus=p)
M=W.degree(z);a=S.Poly(A0,b,c,modulus=p);d=S.Poly(-B0,b,c,modulus=p)
P1=[S.Poly(1,b,c,modulus=p)];P2=P1[:]
for j in range(M):P1.append(P1[-1]*a);P2.append(P2[-1]*d)
N=S.Poly(0,b,c,modulus=p)
for j in range(M+1):
 x=S.Poly.from_dict({(i,k):v for (m,i,k),v in W.terms() if m==j},(b,c),modulus=p)
 N+=x*P1[M-j]*P2[j]
print(g,'degrees',R.degree(b),R.degree(c),N.degree(b),N.degree(c),'bound',R.degree(b)*N.degree(c)+R.degree(c)*N.degree(b),flush=True)
data=[R.degree(c),R.degree(b),N.degree(c),N.degree(b)]
for P in [R,N]:
 for i in range(P.degree(c)+1):
  for j in range(P.degree(b)+1):data.append(int(P.coeff_monomial(b**j*c**i))%p)
Path(f'mult8-m6-f0-{g}.in').write_text(' '.join(map(str,data))+'\n')
Path(f'mult8-m6-f0-{g}-data').write_text(str([A0,B0,E0,F0,R.as_expr(),*q,l]))
