from pathlib import Path
from math import comb
import sympy as S
import sys
b,c,e,d,t,l,z=S.symbols('b c e d t l z')
k=int(sys.argv[1]);g=1+k*(e-1)
q=[0]*3+[z,11*e+4*e*e,5,1];A=(0,b,c,0,0,0)
for i in (2,1):q[i]=S.Poly(-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,7)),e,b,c,z,modulus=19).as_expr()
q[0]=-l-sum(q)
Q=S.Poly(l*t**11+sum(v*t**j for j,v in enumerate(q)),t,e,b,c,l,z,modulus=19)
P=Q.exquo(S.Poly(t-1,t,e,b,c,l,z,modulus=19)).as_expr()
def step(P,a):
 E=S.Poly(P.subs(t,a),l,z)
 V=[E.coeff_monomial(x) for x in (l,z,1)]
 Q=S.Poly(P-P.subs(t,a),t,e,b,c,l,z,modulus=19).exquo(S.Poly(t-a,t,e,b,c,l,z,modulus=19))
 return V,Q.as_expr()
(A,B,C),P=step(P,e);(D,E,F),P=step(P,g);L=S.Poly(A*E-B*D,b,c,e,modulus=19)
X=S.Poly(B*F-C*E,b,c,e,modulus=19);Y=S.Poly(D*C-A*F,b,c,e,modulus=19)
(B1,B2,B3),P=step(P,b);(C1,C2,C3),P=step(P,c)
P1=S.Poly(B1*X.as_expr()+B2*Y.as_expr()+B3*L.as_expr(),b,c,e,d,modulus=19)
P2=S.Poly(C1*X.as_expr()+C2*Y.as_expr()+C3*L.as_expr(),b,c,e,d,modulus=19)
P3=S.Poly(L.as_expr()*(d**3-3*d*d+4*q[4]*d)+13*Y.as_expr(),b,c,e,d,modulus=19)
R=P.subs(t,d);T=S.Poly(R,l,z)
P4=S.Poly(T.coeff_monomial(l)*X.as_expr()+T.coeff_monomial(z)*Y.as_expr()+T.coeff_monomial(1)*L.as_expr(),b,c,e,d,modulus=19)
P=[P1,P2,P3,P4]
print('generic nonsingular delta, all b,c,d,e,g,1 distinct',k,[(x.total_degree(),len(x.terms())) for x in P],flush=True)
Path(f'mult8-m6-f1-outer-{k}.txt').write_text(str([y.as_expr() for y in [L,X,Y,*P]]))
if '--solve' in sys.argv:
 G=S.groebner(P,b,c,e,d,order='grevlex',modulus=19)
 print('basis',len(G.polys),[p.total_degree() for p in G.polys],flush=True)
