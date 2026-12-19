import sympy as S
from math import comb
from pathlib import Path
import sys
e,c,z,t=S.symbols('e c z t')
k=int(sys.argv[1]);g=1+k*(e-1) if k else 1
u,v=(e,g) if k else (1,e)
q=[0,0,0,z,11*e+4*e*e,5,1]
q[2]=S.Poly(-sum(comb(8+j,10)*q[j]*c**(j-2) for j in range(3,7)),e,c,z,modulus=19).as_expr()
L=sum(t**j for j in range(11))
N=sum(q[j]*sum(t**i for i in range(j)) for j in range(2,7))
def dd(P):
 return S.Poly(P-P.subs(t,u),t,e,c,z,modulus=19).exquo(S.Poly(t-u,t,e,c,z,modulus=19)).as_expr().subs(t,v)
Delta=S.Poly(dd(L),e,modulus=19).as_expr()
lam=-dd(N)
q1=-N.subs(t,u)*Delta-lam*L.subs(t,u)
q0=-lam-q1-Delta*sum(q)
qn=[q0,q1,*[Delta*w for w in q[2:]]]
P=S.Poly(lam*t**11+sum(t**i*y for i,y in enumerate(qn)),t,e,c,z,modulus=19)

for j,C in enumerate([0,1,e,g] if k else [0,1,e]):
 Xq=[P.as_expr(),sum(comb(8+i,8)*v*t**i for i,v in enumerate(qn)),sum(comb(8+i,9)*qn[i]*t**(i-1) for i in range(1,7)),sum(comb(8+i,11)*qn[i]*t**(i-3) for i in range(3,7)),qn[0],qn[1],qn[3]]
 O=[S.Poly(p.subs(c,C).subs(z,c),t,e,c,modulus=19).as_expr() for p in Xq]+[1,Delta,1,1,1,1,e,e-1,g]
 Path(f'mult8-m6-f1-coeff-{k}-cs{j}.in').write_text('\n'.join(str(w).replace('**','^') for w in O)+'\n')
