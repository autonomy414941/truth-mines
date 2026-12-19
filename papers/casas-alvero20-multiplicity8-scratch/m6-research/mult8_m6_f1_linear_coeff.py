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
R=P.exquo(S.Poly((t-1)*(t-e)*(t-g),t,e,c,z,modulus=19))
F=S.Poly(R.as_expr().subs(t,c),z)
A,B=F.nth(1),F.nth(0)
print(k,'Delta',S.factor(Delta),'A-degree',S.Poly(A,e,c,modulus=19).total_degree(),flush=True)
def subt(f):
 P=S.Poly(f,z)
 assert P.degree()<=1
 return S.Poly(A*P.nth(0)-B*P.nth(1),t,e,c,modulus=19).as_expr()
uQ=subt(P.as_expr());Q=[subt(f) for f in qn]
H8=sum(comb(8+j,8)*Q[j]*t**j for j in range(7))
H9=sum(comb(8+j,9)*Q[j]*t**(j-1) for j in range(1,7))
H11=sum(comb(8+j,11)*Q[j]*t**(j-3) for j in range(3,7))
Out=[uQ,H8,H9,H11,Q[0],Q[1],Q[3],A,Delta,c,c-1,c-e,c-g,e,e-1,g]
Out=[S.Poly(w,t,e,c,modulus=19).as_expr() for w in Out]
Path(f'mult8-m6-f1-coeff-{k}.in').write_text('\n'.join(str(w).replace('**','^') for w in Out)+'\n')
Path(f'mult8-m6-f1-coeff-{k}-data').write_text(str([A,B,Delta,lam,q1,q0]))
print([(S.Poly(z,t,e,c,modulus=19).total_degree(),len(S.Poly(z,t,e,c,modulus=19).terms())) for z in Out[:9]],flush=True)
