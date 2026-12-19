import sympy as S
from math import comb
from pathlib import Path
t,e,c,z=S.symbols('t e c z');q=[0,0,0,z,11*e+4*e*e,5,1]
q[2]=S.Poly(-sum(comb(8+j,10)*q[j]*c**(j-2) for j in range(3,7)),e,c,z,modulus=19).as_expr()
q[1]=-sum(q[j]*sum(e**i for i in range(j)) for j in range(2,7));q[0]=-sum(q)
Q=S.Poly(sum(v*t**i for i,v in enumerate(q)),t,e,c,z,modulus=19)
P=Q.exquo(S.Poly((t-1)*(t-e),t,e,c,z,modulus=19));W=S.Poly(P.as_expr().subs(t,c),z)
A,B=W.nth(1),W.nth(0)
def sub(P):
 Q=S.Poly(P,z);return S.Poly(A*Q.nth(0)-B*Q.nth(1),t,e,c,modulus=19).as_expr()
u=sub(Q.as_expr());v=[sub(p) for p in q]
H8=sum(comb(8+i,8)*v[i]*t**i for i in range(7))
H9=sum(comb(8+i,9)*v[i]*t**(i-1) for i in range(1,7))
H11=sum(comb(8+i,11)*v[i]*t**(i-3) for i in range(3,7))
O=[u,H8,H9,H11,v[0],v[1],v[3],A,1,c,c-1,c-e,1,e,e-1,1]
L=[S.Poly(x,t,e,c,modulus=19).as_expr() for x in O]
Path('mult8-m6-sextic-coeff.in').write_text('\n'.join(str(x).replace('**','^') for x in L)+'\n')
print([(S.Poly(z,t,e,c,modulus=19).total_degree(),len(S.Poly(z,t,e,c,modulus=19).terms())) for z in L[:9]],flush=True)
