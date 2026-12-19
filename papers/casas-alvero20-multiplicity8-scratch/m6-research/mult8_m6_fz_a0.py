from math import comb
import sympy as S
from pathlib import Path
c,z,t=S.symbols('c z t');p=19
def form(E,C,U):
 q=[0,0,0,U,4*E*E,0,1]
 q[2]=S.Poly(-sum(comb(8+j,10)*q[j]*C**(j-2) for j in range(3,7)),c,z,modulus=p).as_expr()
 Q=S.Poly(-sum(q)*t**11+sum(v*t**j for j,v in enumerate(q)),t,c,z,modulus=p)
 return Q
Q=form(1,c,z);P=Q.exquo(S.Poly(t*t*(t-1),t,c,z,modulus=p)).as_expr()
G=S.Poly(P.subs(t,c),z);A,B=G.nth(1),G.nth(0)
J=Q.rem(S.Poly(t**3+16*t+13*z,t,c,z,modulus=p))
# t^3=-16t-13z = 3t-13z modulo 19 when q4=4.
U,V,W=[S.Poly.from_dict({(m,i):v for (h,i,m),v in J.terms() if h==k},(z,c),modulus=p) for k in (2,1,0)]
Z=S.Poly(z,z,c,modulus=p);D=W+3*U
N=Z*(W*(D*D-V*(3*V-13*Z*U))+13*Z*U*(V*D-U*(3*V-13*Z*U))-13*Z*V*(V*V-U*D))
M=N.degree(z);a=S.Poly(A,c,modulus=p);d=S.Poly(-B,c,modulus=p)
X=[S.Poly(1,c,modulus=p)];Y=X[:]
for i in range(M):X.append(X[-1]*a);Y.append(Y[-1]*d)
R=S.Poly(0,c,modulus=p)
for j in range(M+1):R+=S.Poly.from_dict({(i,):v for (m,i),v in N.terms() if m==j},c,modulus=p)*X[M-j]*Y[j]
Path('mult8-m6-fz-a0-e1-data').write_text(str([A,B,R.as_expr(),N.as_expr()]))
Q=form(0,c,-3)
P=Q.exquo(S.Poly(t*t*(t-1),t,c,z,modulus=p)).as_expr()
Path('mult8-m6-fz-a0-d1-data').write_text(str(S.Poly(P.subs(t,c),c,modulus=p).as_expr()))
print('e1',R.degree(),[(f.degree(),m) for f,m in R.factor_list()[1]],flush=True)
print('e1 c0/c1',[(i,S.factor_list(N.as_expr().subs(c,i),modulus=p)) for i in [0,1]],flush=True)
print('d1',S.factor_list(P.subs(t,c),modulus=p),flush=True)
