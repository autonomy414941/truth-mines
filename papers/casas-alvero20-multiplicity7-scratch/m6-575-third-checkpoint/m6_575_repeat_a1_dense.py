import sympy as S
from math import comb
x,d,e,c=S.symbols('x d e c')
P=lambda z:S.Poly(z,x,modulus=19)
L=lambda j:P(x**j-1-8*j*(x**12-1)).exquo(P((x-1)**2)).as_expr()
M=lambda j:(comb(7+j,7)-1+8*j)%19
q={3:d**3-3*d**2-3*d*e**2+6*d*e,4:2*e**2-4*e,5:13,6:-1}
B=S.expand(L(2)-14*M(2)*L(1))
C=sum((L(j)-14*M(j)*L(1))*q[j] for j in q)
ev=lambda w,t:w.subs(x,t)
Dp=ev(B,d);Np=-ev(C,d)
v=S.expand(-sum(comb(7+j,9)*q[j]*c**(j-2) for j in q))
f=[ev(B,e)*Np+ev(C,e)*Dp, v*Dp-Np,c*(c-1)*(ev(B,c)*Np+ev(C,c)*Dp)]
for z in f:
 T=S.Poly(z,c,d,e,modulus=19)
 print('terms',len(T.terms()))
 for (i,j,k),h in T.terms():print(i,j,k,int(h)%19)
