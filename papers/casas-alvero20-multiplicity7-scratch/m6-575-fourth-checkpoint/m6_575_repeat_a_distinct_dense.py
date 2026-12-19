import sympy as S
from math import comb
x,a,d,c,e=S.symbols('x a d c e')
P=lambda z,v:S.Poly(z,v,modulus=19)
L=lambda j:P(x**j-1-8*j*(x**12-1),x).exquo(P((x-1)**2,x)).as_expr()
M=lambda j:comb(7+j,7)*a**j-1+8*j
q={3:d**3-3*d*d-3*d*e*e+6*d*e,4:2*e*e-4*e,5:13,6:-1}
A=lambda j:L(j).subs(x,a)
D=A(1)*M(2)-A(2)*M(1)
R=sum(A(j)*v for j,v in q.items());T=sum(M(j)*v for j,v in q.items())
Q={j:v*D for j,v in q.items()};Q[1]=-R*M(2)+T*A(2);Q[2]=-A(1)*T+M(1)*R
E=lambda v:sum(L(j).subs(x,v)*s for j,s in Q.items())
G=lambda k:sum(comb(7+j,7+k)*s*c**(j-k) for j,s in Q.items() if j>=k)
for z in (E(d),E(e),G(2),(c-1)*E(c),G(1),(c-1)*E(c),D):
 T=S.Poly(z,c,a,d,e,modulus=19)
 print('terms',len(T.terms()))
 for (i,j,k,m),h in T.terms():print(i,j,k,m,int(h)%19)
