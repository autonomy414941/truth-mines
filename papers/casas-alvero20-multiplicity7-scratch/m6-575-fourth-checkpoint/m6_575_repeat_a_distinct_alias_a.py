import sympy as S
from math import comb
x,a,d,c=S.symbols('x a d c')
P=lambda z,v:S.Poly(z,v,modulus=19)
L=lambda j:P(x**j-1-8*j*(x**12-1),x).exquo(P((x-1)**2,x)).as_expr()
M=lambda j:comb(7+j,7)*a**j-1+8*j
q={3:-2*d**3+3*d*d,4:2*d*d-4*d,5:13,6:-1}
A=lambda j:L(j).subs(x,a)
D=A(1)*M(2)-A(2)*M(1)
R=sum(A(j)*v for j,v in q.items());T=sum(M(j)*v for j,v in q.items())
Q={j:v*D for j,v in q.items()};Q[1]=-R*M(2)+T*A(2);Q[2]=-A(1)*T+M(1)*R
E=lambda v:sum(L(j).subs(x,v)*s for j,s in Q.items())
G=lambda k:sum(comb(7+j,7+k)*s*c**(j-k) for j,s in Q.items() if j>=k)
for mode in range(2,4):
 dd,ee=(a,d) if mode==2 else (d,a)
 p3=dd**3-3*dd**2-3*dd*ee**2+6*dd*ee;p4=2*ee**2-4*ee
 q={3:p3,4:p4,5:13,6:-1}
 R=sum(A(j)*v for j,v in q.items());T=sum(M(j)*v for j,v in q.items())
 Q={j:v*D for j,v in q.items()};Q[1]=-R*M(2)+T*A(2);Q[2]=-A(1)*T+M(1)*R
 with open(f"m6-575-repeat-a-distinct-unit-{mode}.log","w") as f:
  for z in (E(d),G(2),(c-1)*E(c),G(1),(c-1)*E(c),D):
   T=S.Poly(z,c,a,d,modulus=19)
   print('terms',len(T.terms()),file=f)
   for (i,j,k),h in T.terms():print(i,j,k,int(h)%19,file=f)
