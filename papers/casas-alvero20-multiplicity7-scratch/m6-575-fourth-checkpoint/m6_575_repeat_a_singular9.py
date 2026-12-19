import sympy as S
from math import comb
x,a,e,d=S.symbols('x a e d')
P=lambda z,v:S.Poly(z,v,modulus=19)
p=P(a**9-9*a**8-5*a**7+a**6+a**5-8*a**4-9*a**3+2*a*a-4*a-7,a)
mod=lambda z:P(z,a).rem(p).as_expr()
iv=lambda z:S.invert(P(z,a),p).as_expr()
L=lambda j:P(x**j-1-8*j*(x**12-1),x).exquo(P((x-1)**2,x)).as_expr()
M=lambda j:comb(7+j,7)*a**j-1+8*j
A=lambda j:L(j).subs(x,a)
V=iv(M(1)); R={j:mod(A(j)-A(1)*V*M(j)) for j in range(2,7)}
assert R[2]==0
B=L(2)-mod(V*M(2))*L(1)
q4=2*e**2-4*e;q3=-sum(mod(iv(R[3])*R[j])*qj for j,qj in [(4,q4),(5,13),(6,-1)])
q={3:q3,4:q4,5:13,6:-1}
C=sum((L(j)-mod(V*M(j))*L(1))*q[j] for j in q)
D=B.subs(x,e);N=-C.subs(x,e)
Q={j:v*D for j,v in q.items()};Q[2]=N;Q[1]=-sum(mod(V*M(j))*v for j,v in Q.items())
E=lambda u:sum(L(j).subs(x,u)*v for j,v in Q.items())
G=lambda k:sum(comb(7+j,7+k)*v*d**(j-k) for j,v in Q.items() if j>=k)
for z in (D,N,(d-1)*E(d),d**3-3*d*d-3*d*e*e+6*d*e-q3,G(2),G(1)):
 T=S.Poly(z,a,d,e,modulus=19)
 print('TERMS',len(T.terms()))
 for (i,j,k),h in T.terms():print(i,j,k,int(h)%19)
