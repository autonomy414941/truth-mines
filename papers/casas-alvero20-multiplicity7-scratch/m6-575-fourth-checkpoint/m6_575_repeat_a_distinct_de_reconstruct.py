import sympy as S
F=S.GF(19)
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
for a0 in (15,16):
 def at(z):return z.subs(a,a0)
 assert P(at(D),d).degree()==0 and not P(at(D),d).is_zero
 Qr=S.Poly(at((c-1)*E(c)),c,domain=F.poly_ring(d))
 V=P(at(E(d)),d)
 for k in (1,2):
  R=Qr.resultant(S.Poly(at(G(k)),c,domain=F.poly_ring(d)))
  V=S.gcd(V,P(R,d))
 print(a0,V.degree(),S.factor_list(V),flush=True)
