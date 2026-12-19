import sympy as S
from math import comb
x,c,e,d=S.symbols('x c e d')
P=lambda z,v:S.Poly(z,v,modulus=19)
p=P(e**2-2*e-12,e)
assert p.is_irreducible
a=10;L=lambda j:P(x**j-1-8*j*(x**12-1),x).exquo(P((x-1)**2,x)).as_expr()
M=lambda j:(comb(7+j,7)*a**j-1+8*j)%19
v=pow(M(1),-1,19)
q={3:d**3-3*d*d-3*d*e*e+6*d*e,4:5,5:13,6:-1}
B=L(2)-v*M(2)*L(1);C=sum((L(j)-v*M(j)*L(1))*w for j,w in q.items())
assert S.gcd(P(B.subs(x,e),e),p).degree()==0
q[2]=-S.invert(P(B.subs(x,e),e),p).as_expr()*C.subs(x,e)
q[1]=-v*sum(M(j)*w for j,w in q.items())
E=lambda u:sum(L(j).subs(x,u)*w for j,w in q.items())
G=lambda k:sum(comb(7+j,7+k)*w*c**(j-k) for j,w in q.items() if j>=k)
for z in ((d-1)*E(d),(c-1)*E(c),G(2),G(1)):
 T=S.Poly(z,e,c,d,modulus=19)
 print('TERMS',len(T.terms()))
 for (i,j,k),h in T.terms():print(i,j,k,int(h)%19)
