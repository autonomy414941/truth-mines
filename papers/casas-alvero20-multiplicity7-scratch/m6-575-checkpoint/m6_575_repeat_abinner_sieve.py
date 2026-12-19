import sympy as S
from math import comb
x,d,e=S.symbols('x d e');q=[0]*6+[-1];w=[0,0,0,d,e,1];F=S.GF(19)
for i in range(5,2,-1):
 q[i]=-sum((comb(7+k,7+i)%19)*q[k]*w[i]**(k-i) for k in range(i+1,7))
q[2]=-pow(10,-1,19)*sum((12-j)*q[j] for j in range(3,7));K=-sum(q)
Q=lambda y:K*y**12+sum(q[j]*y**j for j in range(7))
P,rem=S.div(Q(x),x*x*(x-1)**2,x);assert all(int(c)%19==0 for c in S.Poly(rem,x,d,e).coeffs())
U=S.Poly(P.subs(x,d),e,domain=F.poly_ring(d));V=S.Poly(P.subs(x,e),e,domain=F.poly_ring(d))
R=S.Poly(U.resultant(V),d,modulus=19)
J=S.Poly(q[2],e,domain=F.poly_ring(d))
R=S.gcd(R,S.Poly(U.resultant(J),d,modulus=19))
R=S.gcd(R,S.Poly(V.resultant(J),d,modulus=19))
print('d generic',R.degree(),[(g.degree(),m) for g,m in S.factor_list(R)[1]])
for g,m in S.factor_list(R)[1]:print('factor',2,g.degree(),*(int(g.nth(i))%19 for i in range(1+g.degree())))
for j,a,b in [(0,d,e),(1,e,d)]:
 S1=S.gcd(S.Poly(P.subs(a,1).subs(x,b),b,modulus=19),S.Poly(S.sympify(q[2]).subs(a,1),b,modulus=19))
 print('unit',j,S1.degree(),[(g.degree(),m) for g,m in S.factor_list(S1)[1]])
 for g,m in S.factor_list(S1)[1]:print('factor',j,g.degree(),*(int(g.nth(i))%19 for i in range(1+g.degree())))
print("d=e=1 q2",int(S.sympify(q[2]).subs({d:1,e:1}))%19)
for f in [U.as_expr(),V.as_expr(),J.as_expr()]:
 P0=S.Poly(f,e,d,modulus=19);print('terms',len(P0.terms()))
 for (i,j),q1 in P0.terms():print(i,j,int(q1)%19)
