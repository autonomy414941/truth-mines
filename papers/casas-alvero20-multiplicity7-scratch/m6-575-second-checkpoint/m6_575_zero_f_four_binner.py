import sympy as S
from math import comb
x,d,e=S.symbols('x d e');q=[0]*6+[-1];v=[0,1,0,d,e,0];F=S.GF(19)
for i in range(5,2,-1):
 q[i]=-sum((comb(7+k,7+i)%19)*q[k]*v[i]**(k-i) for k in range(i+1,7))
q[2]=-pow(comb(9,7)%19,-1,19)*sum((comb(7+k,7)%19)*q[k] for k in range(3,7));K=-sum(q)
Q=lambda y:K*y**12+sum(q[j]*y**j for j in range(7))
P,rem=S.div(Q(x),x*x*(x-1),x);assert all(int(c)%19==0 for c in S.Poly(rem,x,d,e).coeffs())
U=S.Poly(P.subs(x,d),e,domain=F.poly_ring(d));V=S.Poly(P.subs(x,e),e,domain=F.poly_ring(d))
R=S.Poly(U.resultant(V),d,modulus=19)
print('d generic',R.degree(),[(g.degree(),m) for g,m in S.factor_list(R)[1]])
for g,m in S.factor_list(R)[1]:print('factor',2,g.degree(),*(int(g.nth(i))%19 for i in range(1+g.degree())))
for j,a,b in [(0,d,e),(1,e,d)]:
 S1=S.Poly(P.subs(a,1).subs(x,b),b,modulus=19)
 print('unit',j,S1.degree(),[(g.degree(),m) for g,m in S.factor_list(S1)[1]])
 for g,m in S.factor_list(S1)[1]:print('factor',j,g.degree(),*(int(g.nth(i))%19 for i in range(1+g.degree())))
for f in [U.as_expr(),V.as_expr()]:
 P0=S.Poly(f,e,d,modulus=19);print('terms',len(P0.terms()))
 for (i,j),q1 in P0.terms():print(i,j,int(q1)%19)
