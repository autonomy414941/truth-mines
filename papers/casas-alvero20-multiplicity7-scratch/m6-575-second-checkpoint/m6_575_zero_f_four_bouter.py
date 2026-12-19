import sympy as S
from math import comb
x,y,z=S.symbols('x y z');F=S.GF(19)
for omit in (2,3,4):
 q=[0]*6+[-1];w=[0]*6
 for j,v in zip((k for k in (2,3,4) if k!=omit),(y,z)):w[j]=v
 for i in range(5,1,-1):
  q[i]=-sum((comb(7+k,7+i)%19)*q[k]*w[i]**(k-i) for k in range(i+1,7))
 q[1]=-pow(8,-1,19)*sum((comb(7+k,7)%19)*q[k] for k in range(2,7));K=-sum(q)
 Q=lambda t:K*t**12+sum(q[j]*t**j for j in range(7))
 P,rem=S.div(Q(x),x*(x-1),x);assert all(int(c)%19==0 for c in S.Poly(rem,x,y,z).coeffs())
 U=S.Poly(P.subs(x,y),z,domain=F.poly_ring(y));V=S.Poly(P.subs(x,z),z,domain=F.poly_ring(y))
 R=S.Poly(U.resultant(V),y,modulus=19)
 print('MODE',omit,R.degree(),[(g.degree(),m) for g,m in S.factor_list(R)[1]],flush=True)
 for g,m in S.factor_list(R)[1]:print('FACTOR',2,g.degree(),*(int(g.nth(i))%19 for i in range(1+g.degree())))
 for j,a,b in [(0,y,z),(1,z,y)]:
  A=S.Poly(P.subs(a,1).subs(x,b),b,modulus=19)
  for g,m in S.factor_list(A)[1]:print('FACTOR',j,g.degree(),*(int(g.nth(i))%19 for i in range(1+g.degree())))
 for f in [U.as_expr(),V.as_expr()]:
  P0=S.Poly(f,z,y,modulus=19);print('TERMS',len(P0.terms()))
  for (i,j),q1 in P0.terms():print(i,j,int(q1)%19)
