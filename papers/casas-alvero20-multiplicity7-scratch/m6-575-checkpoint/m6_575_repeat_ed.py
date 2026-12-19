import sympy as S
from math import comb
b,c,x=S.symbols('b c x');F=S.GF(19)
q=[0]*6+[-1]
for j in range(5,2,-1):q[j]=-sum(comb(7+k,7+j)*q[k] for k in range(j+1,7))
for j,z in ((2,c),(1,b)):
 q[j]=-sum((comb(7+k,7+j)%19)*q[k]*z**(k-j) for k in range(j+1,7))
K=-pow(12,-1,19)*sum(k*q[k] for k in range(1,7));q[0]=-K-sum(q)
Q=lambda z:K*z**12+sum(q[k]*z**k for k in range(7))
s=S.div(Q(x),(x-1)**2,x);assert all(int(k)%19==0 for k in S.Poly(s[1],x,b,c).coeffs())
E=S.Poly(b*(b-1)*s[0].subs(x,b),b,domain=F.poly_ring(c))
P=S.Poly(s[0].subs(x,c),b,domain=F.poly_ring(c))
R=S.Poly(E.resultant(P),c,modulus=19)
print('projection',R.degree(),[(g.degree(),m) for g,m in S.factor_list(R)[1]])
for g,m in S.factor_list(R)[1]: print('factor',g.degree(),*(int(g.nth(j))%19 for j in range(g.degree()+1)))
for G in [E.as_expr(),P.as_expr()]:
 T=S.Poly(G,b,c,modulus=19)
 print('terms',len(T.terms()))
 for (i,j),v in T.terms():print(i,j,int(v)%19)
