import sympy as S
from math import comb
d,e=S.symbols('d e');F=S.GF(19);P=lambda z:S.Poly(z,e,modulus=19)
q={2:0,3:d**3-3*d**2-3*d*e**2+6*d*e,4:2*e**2-4*e,5:13,6:-1}
q[1]=-14*sum((comb(7+j,7)-1+8*j)*q[j] for j in q)
K=-8*sum(j*v for j,v in q.items())
q0=-K-sum(q.values())
Q=lambda x:K*x**12+sum(v*x**j for j,v in q.items())+q0
A=S.Poly(q0,d,domain=F.poly_ring(e))
U=[]
for t in (d,e):
 v=S.Poly(Q(t),d,domain=F.poly_ring(e));g=P(A.resultant(v)); print(g.degree()); U.append(g)
h=S.gcd(*U)
for z in (e,e-1):
 v=P(z)
 while h.degree()>0 and h.rem(v).is_zero:h=h.exquo(v)
print(h.as_expr(), S.factor_list(h))
for t in (A.as_expr(),Q(d),Q(e)):
 p=S.Poly(t,d,e,modulus=19);print('TERMS',len(p.terms()))
 for (i,j),x in p.terms():print(i,j,int(x)%19)
