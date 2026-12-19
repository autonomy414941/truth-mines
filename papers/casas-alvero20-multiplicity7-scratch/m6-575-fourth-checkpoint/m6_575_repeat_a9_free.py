import sympy as S
from math import comb
t,x=S.symbols('t x');F=S.GF(19)
a=9;d=1;e=9;q4=2*e*e-4*e;q3=-pow(10,-1,19)*(11*q4+14*13)
q={2:t,3:q3,4:q4,5:13,6:-1}
M=lambda j:(comb(7+j,7)*a**j-1+8*j)%19
q[1]=-pow(M(1),-1,19)*sum(M(j)*v for j,v in q.items())
K=-8*sum(j*v for j,v in q.items())
q0=-K-sum(q.values());Q=K*x**12+sum(v*x**j for j,v in q.items())+q0
G=[]
for k in (1,2):
 H=sum(comb(7+j,7+k)*v*x**(j-k) for j,v in q.items() if j>=k)
 R=S.Poly(Q,x,domain=F.poly_ring(t)).resultant(S.Poly(H,x,domain=F.poly_ring(t)))
 G.append(S.Poly(R,t,modulus=19))
g=S.gcd(*G)
print(g.degree(),S.factor_list(g), 'K',K%19 if not K.free_symbols else S.Poly(K,t,modulus=19).as_expr())
