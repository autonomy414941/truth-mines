import sympy as S
from math import comb
x,c=S.symbols('x c')
for d,e in [(0,0),(0,1),(1,0),(1,1)]:
 q={3:d**3-3*d**2-3*d*e**2+6*d*e,4:2*e**2-4*e,5:13,6:-1}
 q[2]=-sum(comb(7+j,9)*q[j]*c**(j-2) for j in q)
 q[1]=-14*sum((comb(7+j,7)-1+8*j)*q[j] for j in q)
 K=-8*sum(j*v for j,v in q.items())
 q0=-K-sum(q.values());Q=lambda w:K*w**12+sum(v*w**j for j,v in q.items())+q0
 g=S.Poly(Q(c),c,modulus=19)
 for t in (d,e):g=S.gcd(g,S.Poly(Q(t),c,modulus=19))
 print('MODE',2*d+e)
 for h,k in S.factor_list(g)[1]:print('FACTOR',h.degree(),*(int(h.nth(j))%19 for j in range(h.degree()+1)))
