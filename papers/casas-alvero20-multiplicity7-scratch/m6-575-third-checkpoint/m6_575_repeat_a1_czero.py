import sympy as S
from math import comb
t,x=S.symbols('t x')
P=lambda z:S.Poly(z,t,modulus=19)
for d,e in [(0,t),(1,t),(t,0),(t,1),(0,0),(0,1),(1,0),(1,1)]:
    q={2:0,3:d**3-3*d**2-3*d*e**2+6*d*e,4:2*e**2-4*e,5:13,6:-1}
    q[1]=S.expand(-14*sum((comb(7+j,7)-1+8*j)*q[j] for j in q))
    K=S.expand(-8*sum(j*v for j,v in q.items()))
    q0=-K-sum(q.values())
    Q=lambda w:K*w**12+sum(v*w**j for j,v in q.items())+q0
    g=S.gcd(S.gcd(P(q0),P(Q(d))),P(Q(e)))
    if g.is_zero: print(d,e,'ALL');continue
    for linear in (P(t),P(t-1)):
        while g.degree()>0 and g.rem(linear).is_zero:g=g.exquo(linear)
    print(d,e,g.as_expr(),[(h.degree(),k) for h,k in S.factor_list(g)[1]])
