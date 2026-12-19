import sympy as S
from math import comb
x,c,d,e=S.symbols('x c d e');F=S.GF(19)
L=lambda j:S.Poly(x**j-x**12,x,modulus=19).exquo(S.Poly(x*(x-1),x,modulus=19)).as_expr()
B=S.Poly(L(2)-pow(8,-1,19)*36*L(1),x,modulus=19).as_expr()
q={3:d**3-3*d*e**2,4:2*e**2,5:S.Integer(0),6:S.Integer(-1)}
C=S.Poly(sum(q[j]*(L(j)-pow(8,-1,19)*(comb(7+j,7)%19)*L(1)) for j in range(3,7)),x,d,e,modulus=19).as_expr()
T=lambda x,p:S.Poly(p,c,d,e,modulus=19)
D=T(x,B.subs(x,d)*C.subs(x,e)-B.subs(x,e)*C.subs(x,d))
N=T(x,-C.subs(x,d))
Q2=-7*c**4+4*c**2*e**2+9*c*d**3-8*c*d*e**2
U=T(x,Q2*B.subs(x,d)-N.as_expr())
V=T(x,B.subs(x,c)*N.as_expr()+C.subs(x,c)*B.subs(x,d))
print('B',B,S.factor_list(S.Poly(B,x,modulus=19)),flush=True)
for p in (D,U,V):
 print('terms',len(p.terms()),flush=True)
 for ex,z in p.terms():print(*ex,int(z)%19,flush=True)
