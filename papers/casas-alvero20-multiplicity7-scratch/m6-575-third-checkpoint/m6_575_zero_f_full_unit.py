import sympy as S
from math import comb
x,t,c,b=S.symbols('x t c b');F=S.GF(19);inv8=pow(8,-1,19)
for mode in range(3):
 d,e=(1,t) if mode==0 else (t,1) if mode==1 else (1,1)
 P=lambda s,z:S.Poly(s,z,modulus=19)
 L=lambda j:S.Poly(x**j-x**12,x,modulus=19).exquo(S.Poly(x*(x-1),x,modulus=19)).as_expr()
 B=(L(2)-inv8*36*L(1))
 q2=-7*c**4+4*c**2*e**2+9*c*d**3-8*c*d*e**2
 q={3:d**3-3*d*e**2,4:2*e**2,5:S.Integer(0),6:S.Integer(-1)}
 C=sum(q[j]*(L(j)-inv8*comb(7+j,7)*L(1)) for j in q)
 AA=lambda u:S.expand(B.subs(x,u)*q2+C.subs(x,u))
 q1=-inv8*(36*q2+sum(comb(7+j,7)*v for j,v in q.items()))
 BB= -q1-sum(comb(7+j,8)*v*b**(j-1) for j,v in (q|{2:q2}).items())
 if mode!=2:
  V=S.Poly(AA(t),c,domain=F.poly_ring(t));U=S.Poly((c-1)*AA(c),c,domain=F.poly_ring(t))
  R=P(V.resultant(U),t)
  print('MODE',mode,R.degree(),[(g.degree(),m) for g,m in S.factor_list(R)[1]],flush=True)
  for g,m in S.factor_list(R)[1]:print('FACTOR',g.degree(),*(int(g.nth(j))%19 for j in range(g.degree()+1)),flush=True)
  for p in (V,U):
   T=S.Poly(p.as_expr(),c,t,modulus=19);print('TERMS',len(T.terms()),flush=True)
   for (i,j),v in T.terms():print(i,j,int(v)%19)
 else:
  R=S.Poly(BB,b,domain=F.poly_ring(c)).resultant(S.Poly((b-1)*AA(b),b,domain=F.poly_ring(c)))
  U=S.gcd(P(R,c),P((c-1)*AA(c),c))
  print('BOTH',U.degree(),[(g.degree(),m) for g,m in S.factor_list(U)[1]],flush=True)
  for g,m in S.factor_list(U)[1]:print('FACTOR',g.degree(),*(int(g.nth(j))%19 for j in range(g.degree()+1)),flush=True)
