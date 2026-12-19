import sympy as S
from math import comb
t,c,b,x,z=S.symbols('t c b x z');F=S.GF(19)
def P(p,X):return S.Poly(p,X,modulus=19)
L=lambda j:P(x**j-1-8*j*(x**12-1),x).exquo(P((x-1)**2,x)).as_expr()
for mode,(d,e) in enumerate([(0,t),(1,t),(t,0),(t,1)]):
 q={3:d**3-3*d**2-3*d*e**2+6*d*e,4:2*e**2-4*e,5:S.Integer(13),6:S.Integer(-1)}
 M={j:(comb(7+j,7)-1+8*j)%19 for j in range(1,7)}
 a=-pow(M[1],-1,19)*M[2];A=-pow(M[1],-1,19)*sum(M[j]*q[j] for j in q)
 B=P(a*L(1)+L(2),x).as_expr()
 C=S.Poly(A*L(1)+sum(L(j)*q[j] for j in q),x,t,modulus=19).as_expr()
 Dt=B.subs(x,t);Nt=-C.subs(x,t)
 q2=S.expand(-sum(comb(7+j,9)*q[j]*c**(j-2) for j in q))
 V=S.Poly(q2*Dt-Nt,c,domain=F.poly_ring(t));W=S.Poly(c*(c-1)*(B.subs(x,c)*Nt+C.subs(x,c)*Dt),c,domain=F.poly_ring(t))
 S0=P(V.resultant(W),t);s0=S0
 while s0.degree()>0:
  h=S.gcd(s0,P(t*(t-1)*Dt,t))
  if h.degree()==0:break
  s0=s0.exquo(h)
 print('MODE',mode,'projection',s0.degree(),[(u.degree(),m) for u,m in S.factor_list(s0)[1]],flush=True)
 print('denom consistency',S.factor_list(S.gcd(P(Dt,t),P(Nt,t))),flush=True)
 for p,m in S.factor_list(s0)[1]:print('FACTOR',p.degree(),*(int(p.nth(k))%19 for k in range(p.degree()+1)),flush=True)
 for q in (V,W):
  U=S.Poly(q.as_expr(),c,t,modulus=19);print('TERMS',len(U.terms()))
  for (i,j),u in U.terms():print(i,j,int(u)%19)
