import sympy as S
from weighted_pivot import initial_forms
a,b,c,d,e,f,g,t,l=S.symbols('a b c d e f g t l')
U=(a,b,c,d,e,f,g,t)
H,T=initial_forms(223,{9:0,10:1,11:2,12:3,13:4,15:5,16:6},[1]*8,5,14,9)
def ini(R,N):return sum(k*S.prod(x**i for x,i in zip(U,j)) for (w,p,j),k in R.items() if w==N)
P=ini(T,10)+(l-1)*t**10
for j in (4,3,2):
 sub=dict.fromkeys(U[:j],0);sub[U[j]]=1
 K=S.solve(P.subs(t,1).subs(sub),l)[0]
 Q=S.Poly(P.subs(l,K).subs(sub),*U,modulus=19).as_expr()
 Q0=S.Poly(ini(H,7).subs(g,e).subs(sub),*U,modulus=19).as_expr()
 print(j,'K',K,'Q',Q,'H7',Q0,flush=True)
 L=list(U[j+1:6])
 F=[x*Q.subs(t,x) for x in L]
 if j==4:
  print('equal',S.gcd(S.Poly(F[0],f,modulus=19),S.Poly(Q0,f,modulus=19)).as_expr(), 'diff',S.diff(Q,t).subs(t,1)%19,flush=True)
 if j==3:
  R=S.Poly(F[0],e,modulus=19)
  print('e factors',R.factor_list(),flush=True)
  print('collision',R.gcd(S.Poly(e*S.diff(Q,t).subs(t,e),e,modulus=19)).as_expr(),flush=True)
  J=S.groebner(F+[Q0],f,e,modulus=19)
  print('equal',list(J),flush=True)
