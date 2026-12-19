import sympy as S
from weighted_pivot import initial_forms
a,b,c,d,e,t,l=S.symbols('a b c d e t l')
U=(a,b,c,d,e,t)
H,T=initial_forms(143,{9:0,10:1,11:2,12:3,16:4},[1]*6,6,13,9)
def ini(R,N):return sum(k*S.prod(x**i for x,i in zip(U,j)) for (w,p,j),k in R.items() if w==N)
P=ini(T,10)+(l-1)*t**10
for idx in (3,2):
 sub=dict.fromkeys(U[:idx],0);sub[U[idx]]=1
 K=S.solve(P.subs(t,1).subs(sub),l)[0]
 Q=S.Poly(P.subs(l,K).subs(sub),*U,modulus=19).as_expr()
 Q0=S.Poly(ini(H,8).subs(e,d).subs(sub),*U,modulus=19)
 print(idx,'K',K,'P',Q,'H2',Q0.as_expr(),flush=True)
 if idx==2:
  F=S.Poly(d*Q.subs(t,d),d,modulus=19)
  print('factors',F.factor_list(),flush=True)
  print('ordinary',F.gcd(S.Poly(Q0.as_expr(),d,modulus=19)).as_expr(),flush=True)
  print('same ratio different root',F.gcd(S.Poly(d*S.diff(Q,t).subs(t,d),d,modulus=19)).as_expr(),flush=True)
