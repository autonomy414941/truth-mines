from itertools import combinations
import sympy as S
b,c,d,e,X=S.symbols('b c d e X')
q2=-5*c**3-4*c*c*e-4*c*d*d+8*c*d*e
P=-3*X**5-2*e*X**4+(8*d*d+3*d*e)*X**3+q2*X**2+(3*b**4+7*b**3*e+(d*d-2*d*e)*b*b+10*q2*b)*X
U=[e,d,c,b]
for j,a in enumerate(U):
 sub={x:0 for x in U[:j]};sub[a]=1
 rem=U[j+1:]
 Q=S.expand(P.subs(sub)-P.subs(sub).subs(X,1))
 F=[S.expand(d0*Q.subs(X,d0)) for d0 in rem]
 if F:
  G=S.groebner(F,*rem,modulus=19,order='grevlex');print(a,len(G),G.is_zero_dimensional,flush=True)
  if G.is_zero_dimensional:
   H=G.fglm('lex');print('degrees',[S.total_degree(p) for p in H],flush=True)
   for p in H:print(S.Poly(p,*rem,modulus=19).as_expr(),flush=True)
 else:print(a,'fixed',flush=True)
