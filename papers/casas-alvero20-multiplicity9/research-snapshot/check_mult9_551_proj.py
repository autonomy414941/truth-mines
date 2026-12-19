import sympy as S
from weighted_pivot import initial_forms
a,b,c,d,e,t,l,u=S.symbols('a b c d e t l u')
U=(a,b,c,d,e,t)
H,T=initial_forms(551,{9:0,10:1,11:2,14:3,18:4},[1]*6,7,12,9)
def ini(R,N):
 return sum(k*S.prod(x**i for x,i in zip(U,j)) for (w,p,j),k in R.items() if w==N)
P=ini(T,10)+(l-1)*t**10
K=S.solve(P.subs({a:0,b:0,c:1,t:1}),l)[0]%19
Q=P.subs({a:0,b:0,c:1,l:K})
F=[ini(H,8).subs(c,1),d*Q.subs(t,d),e*Q.subs(t,e)]
J=S.groebner(F,d,e,modulus=19)
print(K,list(J),flush=True)
from pivot_lift import Ring
for aa0,bb0 in [(None,None),(1,None),(None,1),(1,1),(1,2)]:
 n=max(aa0 or 0,bb0 or 0)
 W={9:aa0,10:bb0,11:0,14:0,18:0}
 Uw=S.symbols(f'x:{n+2}')
 h0,t0=initial_forms(551,W,[1]*len(Uw),7,12,9)
 off=min(k[0] for k in h0)
 try:res=Ring(7,13).reject(551,W,[1]*(n+1),[(1,)]+[(0,)]*n,[off]+[10]*(n+1),5,9)
 except StopIteration:res='singular'
 except AssertionError:res='initial'
 print(W,off,res,flush=True)
print('c chart H9=',int(ini(H,9).subs({a:0,b:0,c:1,d:1,e:1}))%19,flush=True)
K=S.solve(P.subs({a:0,b:1,t:1}),l)[0]
Q=S.Poly(P.subs({a:0,b:1,l:K}),t,c,modulus=19).as_expr()
e0=S.solve(ini(H,8),e)[0]
e0=S.Poly(sum(int(j.p)*pow(int(j.q),-1,19)*S.prod(x**i for x,i in zip((c,d),mon)) for mon,j in S.Poly(e0,c,d).terms()),c,d,modulus=19).as_expr()
F=[c*Q.subs(t,c),d*Q.subs(t,d),e0*Q.subs(t,e0)]
J=S.groebner(F,d,c,modulus=19)
print('b chart',K,e0,list(J),flush=True)
print('c factors',[(p.as_expr(),mu) for p,mu in S.Poly(J.polys[-1].as_expr(),c,modulus=19).factor_list()[1]],flush=True)
