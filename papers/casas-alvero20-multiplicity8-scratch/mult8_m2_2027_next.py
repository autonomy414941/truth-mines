from math import comb
import sympy as S
from weighted_pivot import initial_forms
s=2027;ks=[k for k in range(8,19) if s>>(k-8)&1];X=S.symbols(f'x:{len(ks)+1}');a,v=X[:2];t=X[-1]
coef=[0]*20
for j in range(18,1,-1):
 if j<8 or s>>(j-8)&1:coef[j]=(-comb(20,j)//19-sum(comb(k,j)*coef[k] for k in range(j+1,19)))%19
g2=(comb(20,10)//19+sum(comb(k,10)*coef[k] for k in range(10,19)))%19;K=g2*pow(12,-1,19)%19
H,T=initial_forms(s,dict(zip(ks,range(len(ks)))),[1]*len(X),9,12,8)
subs={X[2]:v,X[-2]:v,X[-3]:0}
def form(A,N):
 return S.sympify(sum(j*pow(K,-p,19)*S.prod(x**i for x,i in zip(X,e)) for (w,p,e),j in A.items() if w==N)).subs(subs)
u=lambda p:S.expand(p.subs({a:1,v:9}))
F=[form(T,11).subs(t,x) for x in (a,v)]
D=[u(form(T,12).subs(t,x)) for x in (a,v)]
L=S.Matrix([[int(u(S.diff(f,x)))%19 for x in (a,v)] for f in F])
h=form(H,11)
q=S.Poly(u(form(H,12))-(S.Matrix([[u(S.diff(h,a)),u(S.diff(h,v))]])*L.inv_mod(19)*S.Matrix(D))[0],*X[2:-1],modulus=19)
print('K',K,'matrix',L,'constraint',q.as_expr(),flush=True)
Q=K*t**11+5*t*t-50*9*t+450*9-225
Q=S.Poly(Q,t,modulus=19).as_expr()
vars0=sorted(q.as_expr().free_symbols,key=str)
J=S.groebner([y*Q.subs(t,y) for y in vars0]+[q.as_expr()],*vars0,modulus=19)
print('GB',list(J) if len(J.polys)<10 else [j.total_degree() for j in J.polys],flush=True)
