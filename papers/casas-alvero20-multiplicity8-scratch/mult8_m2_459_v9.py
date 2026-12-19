from math import comb
import sympy as S
from weighted_pivot import initial_forms
s=459;ks=[k for k in range(8,19) if s>>(k-8)&1];X=S.symbols('a v x u y z t');a,v,x,u,y,z,t=X
coef=[0]*20
for j in range(18,1,-1):
 if j<8 or s>>(j-8)&1:coef[j]=(-comb(20,j)//19-sum(comb(k,j)*coef[k] for k in range(j+1,19)))%19
g2=(comb(20,10)//19+sum(comb(k,10)*coef[k] for k in range(10,19)))%19;K=g2*pow(12,-1,19)%19
H,T=initial_forms(s,dict(zip(ks,range(len(ks)))),[1]*len(X),9,12,8)
def form(A,N):
 return S.sympify(sum(j*pow(K,-p,19)*S.prod(q**i for q,i in zip(X,e)) for (w,p,e),j in A.items() if w==N)).subs({x:v,z:v})
Q=form(T,11);E=form(T,12);F=[Q.subs(t,q) for q in (a,v)]
ev=lambda q:S.expand(q.subs({a:1,v:9,y:1}))
L=S.Matrix([[int(ev(S.diff(f,q)))%19 for q in (a,v)] for f in F])
D=[ev(E.subs(t,q)) for q in (a,v)]
A,B=-L.inv_mod(19)*S.Matrix(D)
h=form(H,11);g=form(H,12)
assert S.diff(h,u)==0
half=ev(S.diff(Q,t,2).subs(t,1))*10%19
assert half
Y=-(ev(S.diff(E,t).subs(t,1))+ev(S.diff(Q,t,a).subs(t,1))*A+ev(S.diff(Q,t,v).subs(t,1))*B)*pow(int(half),-1,19)-A
for test in (A,Y):
 C=S.Poly(ev(g)+ev(S.diff(h,a))*A+ev(S.diff(h,v))*B+ev(S.diff(h,y))*test,u,modulus=19)
 q=S.Poly(u*ev(Q).subs(t,u),u,modulus=19)
 print(C.as_expr(),C.gcd(q).as_expr(),flush=True)
