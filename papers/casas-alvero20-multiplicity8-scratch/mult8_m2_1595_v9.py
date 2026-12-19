from math import comb
from itertools import product
import sympy as S
from weighted_pivot import initial_forms
s=1595;ks=[k for k in range(8,19) if s>>(k-8)&1];X=S.symbols('a v w u b c z t');a,v,w,u,b,c,z,t=X
coef=[0]*20
for j in range(18,1,-1):
 if j<8 or s>>(j-8)&1:coef[j]=(-comb(20,j)//19-sum(comb(k,j)*coef[k] for k in range(j+1,19)))%19
g2=(comb(20,10)//19+sum(comb(k,10)*coef[k] for k in range(10,19)))%19;K=g2*pow(12,-1,19)%19
H,T=initial_forms(s,dict(zip(ks,range(len(ks)))),[1]*len(X),9,12,8)
def form(A,N):
 return S.sympify(sum(j*pow(K,-p,19)*S.prod(q**i for q,i in zip(X,e)) for (w,p,e),j in A.items() if w==N)).subs(z,v)
Q=form(T,11);E=form(T,12);F=[Q.subs(t,q) for q in (a,v)]
h=form(H,11);g=form(H,12)
cv0={a:1,v:9,u:1,c:1,b:9}
ev=lambda f:S.expand(f.subs(cv0))
L=S.Matrix([[int(ev(S.diff(f,q)))%19 for q in (a,v)] for f in F]);D=[ev(E.subs(t,q)) for q in (a,v)]
A,B=-L.inv_mod(19)*S.Matrix(D)
half=ev(S.diff(Q,t,2).subs(t,1))*10%19
Y=-(ev(S.diff(E,t).subs(t,1))+ev(S.diff(Q,t,a).subs(t,1))*A+ev(S.diff(Q,t,v).subs(t,1))*B)*pow(int(half),-1,19)-A
for p,q in product((A,Y),repeat=2):
 V0=(A,B,0,p,B,q,0)
 assert S.diff(h,w)==0
 C=S.Poly(ev(g)+sum(ev(S.diff(h,x))*d for x,d in zip(X[:-1],V0)),w,modulus=19)
 R=S.Poly(w*ev(Q).subs(t,w),w,modulus=19)
 print(C.as_expr(),C.gcd(R).as_expr(),flush=True)
