import sympy as S
from itertools import combinations
from weighted_pivot import initial_forms
from math import comb
def rk(M):
 return max((q for q in range(1,min(M.shape)+1) if any(M[list(i),list(j)].det()%19 for i in combinations(range(M.rows),q) for j in combinations(range(M.cols),q))),default=0)
s=1297;ks=[k for k in range(8,19) if s>>(k-8)&1];X=S.symbols('a b c d t');a,b,c,d,t=X;Y=X[:-1];K=15
H,T=initial_forms(s,dict(zip(ks,range(4))),[1]*5,9,15,8)
def form(A,N):
 return S.sympify(sum(j*pow(K,-p,19)*S.prod(x**i for x,i in zip(X,e)) for (w,p,e),j in A.items() if w==N))
def dq(Q):
 P=S.Poly(Q,t)
 return sum((comb(8+i,8)-1)*P.nth(i)*a**(i-1) for i in range(1,P.degree()+1))
def rows(j):
 Q=form(T,11+j)
 return [form(H,10+j),*[Q.subs(t,x) for x in (b,c,d)],dq(Q)]
F,G=rows(0),rows(1);Z=dict(zip(Y,(0,1,4,6)))
ev=lambda q:int(S.sympify(q).subs(Z))%19
assert not any(map(ev,F))
J=S.Matrix([[ev(S.diff(f,x)) for x in Y] for f in F]);D=S.Matrix([ev(g) for g in G]);r=rk(J)
print(J,D,'rank',r,rk(J.row_join(D)),flush=True)
assert r==3
I,B=next((list(i),list(b)) for i in combinations(range(J.rows),r) for b in combinations(range(len(Y)),r) if J[list(i),list(b)].det()%19)
j=next(i for i in range(len(Y)) if i not in B);Inv=J[I,B].inv_mod(19)
q=-Inv*J[I,j];k=S.zeros(len(Y),1);k[j]=1
for i,w in zip(B,q):k[i]=int(w)%19
assert all(v%19==0 for v in J*k)
Q=S.Matrix([ev(10*(k.T*S.hessian(f,Y)*k)[0]) for f in F])
print('Tangent',list(k),'quadratic',list(Q),'ranks',rk(J.row_join(Q)),rk(J.row_join(Q).row_join(D)),flush=True)
