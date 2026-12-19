import sympy as S
from weighted_pivot import initial_forms
U=S.symbols('a b c t'); a,b,c,t=U
H,T=initial_forms(648,{12:0,16:1,18:2},[1]*4,9,12,9)
def f(R,N):
 return sum(j*pow(15,-nu,19)*S.prod(x**i for x,i in zip(U,e)) for (w,nu,e),j in R.items() if w==N)
def F(N):return [f(H,N)]+[f(T,N).subs(t,w) for w in U[:-1]]
V0={a:16,b:7,c:1}
P,Q=F(10),F(11)
assert all(int(q.subs(V0))%19==0 for q in P)
J=S.Matrix([[int(S.diff(p,x).subs(V0))%19 for x in U[:-1]] for p in P]);print('J',J)
D=S.Matrix([int(q.subs(V0))%19 for q in Q]);print('D',D)
for u in range(19):
 for v in range(19):
  k=S.Matrix([u,v,1])
  if all(x%19==0 for x in J*k):
   B=S.Matrix([int(10*(k.T*S.hessian(p,U[:-1]).subs(V0)*k)[0])%19 for p in P]); print('k,B',k,B,flush=True)
   L=S.symbols('L'); X=S.Matrix(S.symbols('X Y Z'))
   print(S.groebner(list(J*X+D+B*L),*X,L,modulus=19),flush=True)
