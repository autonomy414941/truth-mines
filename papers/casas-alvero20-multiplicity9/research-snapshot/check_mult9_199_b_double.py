import sympy as S
from itertools import product,combinations
from weighted_pivot import initial_forms
def rk(M):
 return max((q for q in range(1,min(M.shape)+1) if any(M[list(i),list(j)].det()%19 for i in combinations(range(M.rows),q) for j in combinations(range(M.cols),q))),default=0)
for lo in (None,2):
 for flip in (False,True):
  W={9:lo,10:0,11:2 if flip else None,15:1,16:None if flip else 2}
  U=S.symbols('b d i t');x=U[:-1];t=U[-1]
  H,T=initial_forms(199,W,[1]*4,7,11,9)
  def ini(R,N):
   return sum(j*pow(14,-nu,19)*S.prod(z**i for z,i in zip(U,k)) for (w,nu,k),j in R.items() if w==N)
  F=[ini(H,8)]+[ini(T,10).subs(t,y) for y in x]
  G=[ini(H,9)]+[ini(T,11).subs(t,y) for y in x]
  V=dict(zip(x,(1,13,0)))
  assert not any(int(S.sympify(q).subs(V))%19 for q in F)
  J=S.Matrix([[int(S.diff(f,y).subs(V))%19 for y in x] for f in F])
  assert rk(J)==2
  ks=[S.Matrix(v) for v in product(range(19),repeat=3) if any(v) and next(q for q in v if q)==1 and all(j%19==0 for j in J*S.Matrix(v))]
  assert len(ks)==1
  k=ks[0];L=S.Matrix([int((10*(k.T*S.hessian(S.sympify(f),x).subs(V)*k)[0]))%19 for f in F])
  D=S.Matrix([int(S.sympify(q).subs(V))%19 for q in G])
  print(lo,flip,rk(J),rk(J.row_join(L)),rk(J.row_join(L).row_join(D)),flush=True)
