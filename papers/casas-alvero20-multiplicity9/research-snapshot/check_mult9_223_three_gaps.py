import sympy as S
from weighted_pivot import initial_forms
from itertools import combinations
def rk(M):
 return max((q for q in range(1,min(M.shape)+1) if any(M[list(i),list(j)].det()%19 for i in combinations(range(M.rows),q) for j in combinations(range(M.cols),q))),default=0)
for raw in ((1,1,0,2,2,2,2),(1,10,0,1,1,1,1),(1,8,8,3,0,1,0)):
 for inner in (False,True) if raw[-1] else (False,):
  W={};vs=[]
  for k,v in zip([9,10,11,12,13,15,16],raw):
   if not v and not inner:W[k]=None;continue
   if v not in vs:vs.append(v)
   W[k]=vs.index(v)
  X=S.symbols(f'x:{len(vs)+1}');Y=X[:-1];t=X[-1];Z=dict(zip(Y,vs))
  H,T=initial_forms(223,W,[1]*len(X),5,12,9)
  def form(R,p,d):
   return S.sympify(sum(j*S.prod(x**i for x,i in zip(X,k)) for (w,nu,k),j in R.items() if nu==p and sum(k)==d))
  F=[form(H,1,2)]+[form(T,1,5).subs(t,y) for y in Y]
  ev=lambda q:int(S.sympify(q).subs(Z))%19
  J=S.Matrix([[ev(S.diff(f,y)) for y in Y[1:]] for f in F])
  if any(map(ev,F)):print(raw,inner,"initial",list(map(ev,F)),flush=True);continue
  B=S.Matrix([ev(form(H,1,3))]+[ev(form(T,1,6).subs(t,y)) for y in Y])
  C=S.Matrix([0]+[ev(form(T,0,10).subs(t,y)) for y in Y])
  D=S.Matrix([7]+[0]*len(Y))
  print(raw,inner,'rank',rk(J),len(Y)-1,'deltas',*[rk(J.row_join(T0)) for T0 in (B,C,D,B.row_join(C),B.row_join(D))],flush=True)
