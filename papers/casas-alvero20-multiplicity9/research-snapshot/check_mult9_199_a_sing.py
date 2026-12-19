import sympy as S
from itertools import product,combinations
from weighted_pivot import initial_forms
def rk(M):
 return max((q for q in range(1,min(M.shape)+1) if any(M[list(i),list(j)].det()%19 for i in combinations(range(M.rows),q) for j in combinations(range(M.cols),q))),default=0)
for K,W,z in [(7,{9:0,10:0,11:1,15:0,16:1},[1,7])]+[(10,{9:0,10:u,11:1,15:v,16:1},[1,13]+[0]*(0 if u==v==None else (2 if v==3 else 1))) for u,v in [(None,None),(2,2),(2,3)]]:
 n=len(z);U=S.symbols(f'x:{n+1}');t=U[-1];x=U[:-1];V=dict(zip(x,z))
 H,T=initial_forms(199,W,[1]*(n+1),7,12,9)
 def ini(R,N):return sum(j*pow(K,-nu,19)*S.prod(z**i for z,i in zip(U,ex)) for (w,nu,ex),j in R.items() if w==N)
 def Fs(j):
  F=[ini(H,9+j)]+[ini(T,10+j).subs(t,y) for y in x]
  if n==4:F.append(S.cancel((F[-2]-F[-1])/(x[-2]-x[-1])))
  return list(map(S.sympify,F))
 F=Fs(0)
 ev=lambda q:int(S.sympify(q).subs(V))%19
 assert not any(map(ev,F))
 J=S.Matrix([[ev(S.diff(f,y)) for y in x] for f in F]);D=S.Matrix([ev(g) for g in Fs(1)])
 print(K,W,'rank',rk(J),'rank defect',rk(J.row_join(D)),flush=True)
 if rk(J)==n:continue
 ks=[S.Matrix(v) for v in product(range(19),repeat=n) if any(v) and next(q for q in v if q)==1 and all(j%19==0 for j in J*S.Matrix(v))]
 print('directions',len(ks),flush=True)
 for k in ks:
  L=S.Matrix([ev(10*(k.T*S.hessian(f,x)*k)[0]) for f in F])
  print('quad rank',rk(J.row_join(L)),rk(J.row_join(L).row_join(D)),flush=True)
  if rk(J.row_join(L))!=rk(J):continue
  j0=next(i for i,v in enumerate(k) if v)
  cols=[i for i in range(n) if i!=j0]
  J0=J[:,cols]
  rows=next(list(I) for I in combinations(range(J.rows),len(cols)) if J0[list(I),:].det()%19)
  M=J0[rows,:]
  tau=S.symbols('tau');sub={y:V[y]+int(v)*tau for y,v in zip(x,k)}
  def coeff(i):
   return S.Matrix([int(S.Poly(f.subs(sub,simultaneous=True),tau,modulus=19).nth(i))%19 for f in F])
  for i in range(2,7):
   B=coeff(i)
   if rk(J.row_join(B))>rk(J):
    print('highest inner obstruction',i,list(B),rk(J.row_join(B).row_join(D)),flush=True);break
   sol=-M.inv_mod(19)*B[rows,:]
   for j,c0 in zip(cols,sol):sub[x[j]]+=int(c0)%19*tau**i
