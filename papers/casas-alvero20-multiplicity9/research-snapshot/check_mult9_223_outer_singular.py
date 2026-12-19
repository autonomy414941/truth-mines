import sympy as S,ast,re
from weighted_pivot import initial_forms
from itertools import combinations,product
from pivot_lift_dd import DDRing
def rk(M):
 return max((q for q in range(1,min(M.shape)+1) if any(M[list(i),list(j)].det()%19 for i in combinations(range(M.rows),q) for j in combinations(range(M.cols),q))),default=0)
for line in open('223-equal-low-dd.log'):
 if not line.startswith('DETAIL'):continue
 m=re.fullmatch(r'DETAIL (\{[^}]*\}) (\[[^]]*\]) (\[[^]]*\]) \((\d+),\) .*',line.strip()); W,Z0,prs=map(ast.literal_eval,m.groups()[:3]);K=int(m[4])
 n=len(Z0);X=S.symbols(f'x:{n+1}');Y=X[:-1];t=X[-1];Z=dict(zip(Y,[r[0] for r in Z0]))
 H,T=initial_forms(223,W,[1]*(n+1),5,13,9)
 def ini(R,N):return S.sympify(sum(j*pow(K,-nu,19)*S.prod(x**i for x,i in zip(X,k)) for (w,nu,k),j in R.items() if w==N))
 def rows(j):
  h=ini(H,7+j);q=ini(T,10+j)
  B=[h]+[q.subs(t,y) for y in Y]
  for i,k in prs:B.append(S.cancel((B[i+1]-B[k+1])/(Y[i]-Y[k])))
  return B
 P=rows(0); Q=rows(1)
 ev=lambda q:int(S.sympify(q).subs(Z))%19
 assert not any(map(ev,P))
 J=S.Matrix([[ev(S.diff(f,y)) for y in Y] for f in P]);D=S.Matrix([ev(q) for q in Q])
 r=rk(J)
 if r==n:
  rr=DDRing(5,K);rr.pairs=prs;print('FULL',W,rr.reject(223,W,[1]*n,Z0,[7]+[10]*n+[9]*len(prs),9,9),flush=True);continue
 print('RANK',n,r,rk(J.row_join(D)),W,flush=True)
 if r!=n-1:continue
 I,B=next((list(i),list(b)) for i in combinations(range(J.rows),r) for b in combinations(range(n),r) if J[list(i),list(b)].det()%19)
 j=next(i for i in range(n) if i not in B);v=-J[I,B].inv_mod(19)*J[I,j]
 k=S.zeros(n,1);k[j]=1
 for i,w in zip(B,v):k[i]=int(w)%19
 assert all(v%19==0 for v in J*k)
 T=S.Matrix([ev(10*(k.T*S.hessian(f,Y)*k)[0]) for f in P])
 print('QUAD',list(k),r,rk(J.row_join(T)),rk(J.row_join(T).row_join(D)),flush=True)
 if rk(J.row_join(T))>r:continue
 tau=S.symbols('tau');sub={y:Z[y]+int(w)*tau for y,w in zip(Y,k)}
 for i in range(2,6):
  M=S.Matrix([int(S.Poly(f.subs(sub,simultaneous=True),tau,modulus=19).nth(i))%19 for f in P])
  if rk(J.row_join(M))>r:
   print('ORDER',i,list(M),rk(J.row_join(M).row_join(D)),flush=True);break
  v=-J[I,B].inv_mod(19)*M[I,:]
  for j0,w in zip(B,v):sub[Y[j0]]+=int(w)%19*tau**i
