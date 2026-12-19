import sympy as S,ast,re
from weighted_pivot import initial_forms
from itertools import product,combinations
def rk(M):
 return max((q for q in range(1,min(M.shape)+1) if any(M[list(i),list(j)].det()%19 for i in combinations(range(M.rows),q) for j in combinations(range(M.cols),q))),default=0)
for line in open('223-inner-digits.log'):
 if not line.endswith('singular\n'):continue
 m=re.fullmatch(r'.*?\) (\w+) (\([^)]*\)) (\([^)]*\)) (\{[^}]*\}) singular\n',line)
 mode=m[1];f,g=int(ast.literal_eval(m[2])[0]),int(ast.literal_eval(m[3])[0]);W=ast.literal_eval(m[4])
 if mode=='outer':p,K,scale=5,6,-7*pow(8*g,-1,19)%19
 elif mode=='unit':p,K,scale=1,-7*pow(8*g,-1,19)%19,1
 else:p,K,scale=2,7,1
 vv=[1,8,8,3,0,f,g]
 vv=[(scale*x if mode=='outer' and i!=5 else x)%19 for i,x in enumerate(vv)]
 vs={W[j]:v for j,v in zip([9,10,11,12,13,15,16],vv) if W[j] is not None}
 n=len(vs);X=S.symbols(f'x:{n+1}');Y=X[:-1];t=X[-1];Z={x:vs[i] for i,x in enumerate(Y)}
 wt=([1]+[2]*(n-1) if mode=='outer' else [1]*n)
 ho={'outer':7,'unit':2,'half':4}[mode];eo=10 if mode=='outer' else p+5
 eo0=[eo]+([15]*(n-1) if mode=='outer' else [eo]*(n-1))
 H,T=initial_forms(223,W,wt+[1],p,max(eo0)+3,9)
 # Rebuild the tail at each probe weight; the two-scale case cannot reuse one probe degree.
 T0={j:initial_forms(223,W,wt+[w],p,max(eo0)+3,9)[1] for j,w in enumerate(wt)}
 def ini(R,N):return S.sympify(sum(j*pow(K,-nu,19)*S.prod(x**i for x,i in zip(X,k)) for (w,nu,k),j in R.items() if w==N))
 def rows(j):
  B=[ini(H,ho+j)]+[ini(T0[i],eo0[i]+j).subs(t,y) for i,y in enumerate(Y)]
  Q=[i for i,z in vs.items() if z==3*scale%19 and not(mode=='outer' and i==0)]
  if len(Q)==2:
   i,k=Q; B.append(S.cancel((B[i+1]-B[k+1])/(Y[i]-Y[k])))
  return B
 P=rows(0);A=rows(1)
 ev=lambda q:int(S.sympify(q).subs(Z))%19
 assert not any(map(ev,P))
 J=S.Matrix([[ev(S.diff(g,y)) for y in Y] for g in P]);D=S.Matrix([ev(a) for a in A])
 r=rk(J)
 if r==n:print(mode,f,g,'full',rk(J.row_join(D)),n,W,flush=True);continue
 assert r==n-1
 basis=S.Matrix([[int(i)%19 for i in row] for row in J.tolist()])
 # Find one kernel vector by solving a maximal independent minor.
 I,B=next((list(i),list(b)) for i in combinations(range(J.rows),r) for b in combinations(range(n),r) if J[list(i),list(b)].det()%19)
 j=next(i for i in range(n) if i not in B);v=-J[I,B].inv_mod(19)*J[I,j]
 k=S.zeros(n,1);k[j]=1
 for i,w in zip(B,v):k[i]=int(w)%19
 assert all(v%19==0 for v in J*k)
 T=S.Matrix([ev(10*(k.T*S.hessian(f,Y)*k)[0]) for f in P])
 print(mode,f,g,'quad',r,rk(J.row_join(T)),rk(J.row_join(T).row_join(D)),W,flush=True)
