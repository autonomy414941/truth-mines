import json
from functools import lru_cache
from itertools import combinations, product
import sympy as S
from weighted_pivot import initial_forms
exec(open('mult8_m4_399_cubic.py').read().split('for S in ')[0].replace('from pivot_lift_hasse_dd import HasseDDRing',''))
s=447;ks=[k for k in range(8,19) if s>>(k-8)&1];T=S.symbols('T')
@lru_cache(None)
def database(slots,n,h):
 H,Q=initial_forms(s,dict(zip(ks,slots)),[1]*(n+1),8,15,8)
 def get(D,v,d):return [(e,k) for (w,u,e),k in D.items() if u==v and sum(e)==d]
 return get(Q,1,6),get(Q,1,7),get(Q,0,11),get(H,1,h),get(H,1,h+1)
def value(F,X,j=None):
 n=0
 for e,k in F:
  if j is not None:
   if not e[j]:continue
   y=list(e);k*=y[j];y[j]-=1
  else:y=e
  for a,i in zip(X,y):k=k*pow(a,i,19)%19
  n+=k
 return n%19
def check(slots,roots,anchor,h):
 Q,Qx,Qeta,H,Hx=database(slots,len(roots),h);n=len(roots);R=[];C=[]
 for i,x in enumerate(roots):
  V=(*roots,x)
  assert value(Q,V)==0
  R.append([(value(Q,V,j)+(value(Q,V,n) if i==j else 0))%19 for j in range(n) if j!=anchor])
  C.append([value(Qeta,V),value(Qx,V),0])
 def pg(P):
  return [(q[:n]+(q[n]-1,),k*q[n]%19) for q,k in P if q[n]]
 for a,b in combinations(range(n),2):
  if roots[a]!=roots[b]:continue
  V=(*roots,roots[a]);D=pg(Q);D2=pg(D)
  assert not value(D,V)
  R.append([(value(D,V,j)+(10*value(D2,V) if j in (a,b) else 0))%19 for j in range(n) if j!=anchor])
  C.append([value(pg(Qeta),V),value(pg(Qx),V),0])
 assert value(H,(*roots,0))==0
 R.append([value(H,(*roots,0),j) for j in range(n) if j!=anchor]);C.append([0,value(Hx,(*roots,0)),7])
 p,E=reduce([r+c for r,c in zip(R,C)],n-1)
 if len(p)!=n-1:return 'rank-deficient',len(p),n-1
 E=[r[n-1:] for r in E[len(p):]]
 if not any(r[1] for r in E):return 'xzero',len(reduce([[r[0],r[2]] for r in E],2)[0])
 F=[len(reduce([[r[i] for i in I] for r in E],len(I))[0]) for I in [(0,), (0,1), (1,), (1,2), (2,)]]
 return 'linear',tuple(F),E

from pivot_lift_hasse_dd import HasseDDRing
def lagged(R,W,roots,off,steps):
 V=[R.monomial((x,),0) for x in roots];n=len(roots)
 def ev(v,j):return [R.digit(x,o+j)[0] for x,o in zip(R.evaluation(s,W,v,[1]*n,8),off)]
 def add(v,c,k):return [R.add(x,R.monomial((y%19,),k)) for x,y in zip(v,c)]
 def solve(M,b):
  k=len(M[0]);p,Q=reduce([r+[-x] for r,x in zip(M,b)],k)
  if any(r[-1] for r in Q[len(p):]):return p,None,Q
  y=[0]*k
  for i,j in enumerate(p):y[j]=Q[i][-1]
  return p,y,Q
 b=ev(V,1)
 M=list(map(list,zip(*[[(x-y)%19 for x,y in zip(ev(add(V,[int(i==j) for j in range(n)],1),1),b)] for i in range(n)])))
 p,u,Q=solve(M,b)
 if u is None:return 1
 if len(p)==n:return R.reject(s,W,[1]*n,[(x,) for x in roots],off,steps,8)
 if len(p)!=n-1:return ('larger kernel',len(p))
 j=next(iter(set(range(n))-set(p)));k=[0]*n;k[j]=1
 for i,l in enumerate(p):k[l]=-Q[i][j]%19
 V=add(V,u,1)
 for j in range(2,steps+1):
  b=ev(V,j);z=ev(add(V,k,j-1),j)
  if j==2:
   zz=ev(add(V,[-x for x in k],j-1),j)
   if any((a+x-2*y)%19 for a,x,y in zip(z,zz,b)):return 'nonlinear scale'
  N=[r+[(x-y)%19] for r,x,y in zip(M,z,b)];p,u,Q=solve(N,b)
  if u is None:return j
  if len(p)!=n:return ('lag rank',j,len(p))
  V=add(add(V,u[:-1],j),[x*u[-1] for x in k],j-1)
  assert all(not any(ev(V,k)) for k in range(j+1))
 return None
A=[14,13,9,9,1,0]
for f,y in product([None,(0,0)],repeat=2):
 for g in ([13] if f==y else [0,1,9,13,14]):
  for gl in ([None,(0,0)] if g==0 else [(g,0),(1,1)] if g==1 else [(g,0)]):
   L=[(14,0),(13,0),(9,0),(9,0),(1,0),f,gl,y]
   U=list(dict.fromkeys(u for u in L if u is not None));slots=tuple(U.index(u) if u in U else None for u in L)

   h=2 if f==y else 1
   ans=check(slots,[a for a,j in U],slots[4],h)
   if gl==(1,1):print('split-frontier',f,y,gl,ans,flush=True)
   if ans[0]!='linear':continue
   for i,m in [(1,4),(3,h+1)]:
    if ans[1][i]!=1:continue
    E=ans[2]
    if i==1:
     row=next(r for r in E if r[0]);K=-row[1]*pow(row[0],-1,19)%19
    else:
     row=next(r for r in E if r[1]);K=-row[2]*pow(row[1],-1,19)%19
    assert K
    W=dict(zip(ks,slots));roots=[a for a,j in U];R=HasseDDRing(m,K,precision=20);R.pairs=[(a,b) for a,b in combinations(range(len(roots)),2) if roots[a]==roots[b]];R.hasse_mark=None
    result=lagged(R,W,roots,[m+h]+[m+6]*len(U)+[m+5]*len(R.pairs),7)
    print(f,y,gl,m,K,result,flush=True)
