import json
from functools import lru_cache
from itertools import combinations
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
 assert value(H,(*roots,0))==0
 R.append([value(H,(*roots,0),j) for j in range(n) if j!=anchor]);C.append([0,value(Hx,(*roots,0)),7])
 p,E=reduce([r+c for r,c in zip(R,C)],n-1)
 if len(p)!=n-1:return 'rank-deficient',len(p),n-1
 E=[r[n-1:] for r in E[len(p):]]
 if not any(r[1] for r in E):return 'xzero',len(reduce([[r[0],r[2]] for r in E],2)[0])
 F=[len(reduce([[r[i] for i in I] for r in E],len(I))[0]) for I in [(0,), (0,1), (1,), (1,2), (2,)]]
 return 'linear',tuple(F)

A=[14,13,9,9,1,0]
for f,y in product([None,(0,0)],repeat=2):
 for g in ([13] if f==y else [0,1,9,13,14]):
  for gl in ([None,(0,0)] if g==0 else [(g,0)]):
   L=[(14,0),(13,0),(9,0),(9,0),(1,0),f,gl,y]
   U=list(dict.fromkeys(u for u in L if u is not None));slots=tuple(U.index(u) if u in U else None for u in L)
   print(f,y,gl,L,check(slots,[a for a,j in U],slots[4],2 if f==y else 1),flush=True)
