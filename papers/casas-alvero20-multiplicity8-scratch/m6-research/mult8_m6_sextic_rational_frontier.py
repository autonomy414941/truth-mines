import json
from functools import lru_cache
from itertools import combinations
import sympy as S
from weighted_pivot import initial_forms
exec(open('mult8_m4_399_cubic.py').read().split('for S in ')[0].replace('from pivot_lift_hasse_dd import HasseDDRing',''))
s=447;ks=[k for k in range(8,19) if s>>(k-8)&1];T=S.symbols('T')
@lru_cache(None)
def database(slots,n):
 H,Q=initial_forms(s,dict(zip(ks,slots)),[1]*(n+1),8,15,8)
 def get(D,v,d):return [(e,k) for (w,u,e),k in D.items() if u==v and sum(e)==d]
 return get(Q,1,6),get(Q,1,7),get(Q,0,11),get(H,1,2),get(H,1,3)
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
def check(slots,roots,anchor):
 Q,Qx,Qeta,H,Hx=database(slots,len(roots));n=len(roots);R=[];C=[]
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
for item in json.load(open('mult8-m6-sextic-rational.json')):
 A,q=item['A'],item['q'];f=A[-1];e=A[-2]
 Q=S.Poly(sum(c*T**i for i,c in enumerate(q)),T,modulus=19)
 good=(not f and Q.nth(0)!=0) or f and Q.diff().eval(f)!=0
 if not good:print('exceptional f',A,flush=True);continue
 g=[i for i in { (f+6*(e-f))%19, (f-6*(e-f))%19 } if not i or not Q.eval(i)]
 outer=[*A,*([None,None])]
 if not g:print('none',A,flush=True);continue
 for gg in g:
  B=[*A,gg,f];anchor0=max(i for i,j in enumerate(A) if j==1)
  mult={}
  for x in set(B):
   n=0;Q0=Q
   while not Q0.is_zero and not Q0.eval(x):n+=1;Q0=Q0.diff()
   mult[x]=n
  def split(i,D,L):
   if i==len(B):yield L;return
   x=B[i]
   if x==0 and i!=0:yield from split(i+1,D,L+[None])
   d=D.get(x,0)
   for j in range(min(mult[x],d+1)):yield from split(i+1,{**D,x:max(d,j+1)},L+[(x,j)])
  for L in split(0,{},[]):
   U=list(dict.fromkeys(x for x in L if x is not None));slots=tuple(U.index(x) if x is not None else None for x in L)
   if len(U)<=1:continue
   ans=check(slots,[x for x,j in U],slots[anchor0])
   print('profile',A,gg,L,ans,flush=True)
