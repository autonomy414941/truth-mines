from math import comb
from itertools import product
from collections import defaultdict,Counter
from pivot_lift import Ring
from pivot_lift_dd import DDRing
from weighted_pivot import initial_forms,show
septic=(-8,-2,-3,-2,7,5,4,1)
for s in range(1,2048,2):
 a=[0]*20
 for k in range(18,1,-1):
  if k<8 or s>>(k-8)&1:a[k]=(-comb(20,k)//19-sum(comb(j,k)*a[j] for j in range(k+1,19)))%19
 if (1+sum((j-1)*a[j] for j in range(2,19)))%19:continue
 A=(comb(20,9)//19+sum(comb(k,9)*a[k] for k in range(9,19)))%19
 if not A:continue
 R=DDRing(10,A*pow(12,-1,19)%19,septic)
 z=(0,1,0,0,0,0,0);zero=(0,)*7;one=R.one[:7]
 def power(x,k):
  y=one
  while k:
   if k&1:y=R.fmul(y,x)
   k//=2;x=R.fmul(x,x)
  return y
 vs=[zero,one,(6,*zero[1:]),(8,*zero[1:])]
 vs+=[power(z,19**i) for i in range(7)]
 ks=[k for k in range(8,19) if s>>(k-8)&1]
 h,_=initial_forms(s,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),10,11,8)
 coeff=[show(h,11).get(tuple(int(i==j) for j in range(len(ks)+1)),0) for i in range(len(ks))]
 def key(t,v):
  return tuple(sum(c*vs[j][k] for c,j in zip(t,v))%19 for k in range(7))
 al=coeff[1:];m=len(al)//2;D=defaultdict(list)
 for t in product(range(11),repeat=m):D[key(al[:m],t)].append(t)
 out=Counter();bad=[]
 for u in product(range(11),repeat=len(al)-m):
  want=R.fadd(key(al[m:],u),key(coeff[:1],(1,)))
  for v in D.get(tuple(-x%19 for x in want),[]):
   t=(1,)+v+u
   # The septic factor is a single Frobenius orbit. Fix the first septic root.
   if next((j for j in t if j>=4),4)!=4:continue
   q=[i for i,x in enumerate(t) if x==3]
   for split in product((3,11),repeat=len(q)) if q else [()]:
    if split and split[0]!=3:continue
    tt=list(t)
    for i,j in zip(q,split):tt[i]=j
    U=sorted(set(tt)-{0})
    if len(U)<=1:continue
    W={k:U.index(j) if j else None for k,j in zip(ks,tt)}
    val=[vs[j if j<11 else 3] for j in U]
    R.pairs=[(U.index(3),U.index(11))] if 11 in U else []
    from mult8_singular_m1 import compare
    from mult8_m1_fast_filter import filter1
    early=filter1(R,s,ks,tt,U,vs)
    if early:out[early]+=1;continue
    try:ans=R.reject(s,W,[1]*len(U),val,[11]+[11]*len(U)+[10]*len(R.pairs),5,8)
    except StopIteration:ans=compare(R,s,W,val)
    out[str(ans[0] if isinstance(ans,tuple) else ans)]+=1
    if not ans or isinstance(ans,str) and ans!='half-reject':bad.append(tt)
 print(s,dict(out),len(bad),bad[:8],flush=True)
