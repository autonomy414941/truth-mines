from itertools import product
from collections import Counter
from weighted_pivot import initial_forms
from mult7_fast_field import HasseDDRing
f=open('mult7-m3-shallow-fields.out');d,*P=map(int,next(f).split());z=(0,)*d;o=(1,*z[1:]);R=HasseDDRing(1,1,P)
roots=[z,o]+[p for l in f if (p:=tuple(map(int,l.split())))!=o]
assert len(roots)==13
for M in (1313,1317):
 ks=[k for k in range(7,19) if M>>(k-7)&1];n=len(ks)
 H,E=initial_forms(M,{k:i for i,k in enumerate(ks)},[1]*(n+1),9,12,7)
 def weights(D,W,k):return [D.get((W,1,tuple(int(i==j)+k*int(i==n) for i in range(n+1))),0) for j in range(n)]
 a,b=weights(H,10,0),weights(E,11,1);C=Counter();shapes=set();bd=set()
 print(M,ks,a,b,flush=True)
 for t in product(range(13),repeat=n-1):
  p=(1,*t);v=[roots[i] for i in p]
  if any(sum(c*r[k] for c,r in zip(a,v))%19 for k in range(d)):continue
  L=tuple(sum(c*r[k] for c,r in zip(b,v))%19 for k in range(d))
  w=[0];s=[]
  for i in p:
   if i not in w:w.append(i)
   s.append(w.index(i))
  cap='boundary' if any(L) else 'interval'
  C[cap]+=1
  if any(L):bd.add(tuple(s));print('boundary',M,*p,flush=True)
  else:shapes.add(tuple(s));print('interval',M,*p,flush=True)
 print(M,'counts',dict(C),'boundary-shapes',sorted(bd),'interval-shapes',sorted(shapes),flush=True)
