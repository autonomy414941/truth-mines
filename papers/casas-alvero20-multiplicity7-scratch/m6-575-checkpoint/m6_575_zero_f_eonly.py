from m5_native_ring import FastExt,Field
from itertools import product
from math import comb
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[7,8,9,10,11,12,16]
for a,b,c,d in [(1,0,1,0),(1,0,18,0),(1,1,0,1)]:
 G=(16,9,9,1) if b==1 else (0,1);n=len(G)-1;R=Field(1,1,G);z=(0,)*n;o=(1,)+z[1:];ad,mu=R.fadd,R.fmul
 sc=lambda x:(x%19,)+z[1:]
 marks=(a,b,c,d);q=[0]*4+[1]
 for i in range(3,-1,-1):
  q[i]=-sum(comb(7+j,7+i)*q[j]*marks[i]**(j-i) for j in range(i+1,5))%19
 assert q[0]
 roots=[z]
 def val(x):
  a=z
  for p in q[::-1]:a=ad(mu(a,x),sc(p))
  return a
 roots.extend(x for x in product(range(19),repeat=n) if any(x) and not any(val(x)))
 assert len(roots)==5
 for f,r in product(roots,repeat=2):
  if f==r:continue
  K=sc(18);amp=mu(sc(13),R.finv(ad(r,f,-1)))
  raw=[(mu(sc(x),amp),2) for x in marks]+[(o,1),(mu(f,amp),2),(mu(r,amp),2)]
  rr=list(dict.fromkeys(t for t in raw if any(t[0])));W={k:(rr.index(t) if any(t[0]) else None) for k,t in zip(ks,raw)}
  R=FastExt(6,K,G,precision=5);R.hasse_mark=W[7];R.pairs=[]
  def F(V):return R.evaluation(575,W,V,[w for x,w in rr],7)
  V=[R.monomial(x,0) for x,w in rr];off=[8]+[12 if w==1 else 16 for x,w in rr]+[14]
  for m in range(1,7):
   if any(any(R.digit(y,j)) for y,i in zip(F(V),off) for j in range(i+m)):print(a,b,c,d,'leading',m,f,r,flush=True);break
   B=[R.digit(y,i+m) for y,i in zip(F(V),off)];J=[]
   for j in range(len(V)):
    U=V[:];U[j]=R.add(U[j],R.monomial(o,m));J.append([R.fadd(R.digit(y,i+m),w,-1) for y,i,w in zip(F(U),off,B)])
   I,C,A=solve(R,list(map(list,zip(*J))),B)
   if len(I)!=len(V):print(a,b,c,d,'rank',m,len(I),len(V),C is None,f,r,flush=True);break
   if C is None:print(a,b,c,d,'reject',m,f,r,flush=True);break
   V=[R.add(v,R.monomial(w,m)) for v,w in zip(V,C)]
  else:print(a,b,c,d,'open',f,r,flush=True)
