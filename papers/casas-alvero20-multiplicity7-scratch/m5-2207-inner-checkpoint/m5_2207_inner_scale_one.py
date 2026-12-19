from itertools import product
from m5_native_ring import FastExt,Field
from pivot_lift_hasse_dd import HasseDDRing
from weighted_pivot import initial_forms
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
class ExtRing(HasseDDRing):
 def __init__(self,e,K,pol,precision):
  super().__init__(e,1,pol,precision)
  self.kappa=K
 def mul(self,a,b):
  e,d,M=self.e,self.d,self.M
  lo=[[0]*(2*d-1) for _ in range(e)];hi=[[0]*(2*d-1) for _ in range(e)]
  for i,u in enumerate(a):
   if not u:continue
   q,k=divmod(i,d)
   for j,v in enumerate(b):
    if not v:continue
    r,l=divmod(j,d);(lo if q+r<e else hi)[(q+r)%e][k+l]+=u*v
  def reduce(s):
   for j in range(2*d-2,d-1,-1):
    w=s[j]%M
    if w:
     for k,p in enumerate(self.pol[:-1]):s[j-d+k]-=w*p
   return [w%M for w in s[:d]]
  out=[]
  for a,b in zip(lo,hi):
   for j,u in enumerate(reduce(b)):
    if u:
     for k,v in enumerate(self.kappa):a[j+k]+=19*u*v
   out.extend(reduce(a))
  return tuple(out)
from itertools import combinations
ks=[7,8,9,10,11,14,18]
frames=[]
for l in open('m5-799-inner-atlas.log'):
 t,*v=l.split();v=tuple(map(int,v))
 if t=='PROFILE':
  N,sf,qzero,*y=v;P=tuple(y[:N+1]);y=y[N+1:];W=[tuple(y[i:i+N]) for i in range(0,len(y),N)];frames.append((P,sf,qzero,W,[]))
 elif t=='ROOT':frames[-1][-1].append(tuple(v[1:]))
for j,(P,sf,qzero,W,roots) in enumerate(frames):
 if qzero:continue
 n=len(P)-1;f=Field(1,1,P);z=(0,)*n;o=(1,)+z[1:];ad=f.fadd;mu=f.fmul
 e=W[-1];roots=list(dict.fromkeys(roots+[z]))
 for u,r in product(roots,repeat=2):
  h=ad(ad(ad(z,e,10),u,4),r,5)
  if not any(h):continue
  K=f.finv(h)
  raw=W+[u,r]
  rep=(14,)+z[1:]
  ids=[i for i,w in enumerate(raw) if w==rep] if not sf else []
  masks=product(range(2),repeat=max(0,len(ids)-1))
  for bits in masks:
   tags=[(x,0) for x in raw]
   for i,b in zip(ids,[0]+list(bits)):tags[i]=(raw[i],b)
   rr=list(dict.fromkeys(x for x in tags if any(x[0])));Wm={k:(rr.index(x) if any(x[0]) else None) for k,x in zip(ks,tags)}
   R=ExtRing(1,o,P,precision=14);R.hasse_mark=Wm[7];R.pairs=[(i,k) for i,k in combinations(range(len(rr)),2) if rr[i][0]==rr[k][0]]
   off=[2]+[6]*len(rr)+[5]*(len(R.pairs)+1)
   def F(V):return R.evaluation(2207,Wm,V,[1]*len(V),7)
   V=[R.monomial(mu(x,K),0) for x,b in rr]
   for m in range(1,6):
    if any(any(R.digit(q,k)) for q,a in zip(F(V),off) for k in range(a+m)):
     print(j,'leading',m,u,r,bits,flush=True);break
    B=[R.digit(q,a+m) for q,a in zip(F(V),off)];L=[]
    for i in range(len(V)):
     T=V[:];T[i]=R.add(T[i],R.monomial(o,m));L.append([R.fadd(R.digit(q,a+m),w,-1) for q,a,w in zip(F(T),off,B)])
    ps,C,A=solve(R,list(map(list,zip(*L))),B)
    if len(ps)!=len(V):print(j,'rank',m,len(ps),len(V),C is None,u,r,bits,K,flush=True);break
    if C is None:print(j,'reject',m,u,r,bits,flush=True);break
    V=[R.add(x,R.monomial(w,m)) for x,w in zip(V,C)]
   else: print(j,'open',u,r,bits,K,flush=True)
