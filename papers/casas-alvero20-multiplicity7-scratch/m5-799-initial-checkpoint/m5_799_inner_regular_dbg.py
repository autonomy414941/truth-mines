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
ks=[7,8,9,10,11,15,16];H,_=initial_forms(799,dict(zip(ks,range(len(ks)))),[1]*8,8,12,7)
frames=[]
for l in open('m5-799-inner-atlas.log'):
 t,*v=l.split();v=tuple(map(int,v))
 if t=='PROFILE':
  N,sf,qzero,*y=v;P=tuple(y[:N+1]);y=y[N+1:];W=[tuple(y[i:i+N]) for i in range(0,len(y),N)];frames.append((P,sf,qzero,W,[]))
 elif t=='ROOT':frames[-1][-1].append(tuple(v[1:]))
for j,(P,sf,qzero,W,roots) in enumerate(frames):
 if not sf or qzero:continue
 N=len(P)-1;f=Field(1,1,P);z=(0,)*N;a=(1,)+z[1:];ad=f.fadd;mu=f.fmul
 sc=lambda n:(n%19,)+z[1:]
 def pw(x,k):
  y=a
  for _ in range(k):y=mu(y,x)
  return y
 d,e=W[-2:]
 def ev(V,w):
  v=z
  for (n,p,ex),coef in H.items():
   if n!=w or p!=1 or ex[-1]:continue
   y=a
   for x,k in zip(V,ex):y=mu(y,pw(x,k))
   v=ad(v,y,coef)
  return v
 modes=[]
 for u in roots:
  V=W+[u,e];den=2
  h2=ev(V,10)
  if not any(h2):
   assert u==d
   h2=ev(V,11);den=3
  assert any(h2)
  modes.append((str(den),den,f.finv(h2),[(x,1) for x in V],den+(2 if den==2 else 3)))
 for r in roots:
  if r==e:continue
  V=W+[a,r];amp=mu(sc(4),f.finv(ad(e,r,-1)))
  modes.append(('mixed',7,sc(3),[(mu(x,amp),2) if i!=5 else (a,1) for i,x in enumerate(V)],9))
  for u in roots:
   V=W+[u,r];h=ev(V,9);assert any(h)
   modes.append(('1',1,f.finv(h),[(x,1) for x in V],2))
 for mode,den,K,raw,h0 in modes:
  if mode!='1':continue
  rr=list(dict.fromkeys(x for x in raw if any(x[0])));Wm={k:(rr.index(q) if any(q[0]) else None) for k,q in zip(ks,raw)}
  R=ExtRing(den,K,P,precision=14) if den==1 else FastExt(den,K,P,precision=7);R.hasse_mark=Wm[7];R.pairs=[]
  E0=den+5 if mode!='mixed' else 17
  off=[h0]+[(12 if mode=='mixed' and w==1 else E0) for x,w in rr]+[E0-(2 if mode=='mixed' else 1)]
  def F(V):return R.evaluation(799,Wm,V,[w for x,w in rr],7)
  V=[R.monomial(x,0) for x,w in rr]
  if any(any(R.digit(q,n)) for q,o in zip(F(V),off) for n in range(o+1)):
   print(j,mode,'leading',raw,K,[(i,k,R.digit(q,k)) for i,(q,o) in enumerate(zip(F(V),off)) for k in range(o+1) if any(R.digit(q,k))],flush=True);break
  for n in range(1,6):
   B=[R.digit(q,o+n) for q,o in zip(F(V),off)];L=[]
   for i in range(len(V)):
    T=V[:];T[i]=R.add(T[i],R.monomial(a,n));L.append([R.fadd(R.digit(q,o+n),w,-1) for q,o,w in zip(F(T),off,B)])
   Ps,C,A=solve(R,list(map(list,zip(*L))),B)
   if len(Ps)!=len(V):print(j,mode,'rank',n,len(Ps),len(V),C is None,raw,K,flush=True);break
   if C is None:print(j,mode,'reject',n,flush=True);break
   V=[R.add(x,R.monomial(w,n)) for x,w in zip(V,C)]
  else:print(j,mode,'open',raw,K,flush=True)
