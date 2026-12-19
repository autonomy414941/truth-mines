from itertools import combinations
from math import comb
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
def pals(n,m,k=0):
 if n==0:yield ();return
 for i in range(min(m,k+1)):
  for z in pals(n-1,m,max(k,i+1)):yield (i,)+z
ks=[7,8,9,10,11,12,16]

frames=[]
for l in open('m6-575-inner-atlas.log'):
 v=l.split()
 if v[0]=='PROFILE':
  N=int(v[1]);tag=v[2];n=int(v[3]);w=list(map(int,v[4:]));P=tuple(w[:n+1]);w=w[n+1:];V=[tuple(w[j:j+n]) for j in range(0,len(w),n)]
  frames.append((N,tag,n,P,V[:6],V[6:],[]))
 elif v[0]=='ROOT':
  N,*x=map(int,v[1:]);assert N==frames[-1][0];frames[-1][-1].append(tuple(x))
for N,tag,n,P,W,q,roots in frames:
 O=(1,)+(0,)*(n-1);Z=(0,)*n
 T=Field(1,1,P);ad,mu=T.fadd,T.fmul;a,b,c,d,e,f=W
 def power(x,k):
  v=O
  for _ in range(k):v=mu(v,x)
  return v
 def sc(k,x=O):return ad(Z,x,k)
 for r in roots:
  if r==f:continue
  amp=sc(-1,T.finv(sc(6,ad(r,f,-1))))
  raw=W+[r]
  vals=list(dict.fromkeys(raw));ids=[[i for i,w in enumerate(raw) if w==x] for x in vals]
  def mult(x):return next(j for j in range(7) if any(__import__('functools').reduce(ad,[sc(comb(i,j),mu(q[i],power(x,i-j))) for i in range(j,7)],Z)))
  for ps in product(*(pals(len(I),mult(x)+int(not any(x)),int(not any(x))) for I,x in zip(ids,vals))):
   tag=[(x,0) for x in raw]
   for p,I in zip(ps,ids):
    for g,j in zip(p,I):tag[j]=(raw[j],g)
   if tag[0]==(Z,0):continue
   rr=list(dict.fromkeys(t for t in tag if t!=(Z,0)));A={j:(rr.index(t) if t!=(Z,0) else None) for j,t in zip(ks,tag)}
   R=ExtRing(1,O,P,precision=14);R.hasse_mark=A[7];R.pairs=[(i,j) for i,j in combinations(range(len(rr)),2) if rr[i][0]==rr[j][0]]
   off=[2]+[7]*len(rr)+[6]*(1+len(R.pairs))
   def F(V):return R.evaluation(575,A,V,[1]*len(rr),7)
   V=[R.monomial(mu(x,amp),0) for x,t in rr]
   for m in range(1,6):
    if any(any(R.digit(q,g)) for q,p in zip(F(V),off) for g in range(p+m)):print(N,'leading',m,raw,amp,ps,flush=True);break
    B=[R.digit(q,p+m) for q,p in zip(F(V),off)]
    J=[]
    for j in range(len(V)):
     U=V[:];U[j]=R.add(U[j],R.monomial(O,m));J.append([R.fadd(R.digit(q,p+m),b,-1) for q,p,b in zip(F(U),off,B)])
    I,C,A1=solve(R,list(map(list,zip(*J))),B)
    if len(I)!=len(V):print(N,'rank',m,len(I),len(V),C is None,raw,amp,rr,ps,flush=True);break
    if C is None:print(N,'reject',m,flush=True);break
    V=[R.add(x,R.monomial(w,m)) for x,w in zip(V,C)]
   else:print(N,'open',raw,amp,ps,flush=True)
