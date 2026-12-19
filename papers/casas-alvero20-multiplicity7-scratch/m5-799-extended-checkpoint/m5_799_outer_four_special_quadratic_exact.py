from itertools import product,combinations
from math import comb
from m5_native_ring import FastExt,Field
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[7,8,9,10,11,15,16];SEEN=set()
def groups(n,k,start):
 if not n:yield [];return
 for i in range(min(start+1,k)):
  for rest in groups(n-1,k,max(start,i+1)):yield [i]+rest
for L in open('m5-799-outer-four-special-extract-fixed.log'):
 if not L.startswith('CASE '):continue
 N,qzero,*v=map(int,L.split()[1:]);G=tuple(v[:N+1]);v=v[N+1:];b,c,d,e,u,K,q0=[tuple(v[i:i+N]) for i in range(0,len(v),N)]
 if (G,b,c,d,e,u,K) in SEEN:continue
 SEEN.add((G,b,c,d,e,u,K));a=(1,)+(0,)*(N-1);z=(0,)*N
 f=Field(1,1,G);ad=f.fadd;mu=f.fmul
 def sc(n,x=a):return ad(z,x,n)
 def pw(x,j):
  r=a
  while j:
   if j&1:r=mu(r,x)
   x=mu(x,x);j//=2
  return r
 q=[z]*13;q[0]=q0;q[2]=ad(ad(ad(sc(-5,pw(c,3)),mu(e,pw(c,2)),-4),mu(c,pw(d,2)),-4),mu(mu(c,d),e),8);q[3]=ad(sc(8,pw(d,2)),mu(d,e),3);q[4]=sc(-2,e);q[5]=sc(16);q[12]=K
 q[1]=ad(ad(ad(sc(3,pw(b,4)),mu(e,pw(b,3)),7),mu(ad(pw(d,2),mu(d,e),-2),pw(b,2))),mu(b,q[2]),10)
 raw=[a,b,c,d,e,u,e];classes=list(dict.fromkeys(raw));choices=[]
 for x in classes:
  m=next((j for j in range(13) if any(__import__('functools').reduce(ad,[sc(comb(i,j),mu(q[i],pw(x,i-j))) for i in range(j,13)],z))),None)
  assert m is not None
  if any(x):assert m>=1
  positions=[i for i,v in enumerate(raw) if v==x]; choices.append([(positions,p) for p in groups(len(positions),m+int(x==z),int(x==z))])
 for parts in product(*choices):
  tags=[None]*len(raw)
  for loc,p in parts:
   for i,j in zip(loc,p):tags[i]=(raw[i],j)
  rr=[];W={}
  for i,t in enumerate(tags):
   if t==(z,0):W[ks[i]]=None;continue
   if t not in rr:rr.append(t)
   W[ks[i]]=rr.index(t)
  R=FastExt(7,K,G,precision=5);R.hasse_mark=W[7]
  R.pairs=[(i,j) for i,j in combinations(range(len(rr)),2) if rr[i][0]==rr[j][0]]
  alias=W[11]==W[16]
  if not alias:continue
  off=[10 if W[10]==W[15] else 9]+[12]*len(rr)+[11]*(len(R.pairs)+1)
  def F(V):return R.evaluation(799,W,V,[1]*len(rr),7)
  V=[R.monomial(x,0) for x,j in rr]
  if any(any(R.digit(q,j)) for q,o in zip(F(V),off) for j in range(o+1)):
   print(N,'leading', [j for x,j in tags],flush=True);continue
  for n in range(1,9):
   B=[R.digit(q,o+n) for q,o in zip(F(V),off)]; L=[]
   for j in range(len(V)):
    T=V[:];T[j]=R.add(T[j],R.monomial(a,n));L.append([R.fadd(R.digit(q,o+n),w,-1) for q,o,w in zip(F(T),off,B)])
   P,C,A=solve(R,list(map(list,zip(*L))),B)
   if len(P)!=len(V):
    if N!=1 or n!=1: raise ValueError((N,n))
    mm=[[x[0] for x in line] for line in zip(*L)]
    free=next(i for i in range(len(V)) if i not in P); ker=[0]*len(V);ker[free]=1
    for i,j in enumerate(P):ker[j]=-A[i][free][0]%19
    assert all(sum(x*y for x,y in zip(row,ker))%19==0 for row in mm)
    T=FastExt(14,K,G,precision=5);T.hasse_mark=R.hasse_mark;T.pairs=R.pairs
    V0=[T.monomial(x,0) for x,j in rr];off2=[2*x for x in off]
    def FF(V):return T.evaluation(799,W,V,[2]*len(rr),7)
    def at(V):return [T.digit(q,o+2) for q,o in zip(FF(V),off2)]
    J=[];B0=at(V0)
    for j in range(len(V0)):
     U=V0[:];U[j]=T.add(U[j],T.monomial(a,2))
     J.append([T.fadd(x,y,-1) for x,y in zip(at(U),B0)])
    Vplus=[T.add(v,T.monomial((k,),1)) for v,k in zip(V0,ker)]
    Vminus=[T.add(v,T.monomial((-k%19,),1)) for v,k in zip(V0,ker)]
    fq=[((q[0]+qm[0]-2*q0[0])*10)%19 for q,qm,q0 in zip(at(Vplus),at(Vminus),B0)]
    cols=[row+[(ff,)] for row,ff in zip(map(list,zip(*J)),fq)]
    print("KERNEL EXACT",ker,"AUG",solve(T,cols,B0),flush=True)
    break
   if C is None:print(N,'reject',alias,n,flush=True);break
   V=[R.add(x,R.monomial(w,n)) for x,w in zip(V,C)]
  else: print(N,'open',alias,raw,K,[j for x,j in tags],flush=True)
