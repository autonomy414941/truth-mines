from itertools import product,combinations
from math import comb
from m5_native_ring import FastExt,Field
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[8,9,10,11,15,16];SEEN=set()
def groups(n,k,start):
 if not n:yield [];return
 for i in range(min(start+1,k)):
  for rest in groups(n-1,k,max(start,i+1)):yield [i]+rest
for L in open('m5-798-crit-split-r-special-atlas.log'):
 if not L.startswith('CASE '):continue
 N,qzero,*v=map(int,L.split()[1:]);G=tuple(v[:N+1]);v=v[N+1:];b,c,d,u,K,q0=[tuple(v[i:i+N]) for i in range(0,len(v),N)]
 if (G,b,c,d,u,K) in SEEN:continue
 SEEN.add((G,b,c,d,u,K));a=(1,)+(0,)*(N-1);z=(0,)*N
 f=Field(1,1,G);ad=f.fadd;mu=f.fmul
 def sc(n,x=a):return ad(z,x,n)
 def pw(x,j):
  r=a
  while j:
   if j&1:r=mu(r,x)
   x=mu(x,x);j//=2
  return r
 e=a
 q=[z]*13;q[0]=q0;q[2]=ad(ad(ad(sc(-5,pw(c,3)),pw(c,2),-4),mu(c,pw(d,2)),-4),mu(c,d),8);q[3]=ad(sc(8,pw(d,2)),d,3);q[4]=sc(-2,e);q[5]=sc(-3);q[12]=K
 q[1]=ad(ad(ad(sc(3,pw(b,4)),mu(e,pw(b,3)),7),mu(ad(pw(d,2),d,-2),pw(b,2))),mu(b,q[2]),10)
 raw=[b,c,d,e,u,e];classes=list(dict.fromkeys(raw));choices=[]
 for x in classes:
  m=next((j for j in range(13) if any(__import__('functools').reduce(ad,[sc(comb(i,j),mu(q[i],pw(x,i-j))) for i in range(j,13)],z))),None)
  assert m is not None
  if any(x):assert m>=1
  positions=[i for i,v in enumerate(raw) if v==x]; choices.append([(positions,p) for p in groups(len(positions),m+int(x==z),int(x==z))])
 for parts in product(*choices):
  tags=[None]*6
  for loc,p in parts:
   for i,j in zip(loc,p):tags[i]=(raw[i],j)
  rr=[];W={}
  for i,t in enumerate(tags):
   if t==(z,0):W[ks[i]]=None;continue
   if t not in rr:rr.append(t)
   W[ks[i]]=rr.index(t)
  R=FastExt(7,K,G,precision=5);R.hasse_mark=None
  R.pairs=[(i,j) for i,j in combinations(range(len(rr)),2) if rr[i][0]==rr[j][0]]
  anchor=next(i for i,t in enumerate(rr) if t[0]==a)
  alias=W[11]==W[16]
  if alias:continue
  off=([10 if W[10]==W[15] else 9,10] if alias else [8,9])+[12]*(len(rr)-1)+[11]*len(R.pairs)
  def F(V):
   H,*Q=R.evaluation(798,W,V,[1]*len(rr),7);Y=Q[anchor]
   return [H,R.add(Y,H,-14 if alias else -2)]+[R.add(x,Y,-1) for i,x in enumerate(Q[:len(rr)]) if i!=anchor]+Q[len(rr):]
  V=[R.monomial(x,0) for x,j in rr]
  if any(any(R.digit(q,j)) for q,o in zip(F(V),off) for j in range(o+1)):
   print(N,'leading', [j for x,j in tags],flush=True);continue
  def rescue(J,B,P,Echelon):
   if len(P)!=len(V)-1:return 'nullity '+str(len(V)-len(P))
   ff=next(i for i in range(len(V)) if i not in P); ker=[z]*len(V);ker[ff]=a
   for j,i in enumerate(P):ker[i]=R.fadd(z,Echelon[j][ff],-1)
   data=[ker]
   for k in range(2,9):
    R1=FastExt(7*k,K,G,precision=4);R1.hasse_mark=None;R1.pairs=R.pairs
    def norm(V0):
     H,*Q=R1.evaluation(798,W,V0,[k]*len(rr),7);Y=Q[anchor]
     return [H,R1.add(Y,H,-2)]+[R1.add(x,Y,-1) for i,x in enumerate(Q[:len(rr)]) if i!=anchor]+Q[len(rr):]
    V1=[R1.monomial(x,0) for x,j in rr];Z=norm(V1)
    for n,v in enumerate(data,1):V1=[R1.add(x,R1.monomial(y,n)) for x,y in zip(V1,v)]
    q=[R1.digit(R1.add(x,y,-1),k*(o+1)) for x,y,o in zip(norm(V1),Z,off)]
    _,w,_=solve(R,J,q)
    if w is None:
     J2=[r+[v] for r,v in zip(J,q)];_,w,_=solve(R,J2,B)
     if w is None:return 'projective reject '+str(k)
     return 'fractional '+str(k)+' '+str(w[-1])
    data.append(w)
   return 'degenerate through 8'
  for n in range(1,9):
   B=[R.digit(q,o+n) for q,o in zip(F(V),off)]; L=[]
   for j in range(len(V)):
    T=V[:];T[j]=R.add(T[j],R.monomial(a,n));L.append([R.fadd(R.digit(q,o+n),w,-1) for q,o,w in zip(F(T),off,B)])
   P,C,A=solve(R,list(map(list,zip(*L))),B)
   if len(P)!=len(V):print(N,'rescue',rescue(list(map(list,zip(*L))),B,P,A) if C is None and n==1 else 'first compatible',raw,K,[j for x,j in tags],flush=True);break
   if C is None:print(N,'reject',alias,n,flush=True);break
   V=[R.add(x,R.monomial(w,n)) for x,w in zip(V,C)]
  else: print(N,'open',alias,raw,K,[j for x,j in tags],flush=True)
