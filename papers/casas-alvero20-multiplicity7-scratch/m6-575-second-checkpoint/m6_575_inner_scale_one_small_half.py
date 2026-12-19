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
 if N not in {24,27,29,31,33,34}:continue
 k=1;K=O if False else None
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
    if len(I)!=len(V):
     if m!=1 or len(I)!=len(V)-1:
      print(N,k,'hard',m,len(I),len(V),C,raw,K,rr,ps,flush=True);break
     free=next(j for j in range(len(V)) if j not in I);ker=[Z]*len(V);ker[free]=O
     for j,u in enumerate(I):ker[u]=sc(-1,A1[j][free])
     T=ExtRing(2,O,P,precision=14);T.hasse_mark=R.hasse_mark;T.pairs=R.pairs
     VV=[T.monomial(mu(x,amp),0) for x,d in rr];off2=[x*2 for x in off]
     G=lambda V:T.evaluation(575,A,V,[2]*len(rr),7)
     at=lambda V:[T.digit(t,h+2) for t,h in zip(G(V),off2)]
     B2=at(VV);J2=[]
     for i in range(len(VV)):
      U=VV[:];U[i]=T.add(U[i],T.monomial(O,2))
      J2.append([T.fadd(s,g,-1) for s,g in zip(at(U),B2)])
     va=[T.add(v,T.monomial(x,1)) for v,x in zip(VV,ker)]
     vb=[T.add(v,T.monomial(sc(-1,x),1)) for v,x in zip(VV,ker)]
     Q=[sc(10,ad(ad(s,t),b,-2)) for s,t,b in zip(at(va),at(vb),B2)]
     S,C2,Bb=solve(T,[line+[u] for line,u in zip(map(list,zip(*J2)),Q)],B2)
     print(N,k,'quadratic',len(I),len(S),C2,raw,K,rr,ps,ker,flush=True)
     if C2 is not None:
      assert len(S)==len(I)+1 and any(C2[-1])
      roots2=[x for x in product(range(19),repeat=len(O)) if T.fmul(x,x)==C2[-1]]
      assert len(roots2)==2
      V1=[T.add(v,T.monomial(x,2)) for v,x in zip(VV,C2[:-1])]
      def at1(V,j):return [T.digit(q,o+j) for q,o in zip(G(V),off2)]
      def move(V,a,j):return [T.add(v,T.monomial(x,j)) for v,x in zip(V,a)]
      for lam in roots2:
       V1L=move(V1,[T.fmul(lam,w) for w in ker],1);Vcur=V1L
       for m1 in range(3,8):
        assert all(not any(any(x) for x in at1(Vcur,q)) for q in range(m1))
        f1=at1(Vcur,m1)
        cols=[([O if i==j else Z for i in range(len(Vcur))],m1) for j in range(len(Vcur)) if j!=free]+[(ker,m1-1)]
        J=[[T.fadd(t,b,-1) for t,b in zip(at1(move(Vcur,a,u),m1),f1)] for a,u in cols]
        I1,C1,A0=solve(T,list(map(list,zip(*J))),f1)
        if C1 is None or len(I1)!=len(Vcur):
         print('HALF',N,lam,m1,len(I1),C1,flush=True);break
        for (a,u),v in zip(cols,C1):Vcur=move(Vcur,[T.fmul(x,v) for x in a],u)
       else:print('HALF OPEN',N,lam,flush=True)
     break
    if C is None:print(N,'reject',m,flush=True);break
    V=[R.add(x,R.monomial(w,m)) for x,w in zip(V,C)]
   else:print(N,'open',raw,amp,ps,flush=True)
