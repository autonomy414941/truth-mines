from itertools import product
from collections import Counter
from math import comb
from m5_native_ring import FastExt
exec(open('m6_575_inner_two_scale_sigma1.py').read().split('count=Counter()')[0])
P=(1,0,1);O=(1,0);Z=(0,0);F0=Field(1,1,P);add,mul=F0.fadd,F0.fmul
def nz(x):return x!=Z
def vsc(k,x=O):return add(Z,x,k)
def finite_add(*z):
 w=Z
 for v in z:w=add(w,v)
 return w
def ss(x,j):
 z=O
 for _ in range(j):z=mul(z,x)
 return z
cases=Counter()
def scan(mode,D,b,c,e,f,r,den,u,v,S,K,F0,P,O,Z,U,V,W):
 if mode!=6:return
 add,mul=F0.fadd,F0.fmul
 def nz(x):return x!=Z
 def vsc(k,x=O):return add(Z,x,k)
 def ss(x,j):
  z=O
  for _ in range(j):z=mul(z,x)
  return z
 assert nz(K) and nz(S)
 X=[(O,u),(b,v),(c,v),(vsc(D),u),(e,v),(f,v),(r,v)]
 U0=list(dict.fromkeys((x,w) for x,w in X if nz(x)));A={j:(U0.index((x,w)) if nz(x) else None) for j,(x,w) in zip(ks,X)}
 n=len(U0);R=ExtRing(den,K,P,precision=10) if mode==6 else FastExt(den,K,P,precision=7)
 weights=[w for _,w in U0];offsQ=[den+3*u+(3-j)*v for j in range(3)]
 def mono(x,h):return R.monomial(mul(x,ss(K,h//den)),h)
 muK=F0.finv(K)
 RV=[R.monomial(x if w==u else mul(x,S),0) for x,w in U0]
 RV += [R.monomial(mul(vsc(-1,mul(W,ss(S,3))),muK),0),R.monomial(mul(mul(V,ss(S,2)),muK),0),R.monomial(mul(vsc(-1,mul(U,S)),muK),0)]
 def polval(Q,x):
  val=R.zero
  for q in reversed(Q):val=R.add(R.mul(val,x),q)
  return val
 def EV(Tv):
  x=[R.mul(t,mono(O,w)) for t,w in zip(Tv,weights)]
  aa=[R.zero]*21;aa[20]=R.one
  for j in range(18,1,-1):
   if j>=7 and not (575>>(j-7)&1):continue
   z=A.get(j);z=R.one if z is None else R.add(R.one,x[z])
   zw=R.one
   for k in range(j+1,21):
    zw=R.mul(zw,z);aa[j]=R.add(aa[j],R.mul(aa[k],zw),-comb(k,j))
  H1=R.monomial(O,den)
  for j in range(2,19):H1=R.add(H1,aa[j],j-1)
  Q=[]
  for j in range(14):
   h=R.zero
   for k in range(j+7,21):h=R.add(h,aa[k],comb(k,j+7))
   Q.append(h)
  qa=polval(Q,x[A[7]]);qd=polval(Q,x[A[10]])
  qmix=R.add(R.add(R.zero,qa,6),qd,-5)
  if mode!=5:qmix=R.add(R.mul(x[A[7]],qmix),R.mul(R.zero if A[12] is None else x[A[12]],qa),-16)
  Q[:3]=[R.mul(t,mono(O,w)) for t,w in zip(Tv[n:],offsQ)]
  zz=lambda j:R.zero if A[j] is None else x[A[j]]
  h8=polval([R.add(R.zero,Q[j],comb(j+7,8)) for j in range(1,14)],zz(8))
  h9=polval([R.add(R.zero,Q[j],comb(j+7,9)) for j in range(2,14)],zz(9))
  h7=polval([R.add(R.zero,Q[j],comb(j+7,7)) for j in range(14)],zz(7))
  return [H1,qa,qmix,h7,h8,h9]+[polval(Q,xx) for xx,w in zip(x,weights) if w==v]
 wH=den+(3*u if mode in (5,7) else den)
 wR=den+7*u+ (0 if mode==5 else u)
 off=[wH,den+6*u,wR,den+6*u,offsQ[1],offsQ[2]]+[offsQ[0]]*sum(w==v for w in weights)
 args=(mode,D,b,c,e,f,r)
 check=EV(RV)
 if any(any(R.digit(y,j)) for y,g in zip(check,off) for j in range(g+1)):
   print('LEADING',args,[next((q for q in range(g+1) if any(R.digit(y,q))),None) for y,g in zip(check,off)],off,flush=True);cases[mode,'leading']+=1;return
 for n1 in range(1,5):
  B=[R.digit(x,g+n1) for x,g in zip(EV(RV),off)];J=[]
  for j in range(len(RV)):
   uv=RV[:];uv[j]=R.add(uv[j],mono(O,n1));J.append([R.fadd(R.digit(x,g+n1),z,-1) for x,g,z in zip(EV(uv),off,B)])
  I,C,A1=solve(R,list(map(list,zip(*J))),B)
  if C is None or len(I)!=len(RV):
   status='rejected' if C is None and len(I)==len(RV) else 'partial'
   cases[mode,status]+=1
   if status!='rejected':print('PARTIAL',args,n1,len(I),len(RV),C is None,flush=True)
   break
  RV=[R.add(x,mono(z,n1)) for x,z in zip(RV,C)]
 else:print('LIVE',args,flush=True);cases[mode,'live']+=1

for A0,Az,B,C,E,G in ((1,9,-8,-3,-8,3),(7,-7,-7,-5,12,-5),(11,-5,0,0,0,-4)):
 for b,c,e,f in sorted(rows):
  if c!=f:continue
  U=vsc(10,c);V=finite_add(vsc(90,mul(b,c)),vsc(-45,ss(b,2)))
  bc=c if nz(c) else b
  W=O if not nz(bc) else finite_add(ss(bc,3),vsc(-1,mul(U,ss(bc,2))),mul(V,bc))
  fine=[Z]+[x for x in F if finite_add(ss(x,3),vsc(-1,mul(U,ss(x,2))),mul(V,x),vsc(-1,W))==Z]
  ef=add(e,f,-1);P2=finite_add(vsc(B,ss(b,2)),vsc(C,mul(b,f)),vsc(E,ss(f,2)),vsc(G,ss(ef,2)))
  for r in fine:
   rf=add(r,f,-1)
   if r!=f:
    S=vsc(-1,F0.finv(vsc(6,rf)));K=vsc(-Az)
    scan(5,A0,b,c,e,f,r,5,1,3,S,K,F0,P,O,Z,U,V,W)
   elif e!=f:
    S=mul((0,6),F0.finv(vsc(2,ef)));K=finite_add(vsc(-Az),vsc(-1,mul(P2,ss(S,2))))
    if nz(K):scan(7,A0,b,c,e,f,r,10,2,3,S,K,F0,P,O,Z,U,V,W)
   if not nz(P2):continue
   mode=6 if r!=f else 8
   den,u,v=(3,2,3) if r!=f else (6,2,3)
   sq=mul(vsc(-Az),F0.finv(P2))
   sol=[x for x in F if ss(x,2)==sq]
   if sol:
    T=F0;P1=P;O1=O;Z1=Z;S=sol[0];emb=lambda x:x
   else:
    x,y=sq;assert y
    P1=((x*x+y*y)%19,0,-2*x%19,0,1);T=Field(1,1,P1);O1=(1,0,0,0);Z1=(0,0,0,0)
    i=(-x*pow(y,-1,19)%19,0,pow(y,-1,19),0);S=(0,1,0,0)
    emb=lambda w:T.fadd((w[0],0,0,0),i,w[1])
   if mode==6:K1=T.fadd(Z1,T.finv(T.fmul(S,emb(vsc(6,rf)))),-1)
   else:
    M=add(vsc(2,mul(sq,ss(ef,2))),O,-1)
    if M==Z:continue
    K1=emb(F0.finv(M))
   scan(mode,A0,*[emb(x) for x in (b,c,e,f,r)],den,u,v,S,K1,T,P1,O1,Z1,*[emb(x) for x in (U,V,W)])
 print('COUNTS',A0,cases,flush=True)
