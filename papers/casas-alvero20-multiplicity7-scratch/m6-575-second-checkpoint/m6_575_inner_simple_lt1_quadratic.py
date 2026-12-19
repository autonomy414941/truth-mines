from m5_native_ring import FastExt,Field
from math import comb
from itertools import product,combinations
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
def pals(n,m,k=0):
 if n==0:yield ();return
 for i in range(min(m,k+1)):
  for z in pals(n-1,m,max(k,i+1)):yield (i,)+z
ks=[7,8,9,10,11,12,16]
for N,l in enumerate(open('m6-575-inner-profiles.log')):
 if not l.startswith('PROFILE simple ') or N in (0,2,3,4,22,23):continue
 v=list(map(int,l.split()[2:]));n=v[0];P=tuple(v[1:n+2]);v=v[n+2:];r=[tuple(v[k:k+n]) for k in range(0,len(v),n)];W,q=r[:6],r[6:]
 O=(1,)+(0,)*(n-1);Z=(0,)*n
 R=Field(1,1,P);ad,mu=R.fadd,R.fmul
 a,b,c,d,e,f=W
 def power(x,k):
  v=O
  for _ in range(k):v=mu(v,x)
  return v
 def sc(k,x=O):return ad(Z,x,k)
 match=next(((k,x,p) for k,x,p in [(2,e,-2),(3,d,1),(4,c,7),(5,b,-5)] if x!=f),None)
 if not match:print(N,'alias rejects',flush=True);continue
 k,x,coef=match;K=sc(-1,R.finv(sc(coef,power(ad(x,f,-1),k))))
 raw=W+[f]
 vals=list(dict.fromkeys(raw));ids=[[i for i,w in enumerate(raw) if w==x] for x in vals]
 def mult(x):return next(j for j in range(7) if any(__import__('functools').reduce(ad,[sc(comb(i,j),mu(q[i],power(x,i-j))) for i in range(j,7)],Z)))
 for ps in product(*(pals(len(I),mult(x)+int(not any(x)),int(not any(x))) for I,x in zip(ids,vals))):
  tag=[(x,0) for x in raw]
  for p,I in zip(ps,ids):
   for g,j in zip(p,I):tag[j]=(raw[j],g)
  if tag[0]==(Z,0):continue
  rr=list(dict.fromkeys(t for t in tag if t!=(Z,0)));A={j:(rr.index(t) if t!=(Z,0) else None) for j,t in zip(ks,tag)}
  R=FastExt(k,K,P,precision=5);R.hasse_mark=A[7];R.pairs=[(i,j) for i,j in combinations(range(len(rr)),2) if rr[i][0]==rr[j][0]]
  off=[2*k]+[6+k]*len(rr)+[5+k]*(1+len(R.pairs))
  def F(V):return R.evaluation(575,A,V,[1]*len(rr),7)
  V=[R.monomial(x,0) for x,t in rr]
  for m in range(1,8):
   if any(any(R.digit(q,g)) for q,p in zip(F(V),off) for g in range(p+m)):print(N,k,'leading',m,raw,K,ps,flush=True);break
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
    T=FastExt(2*k,K,P,precision=6);T.hasse_mark=R.hasse_mark;T.pairs=R.pairs
    VV=[T.monomial(x,0) for x,d in rr];off2=[x*2 for x in off]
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
    print(N,k,'quadratic',len(I),len(S),C2,raw,K,rr,ps,ker,flush=True);break
   if C is None:print(N,k,'reject',m,flush=True);break
   V=[R.add(x,R.monomial(w,m)) for x,w in zip(V,C)]
  else:print(N,k,'open',raw,K,ps,flush=True)
