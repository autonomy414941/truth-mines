from m5_native_ring import FastExt,Field
from itertools import product,combinations
from math import comb
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
def partitions(n,m,highest=0):
 if n==0:yield ();return
 for i in range(min(highest+1,m)):
  for p in partitions(n-1,m,max(highest,i+1)):yield (i,)+p
ks=[7,8,9,10,11,14,18]
for l in open('m5-2207-two-more-exception-atlas.log'):
 if not l.startswith('CASE '):continue
 j,n,*v=map(int,l.split()[1:]);P=tuple(v[:n+1]);p=v[n+1:];a,b,c,d,e,u,r,K,q0=[tuple(p[i:i+n]) for i in range(0,len(p),n)]
 f=Field(1,1,P);z=(0,)*n;o=(1,)+z[1:];ad=f.fadd;mu=f.fmul
 def sc(k,x=o):return ad(z,x,k)
 def pw(x,i):
  v=o
  for _ in range(i):v=mu(v,x)
  return v
 raw=[a,b,c,d,e,u,r];q=[q0,z,z,z,z,sc(15)]+[z]*6+[K]
 for i in range(4,0,-1):
  for k in range(i+1,6):q[i]=ad(q[i],mu(q[k],pw(raw[i],k-i)),-comb(7+k,7+i))
 vals=list(dict.fromkeys(raw));idx=[[i for i,w in enumerate(raw) if w==x] for x in vals]
 def mult(x):
  a=next(j for j in range(13) if any(__import__('functools').reduce(ad,[sc(comb(i,j),mu(q[i],pw(x,i-j))) for i in range(j,13)],z)))
  assert a>=1 or not any(x);return a
 for split in product(*(partitions(len(ids),mult(x)+int(not any(x)),int(not any(x))) for x,ids in zip(vals,idx))):
  tags=[(x,0) for x in raw]
  for ids,labs in zip(idx,split):
   for i,j1 in zip(ids,labs):tags[i]=(raw[i],j1)
  rr=list(dict.fromkeys(x for x in tags if x!=(z,0)));W={k:(rr.index(x) if x!=(z,0) else None) for k,x in zip(ks,tags)}
  R=FastExt(7,K,P,precision=5);R.hasse_mark=W[7];R.pairs=[(i,j) for i,j in combinations(range(len(rr)),2) if rr[i][0]==rr[j][0]]
  off=[8]+[12]*len(rr)+[11]*(len(R.pairs)+1)
  def F(V):return R.evaluation(2207,W,V,[1]*len(rr),7)
  V=[R.monomial(x,0) for x,y in rr]
  for m in range(1,9):
   if any(any(R.digit(q,k)) for q,a in zip(F(V),off) for k in range(a+m)):
    print(j,n,'leading',m);break
   B=[R.digit(q,a+m) for q,a in zip(F(V),off)]
   L=[]
   for i in range(len(V)):
    T=V[:];T[i]=R.add(T[i],R.monomial(o,m))
    L.append([R.fadd(R.digit(q,a+m),w,-1) for q,a,w in zip(F(T),off,B)])
   I,C,A=solve(R,list(map(list,zip(*L))),B)
   if len(I)!=len(V):
    assert m==1
    dirs=[]
    for free in range(len(V)):
     if free in I:continue
     ker=[z]*len(V);ker[free]=o
     for i,k in enumerate(I):ker[k]=sc(-1,A[i][free])
     dirs.append(ker)
    def quad(ker):
     Wp=[R.add(v,R.monomial(k,1)) for v,k in zip(V,ker)]
     Wm=[R.add(v,R.monomial(sc(-1,k),1)) for v,k in zip(V,ker)]
     return [sc(10,ad(ad(R.digit(p,a+2),R.digit(t,a+2)),R.digit(q,a+2),-2)) for p,t,q,a in zip(F(Wp),F(Wm),F(V),off)]
    QQ=[quad(ker) for ker in dirs]
    for i,jj in combinations(range(len(dirs)),2):
     QQ.append([ad(ad(x,y,-1),w,-1) for x,y,w in zip(quad([ad(x,y) for x,y in zip(dirs[i],dirs[jj])]),QQ[i],QQ[jj])])
    Ip,Cp,Ap=solve(R,[l+list(q) for l,q in zip(map(list,zip(*L)),zip(*QQ))],B)
    if len(dirs)==1 and len(Ip)==len(I):
     J=list(map(list,zip(*L)));_,v2,_=solve(R,J,QQ[0]);assert v2 is not None
     def get(k):
      V1=[R.add(R.add(v,R.monomial(sc(k,dr),1)),R.monomial(sc(k*k,d2),2)) for v,dr,d2 in zip(V,dirs[0],v2)]
      return [R.digit(y,o+3) for y,o in zip(F(V1),off)]
     cubic=[sc(8,ad(ad(a,b,-1),ad(c,d,-1),-2)) for a,b,c,d in zip(get(2),get(-2),get(1),get(-1))]
     Is,Cs,As=solve(R,[l+[c] for l,c in zip(J,cubic)],B)
     print('CUBIC',j,n,len(I),len(Is),Cs,As,dirs,v2,raw,K,split,flush=True)
    print(j,n,'quadratic',len(I),len(Ip),len(V),Cp,raw,K,split,dirs,Ap,flush=True);break
   if C is None:print(j,n,'reject',m);break
   V=[R.add(x,R.monomial(w,m)) for x,w in zip(V,C)]
  else: print(j,n,'open',raw,K,split)
