from itertools import product,combinations
from m5_native_ring import FastExt,Field
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[7,8,9,10,11,15,16]
def groups(n,k,start):
 if not n:yield [];return
 for i in range(min(start+1,k)):
  for rest in groups(n-1,k,max(start,i+1)):yield [i]+rest
F0=[]
for l in open('m5-799-twoouter-exception-roots.log'):
 t,*v=l.split();v=tuple(map(int,v))
 if t=='PROFILE':F0.append((v[:4],tuple(v[5:]),{}))
 else:F0[-1][-1][v[1:]]=v[0]
for (B,C,D,K),P,roots in F0:
 N=len(P)-1;a=(1,)+(0,)*(N-1);z=(0,)*N;sc=lambda x:(x,)+z[1:]
 b,c,d=map(sc,(B,C,D));f=Field(1,1,P);K=sc(K)
 seen=set()
 def fr(x):
  y=a
  for _ in range(19):y=f.fmul(y,x)
  return y
 for u in roots:
  if u in seen:continue
  U=u
  while U not in seen:seen.add(U);U=fr(U)
  raw=[a,b,c,d,z,u,z];classes=list(dict.fromkeys(raw));choices=[]
  for x in classes:
   m=roots[x];positions=[i for i,y in enumerate(raw) if y==x];choices.append([(positions,Q) for Q in groups(len(positions),m+int(x==z),int(x==z))])
  for parts in product(*choices):
   tags=[None]*len(raw)
   for loc,p in parts:
    for i,j in zip(loc,p):tags[i]=(raw[i],j)
   rr=[];W={}
   for i,t in enumerate(tags):
    if t==(z,0):W[ks[i]]=None;continue
    if t not in rr:rr.append(t)
    W[ks[i]]=rr.index(t)
   R=FastExt(7,K,P,precision=6);R.hasse_mark=W[7];R.pairs=[(i,j) for i,j in combinations(range(len(rr)),2) if rr[i][0]==rr[j][0]]
   alias=W[11]==W[16];off=[(10 if W[10]==W[15] else 9) if alias else 8]+[12]*len(rr)+[11]*(len(R.pairs)+1)
   def F(V):return R.evaluation(799,W,V,[1]*len(rr),7)
   V=[R.monomial(x,0) for x,j in rr]
   if any(any(R.digit(q,j)) for q,o in zip(F(V),off) for j in range(o+1)):
    print(B,C,D,u,'leading',flush=True);continue
   for n in range(1,8):
    B0=[R.digit(q,o+n) for q,o in zip(F(V),off)];L=[]
    for j in range(len(V)):
     T=V[:];T[j]=R.add(T[j],R.monomial(a,n));L.append([R.fadd(R.digit(q,o+n),w,-1) for q,o,w in zip(F(T),off,B0)])
    I,X,A=solve(R,list(map(list,zip(*L))),B0)
    if len(I)!=len(V):print(B,C,D,u,'rank',alias,n,len(I),len(V),X is None,[i for x,i in tags],flush=True);break
    if X is None:print(B,C,D,u,'reject',n,flush=True);break
    V=[R.add(x,R.monomial(w,n)) for x,w in zip(V,X)]
   else:print(B,C,D,u,'open',[i for x,i in tags],flush=True)
