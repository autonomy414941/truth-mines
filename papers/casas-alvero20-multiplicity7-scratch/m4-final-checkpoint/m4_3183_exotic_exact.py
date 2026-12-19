from pivot_lift_hasse_dd import HasseDDRing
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
def quadcase():
 P=(8,4,1);R=HasseDDRing(1,1,P);a=(1,0);u=(0,1);z=(0,0)
 mul=R.fmul;add=R.fadd
 c0=add(add((16,0),u,14),mul(u,u),10);c1=(9,0);c2=(17,0)
 Q=[0,16,12,0,8,7]+[0]*7+[14]
 A=B=z;inv=R.finv(c2)
 for q in Q[::-1]:
  A,B=add(B,mul(inv,mul(c1,A)),-1),add((q,0),mul(inv,mul(c0,A)),-1)
 if A!=z:
  v=add(z,mul(B,R.finv(A)),-1)
  assert add(add(mul(c2,mul(v,v)),mul(c1,v)),c0)==z
  return [(P,5,0,11,5,7,u,v)]
 else:
  assert B==z
  vv=[(i,j) for i in range(19) for j in range(19) if add(add(mul(c2,mul((i,j),(i,j))),mul(c1,(i,j))),c0)==z]
  assert len(vv)==2,vv
  return [(P,5,0,11,5,7,u,v) for v in vv]
cases=[((0,1),*t) for t in [(2,2,17,1,0,14,0),(9,9,10,6,1,6,9),(9,0,1,9,0,1,8),(0,8,1,8,12,12,12),(0,1,12,1,11,11,11),(14,13,14,0,11,1,0),(14,13,14,0,11,16,14),(10,7,1,10,7,0,7),(10,7,1,10,7,1,7),(5,0,11,5,7,0,7),(5,0,11,5,7,11,1)]]+quadcase()
for P,b,c,d,r,s,u,v in cases:
 h=len(P)-1;M=3183
 b,c,d,r,s,u,v=[(q,)+(0,)*(h-1) if isinstance(q,int) else q for q in (b,c,d,r,s,u,v)]
 T=HasseDDRing(1,1,P,precision=3);a=T.one[:h];z=T.zero[:h]
 add=T.fadd;mul=T.fmul
 def sc(k,x=a):return add(z,x,k)
 g={367:17,1455:10,3183:7}[M]
 q3=sc(-11,d);q2=add(sc(15,mul(c,d)),sc(2,mul(c,c)));q1=add(add(sc(-9,mul(b,q2)),mul(d,mul(b,b))),sc(6,mul(b,mul(b,b))))
 K=sc(g,add(add(add(sc(6),q1,7),q2,16),q3,5))
 R=ExtRing(8,K,P,precision=3)
 ks=[k for k in range(7,19) if M>>(k-7)&1]
 vl={367:[a,b,c,d,u,d,d],1455:[a,b,c,d,d,u,d,d],3183:[a,b,c,d,u,r,v,s]}[M]
 ix=list(dict.fromkeys(q for q in vl if any(q)));W={k:(ix.index(q) if any(q) else None) for k,q in zip(ks,vl)}
 R.hasse_mark=W[7];R.pairs=[]
 def F(V):return R.evaluation(M,W,V,[1]*len(ix),7)
 V=[R.monomial(q,0) for q in ix];off=[9]+[12]*len(ix)+[11];f=F(V)
 if any(any(R.digit(q,j)) for q,o in zip(f,off) for j in range(o+1)):
  print(M,h,'leading reject/mismatch', [b,c,d,r,s,u,v],flush=True);continue
 for n in range(1,5):
  B=[R.digit(q,o+n) for q,o in zip(F(V),off)]
  L=[]
  for j in range(len(V)):
   U=V[:];U[j]=R.add(U[j],R.monomial(a,n));L.append([R.fadd(R.digit(q,o+n),w,-1) for q,o,w in zip(F(U),off,B)])
  rows=list(map(list,zip(*L)));Piv,C,A=solve(R,rows,B)
  if len(Piv)!=len(ix):print(M,h,'rank',len(Piv),len(ix),C is None,flush=True);break
  if C is None:print(M,h,'reject',n,[b,c,d,r,s,u,v],flush=True);break
  V=[R.add(q,R.monomial(w,n)) for q,w in zip(V,C)]
 else:print(M,h,'open',flush=True)
