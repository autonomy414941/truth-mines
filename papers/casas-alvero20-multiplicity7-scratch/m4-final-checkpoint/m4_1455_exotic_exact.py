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
data=[(2, 2, 17, 17, 2, 0, 17), (2, 2, 17, 14, 2, 14, 14), (2, 2, 17, 14, 14, 1, 0), (14, 13, 14, 16, 14, 11, 14), (10, 7, 1, 10, 7, 0, 10), (9, 9, 10, 0, 10, 6, 0), (9, 9, 10, 0, 10, 6, 1), (9, 9, 10, 6, 9, 6, 9), (9, 9, 10, 9, 6, 0, 6), (16, 16, 0, 13, 1, 0, 13), (9, 0, 1, 9, 1, 8, 9), (5, 0, 11, 1, 11, 7, 0), (1, 0, 16, 0, 6, 16, 16), (1, 1, 18, 1, 7, 0, 18)]
for b,c,d,r,t,y,u in data:
 P=(0,1);M=1455;h=1;b,c,d,r,t,y,u=map(lambda x:(x,), (b,c,d,r,t,y,u))
 T=HasseDDRing(1,1,P,precision=3);a=T.one[:h];z=T.zero[:h]
 add=T.fadd;mul=T.fmul
 def sc(k,x=a):return add(z,x,k)
 g={367:17,1455:10,3183:7}[M]
 q3=sc(-11,d);q2=add(sc(15,mul(c,d)),sc(2,mul(c,c)));q1=add(add(sc(-9,mul(b,q2)),mul(d,mul(b,b))),sc(6,mul(b,mul(b,b))))
 K=sc(g,add(add(add(sc(6),q1,7),q2,16),q3,5))
 R=ExtRing(8,K,P,precision=3)
 ks=[k for k in range(7,19) if M>>(k-7)&1]
 vl=[a,b,c,d,r,u,t,y]
 ix=list(dict.fromkeys(q for q in vl if any(q)));W={k:(ix.index(q) if any(q) else None) for k,q in zip(ks,vl)}
 R.hasse_mark=W[7];R.pairs=[]
 def F(V):return R.evaluation(M,W,V,[1]*len(ix),7)
 V=[R.monomial(q,0) for q in ix];off=[9]+[12]*len(ix)+[11];f=F(V)
 if any(any(R.digit(q,j)) for q,o in zip(f,off) for j in range(o+1)):
  print(M,h,'leading reject/mismatch', [b,c,d,r,t,y,u],flush=True);continue
 for n in range(1,5):
  B=[R.digit(q,o+n) for q,o in zip(F(V),off)]
  L=[]
  for j in range(len(V)):
   U=V[:];U[j]=R.add(U[j],R.monomial(a,n));L.append([R.fadd(R.digit(q,o+n),w,-1) for q,o,w in zip(F(U),off,B)])
  rows=list(map(list,zip(*L)));Piv,C,A=solve(R,rows,B)
  if len(Piv)!=len(ix):print(M,h,'rank',len(Piv),len(ix),C is None,flush=True);break
  if C is None:print(M,h,'reject',n,[b,c,d,r,t,y,u],flush=True);break
  V=[R.add(q,R.monomial(w,n)) for q,w in zip(V,C)]
 else:print(M,h,'open',flush=True)
