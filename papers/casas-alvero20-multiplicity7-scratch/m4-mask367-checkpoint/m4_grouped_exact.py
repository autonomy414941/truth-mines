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
for line in open('mult7-m4-threeouter-groups.log'):
 if not line.startswith('GROUP '):continue
 M,h,*x=map(int,line.split()[1:])
 if M==2255:continue
 P=tuple(x[:h+1]);x=x[h+1:];b,c,d,u,v=[tuple(x[i:i+h]) for i in range(0,len(x),h)]
 T=HasseDDRing(1,1,P,precision=3);a=T.one[:h];z=T.zero[:h]
 add=T.fadd;mul=T.fmul
 def sc(k,x=a):return add(z,x,k)
 g={367:17,1455:10,3183:7}[M]
 q3=sc(-11,d);q2=add(sc(15,mul(c,d)),sc(2,mul(c,c)));q1=add(add(sc(-9,mul(b,q2)),mul(d,mul(b,b))),sc(6,mul(b,mul(b,b))))
 K=sc(g,add(add(add(sc(6),q1,7),q2,16),q3,5))
 R=ExtRing(8,K,P,precision=3)
 ks=[k for k in range(7,19) if M>>(k-7)&1]
 vl={367:[a,b,c,d,u,d,d],1455:[a,b,c,d,d,u,d,d],3183:[a,b,c,d,u,d,v,d]}[M]
 ix=list(dict.fromkeys(q for q in vl if any(q)));W={k:(ix.index(q) if any(q) else None) for k,q in zip(ks,vl)}
 R.hasse_mark=W[7];R.pairs=[]
 def F(V):return R.evaluation(M,W,V,[1]*len(ix),7)
 V=[R.monomial(q,0) for q in ix];off=[10]+[12]*len(ix)+[11];f=F(V)
 if any(any(R.digit(q,j)) for q,o in zip(f,off) for j in range(o+1)):
  print(M,h,'leading reject/mismatch', x if h==1 else '',flush=True);continue
 for n in range(1,5):
  B=[R.digit(q,o+n) for q,o in zip(F(V),off)]
  L=[]
  for j in range(len(V)):
   U=V[:];U[j]=R.add(U[j],R.monomial(a,n));L.append([R.fadd(R.digit(q,o+n),w,-1) for q,o,w in zip(F(U),off,B)])
  rows=list(map(list,zip(*L)));Piv,C,A=solve(R,rows,B)
  if len(Piv)!=len(ix):print(M,h,'rank',len(Piv),len(ix),C is None,flush=True);break
  if C is None:print(M,h,'reject',n,flush=True);break
  V=[R.add(q,R.monomial(w,n)) for q,w in zip(V,C)]
 else:print(M,h,'open',flush=True)
