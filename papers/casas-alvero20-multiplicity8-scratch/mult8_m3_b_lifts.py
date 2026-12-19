exec(open('mult8_m3_b_profiles.py').read().split('for s in')[0])
from pivot_lift_hasse_dd import HasseDDRing
from math import comb
x,y=S.symbols('x y')
P=S.Poly(S.resultant(sum(j*x**i for i,j in enumerate(Q2)),sum(j*(y-x)**i for i,j in enumerate(Q5)),x),y,modulus=19).monic()
assert P.degree()==10 and P.is_irreducible
mod=tuple(int(P.nth(i)) for i in range(11))
U0=Ring(1,1,mod);O=U0.one[:10];Z=(0,)*10;r=(0,1)+(0,)*8
def powf(v,k):
 z=O
 while k:
  if k&1:z=U0.fmul(z,v)
  k//=2;v=U0.fmul(v,v)
 return z
beta=U0.fmul(U0.fadd(U0.fadd(r,powf(r,19**5)),O,-1),(10,*Z[1:]))
alpha=U0.fadd(r,beta,-1)
emb=[Z,O,(10,*Z[1:]),alpha,powf(alpha,19)]+[powf(beta,19**i) for i in range(5)]
for s in (183,727,1127,1591):
 ks=[k for k in range(8,19) if s>>(k-8)&1]
 coef=[0]*20
 for j in range(18,1,-1):
  if j<8 or s>>(j-8)&1:coef[j]=(-comb(20,j)//19-sum(comb(k,j)*coef[k] for k in range(j+1,19)))%19
 g3=(comb(20,11)//19+sum(comb(k,11)*coef[k] for k in range(11,19)))%19
 R=HasseDDRing(8,14*g3%19,mod)
 H,_=initial_forms(s,dict(zip(ks,range(len(ks)))),[1]*(len(ks)+1),8,9,8)
 C=[show(H,9).get(tuple(int(i==j) for j in range(len(ks)+1)),0) for i in range(len(ks))]
 n=0;left=[]
 for A in product(range(len(rs)),repeat=len(ks)-3):
  if next((j for j in A if j in (3,4)),3)!=3 or next((j for j in A if j>=5),5)!=5:continue
  v=(0,1,2,*A)
  if any(sum(c*rs[j][i] for c,j in zip(C,v))%19 for i in range(6)):continue
  idx=[i for i in range(1,len(v)) if v[i]==0]
  for w0 in product((0,10,11),repeat=len(idx)):
   tt=[10,*v[1:]]
   for i,j in zip(idx,w0):tt[i]=j
   U=sorted(set(tt)-{0});W={k:(U.index(j) if j else None) for k,j in zip(ks,tt)}
   R.pairs=[(U.index(10),U.index(11))] if 11 in U else []
   R.hasse_mark=W[8];roots=[emb[j] if j<10 else Z for j in U]
   off=[9]+[11]*len(U)+[10]*len(R.pairs)+[10]
   n+=1
   try:ans=R.reject(s,W,[1]*len(U),roots,off,4,8)
   except StopIteration:ans='singular'
   if not ans or isinstance(ans,str):left.append((tt,ans))
 print(s,n,len(left),left[:20],flush=True)
