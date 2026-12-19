from itertools import product
from math import comb
from pivot_lift_hasse_dd import HasseDDRing
from weighted_pivot import initial_forms
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0])
s=399;ks=[k for k in range(8,19) if s>>(k-8)&1]
coef=[0]*20
for j in range(18,1,-1):
 if j<8 or j in ks:coef[j]=(-comb(20,j)//19-sum(comb(k,j)*coef[k] for k in range(j+1,19)))%19
g4=(comb(20,12)//19+sum(comb(k,12)*coef[k] for k in range(12,19)))%19
H,_=initial_forms(s,dict(zip(ks,[0,1,2,3,4,3])),[1]*6,2,7,8)
def test(R,L,weights,H1,E):
 d=R.d;Z=(0,)*d;W={};U=[];w=[];o=[H1];R.pairs=[];R.hasse_mark=None
 for k,l,v,p in zip(ks,L,weights,E):
  if l==Z:W[k]=None;continue
  if (l,v) not in U:U.append((l,v));w.append(v);o.append(p)
  W[k]=U.index((l,v))
 roots=[l for l,v in U]
 ans=rk(R,s,W,w,roots,o,6,8)
 if ans=='not-singular':ans=R.reject(s,W,w,roots,o,6,8)
 return ans
for A,X,F in [((1,0,0,0),[(0,0),(1,0),(18,0),(0,1),(0,18)],(1,0,1)),((1,3,1,18),[(i,) for i in [0,1,3,4,18]],(0,1))]:
 for u,v in product(X,repeat=2):
  R=HasseDDRing(1,1,F);Z=(0,)*R.d;O=R.one[:R.d]
  if R.d==2 and (u[1] or v[1])==18:continue
  B=R.fadd(R.fadd(Z,O,2*A[3]),v,17)
  if any(B):
   scale=R.fmul(R.fadd(Z,O,1),R.finv(B)) # -constant = -18 =1
   L=[R.fadd(Z,scale,a) for a in A]+[R.fmul(scale,h) for h in [u,v]]
   print('all inner s=1',A,u,v,test(R,L,[1]*6,2,[5]*6),flush=True)
  elif v==R.fadd(Z,O,A[3]):
   raw=[R.fadd(Z,O,a) for a in A]+[u,Z];q=Z
   for (w,j,e),h in H.items():
    if w!=4 or j!=1:continue
    z=O
    for x,i in zip(raw,e):
     for _ in range(i):z=R.fmul(z,x)
    q=R.fadd(q,z,h)
   if q==Z:print('rho<1 degenerate',A,u,v,flush=True);continue
   K=R.finv(q) # -constant = 1
   RR=HasseDDRing(2,K[0],F) if not any(K[1:]) else None
   if RR is None:print('nonrational K',A,u,v,K,flush=True);continue
   L=raw[:5]+[v]
   print('all inner s=1/2',A,u,v,test(RR,L,[1]*6,4,[6]*6),flush=True)
 for v in X:
  R=HasseDDRing(7,-g4%19,F);Z=(0,)*R.d;O=R.one[:R.d]
  B=R.fadd(R.fadd(Z,O,A[3]),v,-1)
  if B==Z:continue
  if R.d==2 and v[1]==18:continue
  scale=R.fmul(R.fadd(Z,O,4),R.finv(B))
  L=[R.fadd(Z,scale,a) for a in A]+[O,R.fmul(scale,v)]
  print('outer H15, s=2/7',A,v,test(R,L,[2,2,2,2,1,2],9,[15,15,15,15,11,15]),flush=True)
