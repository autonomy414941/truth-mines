from itertools import product
from pivot_lift_hasse_dd import HasseDDRing
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0])
s=1103;ks=[k for k in range(8,19) if s>>(k-8)&1]
def test(R,L,off):
 d=R.d;Z=(0,)*d;U=sorted(set(L)-{Z});W={k:(U.index(i) if i in U else None) for k,i in zip(ks,L)}
 R.pairs=[];R.hasse_mark=None
 o=[off[0]]+[off[1]]*len(U)
 ans=rk(R,s,W,[1]*len(U),U,o,5,8)
 if ans=='not-singular':ans=R.reject(s,W,[1]*len(U),U,o,5,8)
 return ans
print('half',test(HasseDDRing(2,12),[(i,) for i in (1,3,1,18,18,18)],(4,6)),flush=True)
for A,X,F in [((1,0,0,0),[(0,0),(1,0),(18,0),(0,1),(0,18)],(1,0,1)),((1,3,1,18),[(i,) for i in [0,1,3,4,18]],(0,1))]:
 R=HasseDDRing(1,1,F);Z=(0,)*R.d;O=R.one[:R.d]
 for u,v in product(X,repeat=2):
  if R.d==2 and (u[1] or v[1])==18:continue
  B=R.fadd(R.fadd(R.fadd(Z,O,9*A[3]),u,15),v,14)
  if B==Z:continue
  scale=R.fadd(Z,R.finv(B),-1)
  L=[R.fadd(Z,scale,a) for a in A]+[R.fmul(scale,h) for h in [u,v]]
  print(A,u,v,test(R,L,(2,5)),flush=True)
