from pivot_lift_unit import UnitRing
from math import comb
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace('R=HasseDDRing(2*self.e,self.K,self.pol)','R=UnitRing(2*self.e,self.unit,self.pol)'))
s=399;ks=[k for k in range(8,19) if s>>(k-8)&1]
coef=[0]*20
for i in range(18,1,-1):
 if i<8 or i in ks:coef[i]=(-comb(20,i)//19-sum(comb(k,i)*coef[k] for k in range(i+1,19)))%19
g4=(comb(20,12)//19+sum(comb(k,12)*coef[k] for k in range(12,19)))%19
F=(10,6,1);R=UnitRing(1,(1,0),F)
O=(1,0);Z=(0,0);a=b=O;c=(0,1);d=(5,15)
Q=[Z]*4+[O];A=[a,b,c,d]
for i in reversed(range(4)):
 u=O
 for j in range(i+1,5):
  u=R.fmul(u,A[i]);Q[i]=R.fadd(Q[i],R.fmul(u,Q[j]),-comb(8+j,8+i))
 K=Z
for v in Q:K=R.fadd(K,v,-g4)
print('K',K,flush=True)
R=UnitRing(7,K,F);R.pairs=[];R.hasse_mark=None
W=dict(zip(ks,[0,0,1,2,1,2]));rr=[a,c,d];off=[10,11,11,11]
ans=rk(R,s,W,[1]*3,rr,off,5,8)
if ans=='not-singular':ans=R.reject(s,W,[1]*3,rr,off,5,8)
print(ans,flush=True)
