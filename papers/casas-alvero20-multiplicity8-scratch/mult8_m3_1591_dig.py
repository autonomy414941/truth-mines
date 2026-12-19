from pivot_lift_hasse_dd import HasseDDRing
from math import comb
s=1591;ks=[k for k in range(8,19) if s>>(k-8)&1]
coef=[0]*20
for i in range(18,1,-1):
 if i<8 or i in ks:coef[i]=(-comb(20,i)//19-sum(comb(k,i)*coef[k] for k in range(i+1,19)))%19
g3=(comb(20,11)//19+sum(comb(k,11)*coef[k] for k in range(11,19)))%19
def setup(b,c):
 q2=-11*c;q1=-10*q2*b-55*b*b;q0=-9*q1-45*q2-165
 return (-(1+q2+q1+q0)*g3)%19
def simple(b,c,L):
 K=setup(b,c);R=HasseDDRing(8,K);R.pairs=[];R.hasse_mark=None
 U=sorted(set(L)-{0});W={k:U.index(t) if t else None for k,t in zip(ks,L)}
 try:print(b,c,L,R.reject(s,W,[1]*len(U),[(u,) for u in U],[9]+[11]*len(U),6,8),flush=True)
 except StopIteration:print(b,c,L,'singular',flush=True)
simple(15,1,[1,15,1,13,13,11])
for v in (0,1,7,18):simple(1,18,[1,1,18,v,1,7])
