exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0])
s=399;ks=[k for k in range(8,19) if s>>(k-8)&1]
# c=1,d=7: H9,H10,H15 same simple ratio1; H11,H16 same simple ratio7.
R=HasseDDRing(7,7);R.pairs=[];R.hasse_mark=0
rr=[(0,),(1,),(7,)];w=dict(zip(ks,[0,1,1,2,1,2]));o=[9,11,11,11,10]
try:ans=rk(R,s,w,[1]*3,rr,o,5,8)
except AssertionError:ans='need weight 14 generalized half ring'
print(ans,flush=True)
if ans=='not-singular':print(R.reject(s,w,[1]*3,rr,o,5,8),flush=True)
