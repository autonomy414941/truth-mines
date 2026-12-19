from itertools import combinations
from pivot_lift_hasse_dd import HasseDDRing
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace('R=HasseDDRing(2*self.e,self.K,self.pol)','R=HasseDDRing(2*self.e,self.K,self.pol,precision=20)').replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
s=447;ks=[8,9,10,11,12,13,15,16]
for A,K in [([7,None,1,7,None,1,7,1],12),([3,None,None,None,17,1,None,1],2)]:
 U=list(dict.fromkeys(a for a in A if a is not None));W=dict(zip(ks,[U.index(a) if a is not None else None for a in A]))
 R=HasseDDRing(5,K,(0,1),precision=20);R.pairs=[];R.hasse_mark=0
 off=[6]+[11]*len(U)+[10]
 x=R.evaluation(s,W,[R.monomial((u,),0) for u in U],[1]*len(U),8)
 print('A',A,'initial', [[(i,R.digit(q,i)) for i in range(o+2) if any(R.digit(q,i))] for q,o in zip(x,off)],flush=True)
 try:
  z=rk(R,s,W,[1]*len(U),[(u,) for u in U],off,8,8);print('rk',z,flush=True)
  if z=='not-singular':print('exact',R.reject(s,W,[1]*len(U),[(u,) for u in U],off,8,8),flush=True)
 except Exception as e:
  import traceback;traceback.print_exc()

