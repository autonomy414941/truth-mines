from itertools import product
from collections import Counter
from pivot_lift_hasse_dd import HasseDDRing
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace('R=HasseDDRing(2*self.e,self.K,self.pol)','R=HasseDDRing(2*self.e,self.K,self.pol,precision=20)').replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
s=447;ks=[8,9,10,11,12,13,15,16];C=Counter()
for l in open('mult8-m6-fz-outer-rational-fields.out'):
 n,*v=map(int,l.split());F=tuple(v[:n+1]);d=tuple(v[n+1:2*n+1]);g=tuple(v[2*n+1:]);Z=(0,)*n
 put=lambda x:(x,)+Z[1:]
 R=HasseDDRing(5,13,F,precision=20);R.pairs=[];R.hasse_mark=0
 for f,y in product([None,Z],repeat=2):
  for g0 in ([None,Z] if g==Z else [g]):
   A=[put(12),put(12),put(12),d,put(1),f,g0,y]
   U=list(dict.fromkeys(a for a in A if a is not None));W=dict(zip(ks,[U.index(a) if a is not None else None for a in A]))
   offs=[6]+[11]*len(U)+[10]
   h=rk(R,s,W,[1]*len(U),U,offs,7,8)
   if h=='not-singular':h=R.reject(s,W,[1]*len(U),U,offs,7,8)
   good=isinstance(h,tuple) and (isinstance(h[0],int) and isinstance(h[1],tuple) or h==(1,2) or h[0]=='half-next' and h[1]==2)
   C[(n,good)]+=1
   if not good:print('open',n,g,A,h,flush=True)
 print('factor end',n,g,dict(C),flush=True)

