from collections import Counter
from pivot_lift_unit import UnitRing
C=Counter()
for l in open('mult7-m2-exception-candidates.out'):
 M,B,n,*v=map(int,l.split())
 if not B:continue
 ks=v[:n];r=v[n:];U=list(dict.fromkeys(x for x in r if x));W=dict(zip(ks,[U.index(x) if x else None for x in r]))
 K=(-(B%19)%19,-(B//19)%19)
 R=UnitRing(11,K,(1,0,1),precision=20);R.pairs=[];R.hasse_mark=None
 ans=R.reject(M,W,[1]*len(U),[(x%19,x//19) for x in U],[12]+[12]*len(U),26,7)
 C[(M,ans[0] if ans else 'open')]+=1
 if not ans:print('open',M,B,ks,r,flush=True)
print(dict(C),flush=True)

