from collections import Counter
from pivot_lift import Ring
C=Counter()
for l in open('mult7-shallow-jet-candidates.out'):
 M,K,n,*v=map(int,l.split());ks=v[:n];r=v[n:]
 U=list(dict.fromkeys(x for x in r if x));W=dict(zip(ks,[U.index(x) if x else None for x in r]))
 R=Ring(12,K,(1,0,1),precision=20)
 ans=R.reject(M,W,[1]*len(U),[(x%19,x//19) for x in U],[13]+[12]*len(U),35,7)
 C[ans[0] if ans else 'open']+=1
 if not ans:print('open',M,K,ks,r,flush=True)
print(dict(C),flush=True)

