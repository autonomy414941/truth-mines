import itertools
from fractions import Fraction as F
def ok(K):
    if sorted(K)==sorted(-k for k in K): return False
    # extreme same-sign ratio: maximize |k|/(|k|-|k'|) over same-sign pairs |k'|<|k|
    best=None; cnt={}
    for k in K:
        for k2 in K:
            if k!=k2 and (k>0)==(k2>0) and abs(k2)<abs(k):
                lam=F(abs(k),abs(k)-abs(k2))
                cnt[lam]=cnt.get(lam,0)+1
    if not cnt: return True
    lam=max(cnt); return cnt[lam]%2==0
cands=[]
vals=[v for v in range(-9,10) if v!=0]
for K in itertools.combinations(vals,4):
    if max(abs(k) for k in K)>9: continue
    import math
    g=0
    for k in K: g=math.gcd(g,abs(k))
    if g!=1: continue
    if K[0]<0 and abs(K[0])>abs(K[-1]): continue  # sign normalization: largest abs positive
    if ok(K): cands.append(K)
print(len(cands))
import random; random.seed(1); random.shuffle(cands)
for K in cands[:60]: print(','.join(map(str,K)))
