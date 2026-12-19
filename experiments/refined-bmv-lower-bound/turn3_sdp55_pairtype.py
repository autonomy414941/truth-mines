# Pair-type share patterns for the (5,5) per-middle certificate. For middle m and pair (a,b)
# (path m -> b (near) -> a (far)), the type is 0 (a,b below m), N (near above, far below),
# F (far above, near below) or 2 (both above). Off-diagonal entries are allowed only between
# the listed type blocks; diagonal entries are always allowed.
import sys
from turn3_sdp55_general import setup
import turn3_sdp55_apex_rule as R
def types(P,m):
    a,b=P
    fa=[a>m] if a!=m else [False,True]
    nb=[b>m] if b!=m else [False,True]
    out=set()
    for x in fa:
        for y in nb:
            out.add({(False,False):'0',(True,False):'F',(False,True):'N',(True,True):'2'}[(x,y)])
    return out
def mk(blocks):
    B=set(tuple(sorted(b)) for b in blocks)
    def allowed(rule,m,P,Q):
        if P==Q: return True
        return any(tuple(sorted((s,t))) in B for s in types(P,m) for t in types(Q,m))
    return allowed
ALL=[('0','0'),('0','F'),('0','N'),('F','F'),('N','N'),('F','N'),('F','2'),('N','2'),('2','2')]
if __name__=="__main__":
    # usage: python3 turn3_sdp55_pairtype.py p seed N [blocks]   blocks e.g. 00,22,0N,N2,NN (default: that set)
    import numpy as np
    p=int(sys.argv[1]); S=setup(p); rng=np.random.default_rng(int(sys.argv[2]))
    spec=sys.argv[4] if len(sys.argv)>4 else '00,22,0N,N2,NN'
    blocks=[(t[0],t[1]) for t in spec.split(',')]
    R.allowed=mk(blocks)
    for k in range(int(sys.argv[3])):
        l=np.sort(np.exp(rng.normal(size=p)*rng.uniform(0.3,2.0))); l=[round(float(v),4) for v in l/l.max()]
        print(spec,'p',p,l,*R.run(l,'E',S,'x'),flush=True)
