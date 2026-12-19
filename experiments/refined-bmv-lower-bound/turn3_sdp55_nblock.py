# n-block share patterns for the (5,5) per-middle certificate. For a middle value x, a pair P=(a,b)
# has n(P) = number of its two values above x; an entry (P,Q) has middle rank 4-n(P)-n(Q).
# Patterns: diag = blocks (0,0),(1,1),(2,2); no02 = all blocks except (0,2).
# Usage: python3 turn3_sdp55_nblock.py diag,no02 p   (p = 4 or 5; fixed test spectra)
import sys, numpy as np
from turn3_sdp55_general import setup
import turn3_sdp55_apex_rule as R
def nr(P,m):
    return sum(1 for v in P if v>m), sum(1 for v in P if v>=m)
def mk(allowedpairs):
    def allowed(rule,m,P,Q):
        if P==Q: return True
        a0,a1=nr(P,m); b0,b1=nr(Q,m)
        return any((i,j) in allowedpairs or (j,i) in allowedpairs for i in range(a0,a1+1) for j in range(b0,b1+1))
    return allowed
if __name__=="__main__":
    p=int(sys.argv[2]); S=setup(p)
    spectra={4:[[0.031,0.3907,0.4516,1.0],[0.1245,0.2942,0.5915,1.0]],
             5:[[0.2443,0.3245,0.6549,0.8447,1.0],[0.0298,0.0445,0.083,0.776,1.0],[0.5277,0.6523,0.831,0.9427,1.0]]}[p]
    for name in sys.argv[1].split(','):
        AP={'diag':{(0,0),(1,1),(2,2)},'diag+02':{(0,0),(1,1),(2,2),(0,2)},'tri':{(0,0),(0,1),(1,2),(2,2)},
            'tri+11':{(0,0),(0,1),(1,1),(1,2),(2,2)},'no02':{(0,0),(0,1),(1,1),(1,2),(2,2)}}[name]
        R.allowed=mk(AP)
        for l in spectra:
            print(name,'p',p,l,*R.run(l,'E',S,'x'),flush=True)
