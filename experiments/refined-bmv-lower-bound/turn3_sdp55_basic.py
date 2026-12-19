import numpy as np, itertools, sys, warnings
warnings.filterwarnings('ignore')
import cvxpy as cp
from math import comb
L=5  # cycle length = number of B's = number of A's
# compositions c0..c5 of 5
comps=[c for c in itertools.product(range(6),repeat=6) if sum(c)==5]
assert len(comps)==comb(10,5)
def K(x):
    s=0.0
    for c in comps:
        s+=x[0]**(c[0]+c[5])*x[1]**c[1]*x[2]**c[2]*x[3]**c[3]*x[4]**c[4]
    return s/len(comps)
def canon(s):
    n=len(s); cands=[]
    for r in range(n):
        t=s[r:]+s[:r]; cands.append(t); cands.append(t[::-1])
    return min(cands)
seqs=list(itertools.product(range(3),repeat=5))
classes=sorted(set(canon(s) for s in seqs)); cid={c:i for i,c in enumerate(classes)}
pairs=list(itertools.product(range(3),repeat=2))
diagclass=set()
for m in range(3):
    for (a,b) in pairs: diagclass.add(cid[canon((m,b,a,a,b))])
# map (m,p,q) -> class
mpq=[[[cid[canon((m,p[1],p[0],q[0],q[1]))] for q in pairs] for p in pairs] for m in range(3)]
def solve(l,verbose=False):
    tgt=np.zeros(len(classes))
    for s in seqs:
        x=[l[i] for i in s]
        tgt[cid[canon(s)]]+=K(x)-np.prod(x)
    sc=max(abs(tgt).max(),1e-300); tgt=tgt/sc
    G=[cp.Variable((9,9),symmetric=True) for m in range(3)]
    t=cp.Variable()
    cert=[0]*len(classes)
    for m in range(3):
        for i,p in enumerate(pairs):
            for j,q in enumerate(pairs):
                c=mpq[m][i][j]; cert[c]=cert[c]+G[m][i,j]
    cons=[]
    for c in range(len(classes)):
        if isinstance(cert[c],int):
            if c in diagclass: cons.append(tgt[c]>=0)
            else: cons.append(abs(tgt[c])<=1e-12)
            continue
        if c in diagclass: cons.append(cert[c]<=tgt[c])
        else: cons.append(cert[c]==tgt[c])
    cons+=[G[m]>>t*np.eye(9) for m in range(3)]+[t<=1]
    prob=cp.Problem(cp.Maximize(t),cons)
    try: prob.solve(solver=cp.CLARABEL)
    except Exception as e: return None, str(e)
    return t.value, prob.status
if __name__=='__main__':
    print('classes',len(classes),'diag classes',len(diagclass))
    rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
    for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 10):
        l=np.sort(np.exp(rng.normal(size=3)*rng.uniform(0.2,2.5)))
        if trial%5==4: l[0]=0
        tv,st=solve(l)
        print(np.round(l,4), st, tv)
