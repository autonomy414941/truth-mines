import numpy as np, itertools, sys, warnings
warnings.filterwarnings('ignore')
import cvxpy as cp
import mpmath as mp
from turn3_sdp55_basic import comps
mp.mp.dps=50
def canon(s):
    n=len(s); c=[]
    for r in range(n):
        t=s[r:]+s[:r]; c.append(t); c.append(t[::-1])
    return min(c)
def setup(p):
    seqs=list(itertools.product(range(p),repeat=5))
    classes=sorted(set(canon(s) for s in seqs)); cid={c:i for i,c in enumerate(classes)}
    pairs=list(itertools.product(range(p),repeat=2))
    diag=set(cid[canon((m,b,a,a,b))] for m in range(p) for (a,b) in pairs)
    mpq=[[[cid[canon((m,P[1],P[0],Q[0],Q[1]))] for Q in pairs] for P in pairs] for m in range(p)]
    return seqs,classes,cid,pairs,diag,mpq
def Kmp(x):
    s=mp.mpf(0)
    for c in comps: s+=x[0]**(c[0]+c[5])*x[1]**c[1]*x[2]**c[2]*x[3]**c[3]*x[4]**c[4]
    return s/len(comps)
def run(l, kind, S):
    seqs,classes,cid,pairs,diag,mpq=S; p=len(l); P2=p*p
    l=[mp.mpf(v) for v in l]
    tgt=[mp.mpf(0)]*len(classes)
    cache={}
    for s in seqs:
        x=[l[i] for i in s]
        key=tuple(s)
        v=(Kmp(x)-x[0]*x[1]*x[2]*x[3]*x[4]) if kind=='E' else (x[0]**5-Kmp(x))
        tgt[cid[canon(s)]]+=v
    big=max(abs(v) for v in tgt); tgt=[v if abs(v)>mp.mpf('1e-35')*big else mp.mpf(0) for v in tgt]
    D=[[mp.sqrt(tgt[mpq[m][i][i]]) if tgt[mpq[m][i][i]]>0 else mp.mpf(0) for i in range(P2)] for m in range(p)]
    C=[cp.Variable((P2,P2),symmetric=True) for m in range(p)]; t=cp.Variable()
    terms=[[] for _ in classes]
    for m in range(p):
        for i in range(P2):
            for j in range(P2):
                k=D[m][i]*D[m][j]
                if k!=0: terms[mpq[m][i][j]].append((m,i,j,k))
    cons=[]
    for c in range(len(classes)):
        sc=max([abs(tgt[c])]+[abs(k) for *_,k in terms[c]])
        if sc==0: continue
        rhs=float(tgt[c]/sc)
        if not terms[c]:
            if c in diag:
                if rhs< -1e-12: return None,'infeas-trivial'
            elif abs(rhs)>1e-12: return None,'infeas-trivial'
            continue
        expr=sum(float(k/sc)*C[m][i,j] for (m,i,j,k) in terms[c])
        cons.append(expr<=rhs if c in diag else expr==rhs)
    for m in range(p):
        live=[i for i in range(P2) if D[m][i]>0]; dead=[i for i in range(P2) if D[m][i]==0]
        cons.append(C[m]>>0)
        for i in dead: cons.append(C[m][i,i]==0)
        if live: cons.append(C[m][np.ix_(live,live)]>>t*np.eye(len(live)))
        for i in live: cons.append(C[m][i,i]<=1)
    cons.append(t<=1)
    pr=cp.Problem(cp.Maximize(t),cons)
    try: pr.solve(solver=cp.CLARABEL)
    except Exception: return None,'error'
    return (None if t.value is None else float(t.value)), pr.status
if __name__=='__main__':
    p=int(sys.argv[1]); N=int(sys.argv[2]); kind=sys.argv[3]; seed=int(sys.argv[4])
    S=setup(p); rng=np.random.default_rng(seed)
    for k in range(N):
        l=np.sort(np.exp(rng.normal(size=p)*rng.uniform(0.3,2.0))); l=l/l.max()
        if k%4==3: l[0]=0
        tv,st=run(list(l),kind,S)
        print(np.round(l,4).tolist(),st,tv,flush=True)
