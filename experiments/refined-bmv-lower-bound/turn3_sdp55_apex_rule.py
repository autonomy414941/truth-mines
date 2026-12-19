# Structured-ansatz test for the (5,5) per-middle certificate: restrict which middles may carry
# off-diagonal shares (rules: all, max, min, ext = global max/min of the 5-cycle, near = local
# extremum, ranks:0134 = allowed ranks of the middle). Optional 5th argument 'exact' demands equality also on the (m,b,a,a,b) classes.
# Usage: python3 turn3_sdp55_apex_rule.py p N rule seed [exact]
import numpy as np, sys, cvxpy as cp, mpmath as mp, itertools
from turn3_sdp55_general import setup, Kmp, canon
mp.mp.dps=50
def allowed(rule,m,P,Q):
    a,b=P; c,d=Q
    if P==Q: return True
    s=[a,b,c,d]
    if rule=='max': return m>=max(s)
    if rule=='min': return m<=min(s)
    if rule=='ext': return m>=max(s) or m<=min(s)
    if rule=='nomid': # m not strictly between its two neighbours b,d
        return not (min(b,d)<m<max(b,d))
    if rule=='near': # middle's neighbours both on same side
        return (b>=m and d>=m) or (b<=m and d<=m)
    if rule.startswith('ranks:'): # e.g. ranks:0134 = middle's rank among the 5 cycle values (0 = min)
        allowed_r=set(int(ch) for ch in rule[6:])
        lo=sum(1 for v in s if v<m); hi=4-sum(1 for v in s if v>m)
        return any(r in allowed_r for r in range(lo,hi+1))
    return True
def run(l,kind,S,rule,exact=False):
    seqs,classes,cid,pairs,diag,mpq=S; p=len(l); P2=p*p
    l=[mp.mpf(v) for v in l]
    tgt=[mp.mpf(0)]*len(classes)
    for s in seqs:
        x=[l[i] for i in s]
        tgt[cid[canon(s)]]+=Kmp(x)-x[0]*x[1]*x[2]*x[3]*x[4]
    big=max(abs(v) for v in tgt); tgt=[v if abs(v)>mp.mpf('1e-35')*big else mp.mpf(0) for v in tgt]
    D=[[mp.sqrt(tgt[mpq[m][i][i]]) if tgt[mpq[m][i][i]]>0 else mp.mpf(0) for i in range(P2)] for m in range(p)]
    C=[cp.Variable((P2,P2),symmetric=True) for m in range(p)]; t=cp.Variable()
    terms=[[] for _ in classes]; zero=[]
    for m in range(p):
        for i in range(P2):
            for j in range(P2):
                k=D[m][i]*D[m][j]
                if not allowed(rule,m,pairs[i],pairs[j]):
                    if i<j: zero.append((m,i,j))
                    continue
                if k!=0: terms[mpq[m][i][j]].append((m,i,j,k))
    cons=[C[m][i,j]==0 for (m,i,j) in zero]
    for c in range(len(classes)):
        sc=max([abs(tgt[c])]+[abs(k) for *_,k in terms[c]])
        if sc==0: continue
        rhs=float(tgt[c]/sc)
        if not terms[c]:
            if (c in diag and rhs<-1e-12) or (c not in diag and abs(rhs)>1e-12): return None,'infeas-trivial'
            continue
        expr=sum(float(k/sc)*C[m][i,j] for (m,i,j,k) in terms[c])
        cons.append(expr<=rhs if (c in diag and not exact) else expr==rhs)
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
    p=int(sys.argv[1]); N=int(sys.argv[2]); rule=sys.argv[3]; seed=int(sys.argv[4]); exact=len(sys.argv)>5 and sys.argv[5]=='exact'
    S=setup(p); rng=np.random.default_rng(seed)
    for k in range(N):
        l=np.sort(np.exp(rng.normal(size=p)*rng.uniform(0.3,2.0))); l=l/l.max()
        tv,st=run(list(l),'E',S,rule,exact)
        print(rule,np.round(l,4).tolist(),st,tv,flush=True)
