import numpy as np, itertools, sys, warnings
warnings.filterwarnings('ignore')
import cvxpy as cp
import mpmath as mp
from turn3_sdp55_basic import canon, seqs, classes, cid, pairs, diagclass, mpq, comps
mp.mp.dps=50
def Kmp(x):
    s=mp.mpf(0)
    for c in comps: s+=x[0]**(c[0]+c[5])*x[1]**c[1]*x[2]**c[2]*x[3]**c[3]*x[4]**c[4]
    return s/len(comps)
def target(l, kind='E'):
    l=[mp.mpf(v) for v in l]
    tgt=[mp.mpf(0)]*len(classes)
    for s in seqs:
        x=[l[i] for i in s]
        if kind=='E': v=Kmp(x)-x[0]*x[1]*x[2]*x[3]*x[4]
        else: v=x[0]**5-Kmp(x)
        tgt[cid[canon(s)]]+=v
    return tgt
def solve(tgt, rtol=mp.mpf('1e-35')):
    big=max(abs(v) for v in tgt)
    tgt=[v if abs(v)>rtol*big else mp.mpf(0) for v in tgt]
    D=[]
    for m in range(3):
        D.append([mp.sqrt(tgt[mpq[m][i][i]]) if tgt[mpq[m][i][i]]>0 else mp.mpf(0) for i in range(9)])
    C=[cp.Variable((9,9),symmetric=True) for m in range(3)]
    t=cp.Variable()
    # per class: list of (m,i,j,coef)
    terms=[[] for _ in classes]
    for m in range(3):
        for i in range(9):
            for j in range(9):
                terms[mpq[m][i][j]].append((m,i,j,D[m][i]*D[m][j]))
    cons=[]
    for c in range(len(classes)):
        sc=max([abs(tgt[c])]+[abs(k) for (_,_,_,k) in terms[c]])
        if sc==0: continue
        expr=sum(float(k/sc)*C[m][i,j] for (m,i,j,k) in terms[c] if k!=0) if any(k!=0 for *_,k in terms[c]) else 0
        rhs=float(tgt[c]/sc)
        if c in diagclass:
            cons.append(expr<=rhs) if not isinstance(expr,int) else None
            if isinstance(expr,int) and rhs< -1e-12: return None,'infeasible-trivial'
        else:
            if isinstance(expr,int):
                if abs(rhs)>1e-12: return None,'infeasible-trivial c=%s'%(classes[c],)
            else: cons.append(expr==rhs)
    for m in range(3):
        live=[i for i in range(9) if D[m][i]>0]
        dead=[i for i in range(9) if D[m][i]==0]
        cons.append(C[m]>>0)
        for i in dead: cons.append(C[m][i,i]==0)
        if live: cons.append(C[m][np.ix_(live,live)]>>t*np.eye(len(live)))
        for i in live: cons.append(C[m][i,i]<=1)
    cons.append(t<=1)
    p=cp.Problem(cp.Maximize(t),cons)
    try: p.solve(solver=cp.CLARABEL)
    except Exception as e: return None,'error'
    return (None if t.value is None else float(t.value)), p.status
if __name__=='__main__':
    for x in [0.01,0.003,0.002,0.0012,0.001,0.0005,0.0001]:
        l=[0,2*x,1]
        tu,su=solve(target(l,'U')); te,se=solve(target(l,'E'))
        print('x',x,'UPPER',su,tu,'| E55',se,te,flush=True)
