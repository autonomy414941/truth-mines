import numpy as np, itertools, warnings
warnings.filterwarnings('ignore')
import cvxpy as cp
from turn3_sdp55_basic import K, canon, seqs, classes, cid, pairs, diagclass, mpq
from turn3_chalee_check import words_avg
def target(l, f):
    tgt=np.zeros(len(classes))
    for s in seqs:
        x=[l[i] for i in s]; tgt[cid[canon(s)]]+=f(x)
    return tgt
def solveG(tgt):
    G=[cp.Variable((9,9),symmetric=True) for m in range(3)]
    cert=[0]*len(classes)
    for m in range(3):
        for i in range(9):
            for j in range(9):
                cert[mpq[m][i][j]]=cert[mpq[m][i][j]]+G[m][i,j]
    cons=[G[m]>>0 for m in range(3)]
    for c in range(len(classes)):
        cons.append(cert[c]<=tgt[c] if c in diagclass else cert[c]==tgt[c])
    p=cp.Problem(cp.Minimize(sum(cp.trace(g) for g in G)),cons); p.solve(solver=cp.CLARABEL)
    return p.status,[g.value for g in G]
rng=np.random.default_rng(3)
l=np.array([0.0,0.2,1.0])
for name,f in [('E55',lambda x: K(x)-np.prod(x)),('UPPER',lambda x: x[0]**5-K(x))]:
    tgt=target(l,f)
    st,G=solveG(tgt)
    print(name,st,'min eig',[np.linalg.eigvalsh(g).min() for g in G])
    for trial in range(3):
        d=5; U=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
        lab=rng.integers(0,3,size=d); lab[:3]=[0,1,2]
        P=[U@np.diag((lab==k).astype(float))@U.conj().T for k in range(3)]
        A=sum(l[k]*P[k] for k in range(3))
        Y=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)); B=Y@Y.conj().T
        def t(s):
            M=np.eye(d,dtype=complex)
            for i in s: M=M@P[i]@B
            return np.trace(M).real
        tau={c:t(classes[c]) for c in range(len(classes))}
        lhs=sum(tgt[c]*tau[c] for c in range(len(classes)))
        if name=='E55': direct=words_avg(A,B,5,5)-np.trace(np.linalg.matrix_power(A@B,5)).real
        else: direct=np.trace(np.linalg.matrix_power(A,5)@np.linalg.matrix_power(B,5)).real-words_avg(A,B,5,5)
        certv=0
        for m in range(3):
            for i,p in enumerate(pairs):
                for j,q in enumerate(pairs):
                    certv+=G[m][i,j]*t((m,p[1],p[0],q[0],q[1]))
        print('  class-sum',lhs,'direct',direct,'gram part',certv)
