# Given a skew-Hadamard M=I+S of order n, decide whether a symmetric Hadamard N with SN=-NS exists (amicable partner).
import sys, itertools, subprocess, time, numpy as np
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType

def gs_quads(v, limit=None):
    """GS quadruples over Z_v: a1 skew-type, sum of PAFs = 4v delta."""
    m=(v-1)//2
    def paf(a): return tuple(int(np.dot(a,np.roll(a,-s))) for s in range(1,m+1))
    A1=[]
    for bits in itertools.product([1,-1],repeat=m):
        a=np.zeros(v,int); a[0]=1
        for i in range(1,m+1): a[i]=bits[i-1]; a[v-i]=-bits[i-1]
        A1.append(a)
    allseq=[np.array(b) for b in itertools.product([1,-1],repeat=v)]
    P=[paf(a) for a in allseq]
    # pairs (a1,a2) and (a3,a4)
    left={}
    for a in A1:
        pa=paf(a)
        for j,b in enumerate(allseq):
            key=tuple(x+y for x,y in zip(pa,P[j])); left.setdefault(key,[]).append((a,b))
    right={}
    for i in range(len(allseq)):
        for j in range(i,len(allseq)):
            key=tuple(-x-y for x,y in zip(P[i],P[j])); right.setdefault(key,[]).append((allseq[i],allseq[j]))
    out=[]
    for key,L in left.items():
        if key in right:
            for (a1,a2) in L:
                for (a3,a4) in right[key]:
                    out.append((a1,a2,a3,a4))
                    if limit and len(out)>=limit: return out
    return out

def circ(a):
    v=len(a); return np.array([[a[(j-i)%v] for j in range(v)] for i in range(v)])
def gs(a1,a2,a3,a4):
    v=len(a1); R=np.fliplr(np.eye(v,dtype=int))
    A1,A2,A3,A4=map(circ,(a1,a2,a3,a4))
    return np.block([[A1,A2@R,A3@R,A4@R],[-A2@R,A1,A4.T@R,-A3.T@R],[-A3@R,-A4.T@R,A1,A2.T@R],[-A4@R,A3.T@R,-A2.T@R,A1]])

def partner_cnf(M):
    n=len(M); S=M-np.eye(n,dtype=int)
    pool=IDPool(); cnf=CNF()
    var=lambda i,j: pool.id(('N',min(i,j),max(i,j)))
    for i in range(n):
        for j in range(i,n): var(i,j)
    cnf.append([var(0,0)])  # N -> -N symmetry
    def eq_zero(lits):
        # lits: list of literals each representing +1 when true; sum of (+-1) = 0
        from collections import Counter
        c=Counter(lits); L=[]
        for l in list(c):
            k=min(c[l],c.get(-l,0))
            if k: c[l]-=k; c[-l]-=k
        for l,w in c.items():
            for t in range(w):
                if t==0: L.append(l)
                else:
                    y=pool.id(('cp',len(cnf.clauses),l,t)); cnf.extend([[-y,l],[y,-l]]); L.append(y)
        if not L: return
        assert len(L)%2==0
        cnf.extend(CardEnc.equals(lits=L,bound=len(L)//2,vpool=pool,encoding=EncType.seqcounter).clauses)
    # linear anticommutation: (SN+NS)_{ij}=0 for i<j
    for i in range(n):
        for j in range(i+1,n):
            lits=[]
            for k in range(n):
                if S[i,k]: lits.append(int(S[i,k])*var(k,j))
                if S[k,j]: lits.append(int(S[k,j])*var(i,k))
            eq_zero(lits)
    # orthogonality of N rows
    prod={}
    def xnor(a,b):
        if a==b: return None
        key=(min(a,b),max(a,b))
        if key not in prod:
            t=pool.id(('x',)+key); prod[key]=t
            cnf.extend([[-t,-a,b],[-t,a,-b],[t,a,b],[t,-a,-b]])
        return prod[key]
    for i in range(n):
        for j in range(i+1,n):
            lits=[]; 
            for k in range(n):
                t=xnor(var(i,k),var(j,k))
                if t is None: lits.append(None)
                else: lits.append(t)
            # None means product = +1 constant
            const=sum(1 for t in lits if t is None)
            L=[t for t in lits if t is not None]
            # need const + sum(+-1 over L) = 0 -> #true = (len(L)-const)/2
            cnf.extend(CardEnc.equals(lits=L,bound=(len(L)-const)//2,vpool=pool,encoding=EncType.seqcounter).clauses)
    return cnf,var

def solve(M,tl,tag):
    cnf,var=partner_cnf(M); f=f"p_{tag}.cnf"; cnf.to_file(f)
    t=time.time()
    r=subprocess.run(["cadical","-q","-t",str(tl),f],capture_output=True,text=True)
    code=r.returncode; dt=time.time()-t
    if code==10:
        model=set()
        for line in r.stdout.splitlines():
            if line.startswith('v'): model.update(int(x) for x in line.split()[1:] if int(x)>0)
        n=len(M); N=np.array([[1 if var(i,j) in model else -1 for j in range(n)] for i in range(n)])
        ok=(N==N.T).all() and (N@N.T==n*np.eye(n,dtype=int)).all() and ((M@N.T)==(M@N.T).T).all()
        return "SAT",bool(ok),N,dt
    return {20:"UNSAT"}.get(code,"UNKNOWN"),None,None,dt
