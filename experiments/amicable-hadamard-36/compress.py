import numpy as np, itertools, sys, time, collections
from fractions import Fraction as F
import mitm, partner as P
q=3; k=4; n=k*q
vals=[-3,-1,1,3]
def circ(a): return np.array([[a[(h-g)%q] for h in range(q)] for g in range(q)])
Rc=np.array([[1 if (g+h)%q==2 else 0 for h in range(q)] for g in range(q)])  # compression of R on Z_9
def gsc(a1,a2,a3,a4):
    A1,A2,A3,A4=map(circ,(a1,a2,a3,a4)); R=Rc
    return np.block([[A1,A2@R,A3@R,A4@R],[-A2@R,A1,A4.T@R,-A3.T@R],[-A3@R,-A4.T@R,A1,A2.T@R],[-A4@R,A3.T@R,-A2.T@R,A1]])
def pafc(a): return tuple(int(np.dot(a,np.roll(a,-s))) for s in range(q))
# 1. compressed GS quads
seqs=[np.array(s) for s in itertools.product(vals,repeat=q)]
P_=[pafc(s) for s in seqs]
A1s=[np.array([1,s,-s]) for s in vals]
need=(36,0,0)
right=collections.defaultdict(list)
for i in range(len(seqs)):
    for j in range(len(seqs)):
        right[tuple(x+y for x,y in zip(P_[i],P_[j]))].append((i,j))
quads=[]
for a1 in A1s:
    p1=pafc(a1)
    for i2,a2 in enumerate(seqs):
        key=tuple(nd-x-y for nd,x,y in zip(need,p1,P_[i2]))
        for (i3,i4) in right.get(key,[]): quads.append((a1,a2,seqs[i3],seqs[i4]))
print("compressed GS quads",len(quads),flush=True)
# consistency: compress actual v=9 GS matrices
Pm=np.kron(np.eye(k,dtype=int),np.kron(np.ones((3,1),dtype=int),np.eye(3,dtype=int)))  # 36x12 : index g -> g mod 3 ; g = 3*r + c? use g mod 3
Pm=np.zeros((36,12),dtype=int)
for b in range(4):
    for g in range(9): Pm[b*9+g,b*3+g%3]=1
qs9=P.gs_quads(9,limit=200) if __name__=="__main__" or True else None
keyset=set(tuple(np.concatenate(x)) for x in quads)
bad=0
for qd in qs9[:200]:
    M=P.gs(*qd); Mc=Pm.T@M@Pm//3
    comp=[np.array([qd[i][t::3].sum() for t in range(3)]) for i in range(4)]
    if not (Mc==gsc(*comp)).all() or tuple(np.concatenate(comp)) not in keyset: bad+=1
    assert (Mc@Mc.T==36*np.eye(12,dtype=int)).all()
print("consistency failures",bad,flush=True)
# 2. typed N_c
keys=[(i,j) for i in range(k) for j in range(i,k)]
def param(typing):
    cols=[]
    for i in range(k):
        for j in range(i,k):
            t=typing[(i,j)]
            if i==j and t==1:
                for r in (0,1):
                    E=np.zeros((n,n),int)
                    for g in range(q):
                        for h in range(q):
                            if (h-g)%q in ((0,) if r==0 else (1,2)): E[i*q+g,j*q+h]=1
                    cols.append(E.ravel())
            else:
                for r in range(q):
                    E=np.zeros((n,n),int)
                    for g in range(q):
                        for h in range(q):
                            if ((h-g)%q if t==1 else (g+h)%q)==r: E[i*q+g,j*q+h]=1; E[j*q+h,i*q+g]=1
                    cols.append(E.ravel())
    return np.array(cols).T
TYP=[(1,1,2,1,2,1,1,1,1,2),(1,1,1,2,2,1,1,2,1,1),(1,2,1,1,1,1,1,2,1,2),(2,1,1,1,2,2,2,2,2,2),(2,1,1,2,2,2,1,2,1,2),(2,1,2,2,2,1,1,2,2,2)]
import sys
if len(sys.argv)>1 and sys.argv[1]=='all': TYP=list(itertools.product([1,2],repeat=10))
PH={tt:param(dict(zip(keys,tt))) for tt in TYP}
def search_N(Mc,Phi):
    S=Mc-np.eye(n,dtype=int); p=Phi.shape[1]; E=Phi.T.reshape(p,n,n)
    C=(np.einsum('ij,pjk->pik',S,E)+np.einsum('pij,jk->pik',E,S)).reshape(p,-1).T
    if not C.any(): pivc,free,X,D=[],list(range(p)),np.zeros((0,p),dtype=np.int64),1
    else: pivc,free,X,D=mitm.exact_null(C)
    d=len(free)
    if d==0: return 0,d
    cnt=0
    V=np.array(list(itertools.product(vals,repeat=d)),dtype=np.int64)  # 4^d
    if len(pivc):
        dep=V@X.T
        ok=np.all((dep%D==0),axis=1)
        dep=dep//D
        ok&=np.all(np.isin(dep,vals),axis=1)
    else: ok=np.ones(len(V),bool); dep=np.zeros((len(V),0),dtype=np.int64)
    for idx in np.nonzero(ok)[0]:
        par=np.zeros(p,dtype=np.int64); par[free]=V[idx]; par[pivc]=dep[idx]
        N=(Phi@par).reshape(n,n)
        if (N@N==36*np.eye(n,dtype=int)).all(): cnt+=1
    return cnt,d
if len(sys.argv)>1 and sys.argv[1]=='dims':
    for tt in TYP:
        ds=collections.Counter()
        for qd in quads[::97]:
            Mc=gsc(*qd); S=Mc-np.eye(n,dtype=int); Phi=PH[tt]; p=Phi.shape[1]; E=Phi.T.reshape(p,n,n)
            C=(np.einsum('ij,pjk->pik',S,E)+np.einsum('pij,jk->pik',E,S)).reshape(p,-1).T
            ds[len(mitm.exact_null(C)[1])]+=1
        print(tt,dict(ds),flush=True)
    sys.exit()
if __name__=='__main__':
    t0=time.time(); live=collections.Counter(); dmax=0; tot=0
    seen=set()
    for qi,qd in enumerate(quads):
        Mc=gsc(*qd); assert (Mc@Mc.T==36*np.eye(n,dtype=int)).all()
        for tt in TYP:
            c,d=search_N(Mc,PH[tt]); dmax=max(dmax,d)
            if c: live[tt]+=1; tot+=1
        if qi%50==0: print(qi,"quads done","%.0fs"%(time.time()-t0),"dmax",dmax,"live (quad,typing) pairs",tot,flush=True)
    print("DONE live pairs",tot,"live typings",len(live),"dmax",dmax)
    print(sorted(live.items(),key=lambda x:-x[1])[:20])
