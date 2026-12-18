# Cyclotomic lifts: T_J = {(zeta^{m_1 j}, ..., zeta^{m_r j}) : j in J} in R^{2r}.
# A generic linear image of T in R^3 is all-even iff |T| is even and, for every subspace U spanned by
# differences of T with dim U <= 2, the number of cosets of U meeting T is even.  (argument)
# Only U = span of one difference, or of two differences from a common point of T (non-collinear triple), matter.
import sys, itertools, time, cmath, math
import numpy as np
from pycryptosat import Solver
TOL=1e-7
def embed(n, ms):
    z=[cmath.exp(2j*math.pi*k/n) for k in range(n)]
    P=[]
    for j in range(n):
        v=[]
        for m in ms: c=z[(m*j)%n]; v+= [c.real,c.imag]
        P.append(np.array(v))
    return np.array(P)
def partition(P, Ubasis):
    # classes of all points modulo span(Ubasis)
    Q,_=np.linalg.qr(np.array(Ubasis).T)  # orthonormal basis of U (columns)
    R=P - (P@Q)@Q.T
    labels=[]; reps=[]
    for r in R:
        for i,s in enumerate(reps):
            if np.linalg.norm(r-s)<TOL: labels.append(i); break
        else:
            reps.append(r); labels.append(len(reps)-1)
    return tuple(labels)
def violated(P, J, maxdim=2):
    J=sorted(J); out=[]
    if len(J)%2: out.append(('size',None))
    seen=set()
    for a,b in itertools.combinations(J,2):
        lab=partition(P,[P[b]-P[a]])
        if lab in seen: continue
        seen.add(lab)
        if len(set(lab[j] for j in J))%2: out.append(('U',lab))
    for a,b,c in (itertools.combinations(J,3) if maxdim>=2 else []):
        d1=P[b]-P[a]; d2=P[c]-P[a]
        M=np.array([d1,d2]); 
        if np.linalg.matrix_rank(M,tol=1e-9)<2: continue
        lab=partition(P,[d1,d2])
        if lab in seen: continue
        seen.add(lab)
        if len(set(lab[j] for j in J))%2: out.append(('U',lab))
    return out
def search(n, ms, tlimit=60, minsize=2, verbose=False, maxdim=2):
    P=embed(n,ms)
    s=Solver(threads=1); nv=[n]; added=set()
    def newvar(): nv[0]+=1; return nv[0]
    s.add_xor_clause(list(range(1,n+1)),False)
    s.add_clause([1])  # WLOG 0 in J (rotation j->j+1 is linear on T)
    def add(lab):
        if lab in added: return False
        added.add(lab)
        cls={}
        for j,l in enumerate(lab): cls.setdefault(l,[]).append(j+1)
        occ=[]
        for vs in cls.values():
            if len(vs)==1: occ.append(vs[0]); continue
            y=newvar(); s.add_clause([-y]+vs)
            for v in vs: s.add_clause([y,-v])
            occ.append(y)
        s.add_xor_clause(occ,False); return True
    t0=time.time(); it=0
    while time.time()-t0<tlimit:
        it+=1
        sat,sol=s.solve()
        if not sat: return ('UNSAT',it,len(added))
        J=[j for j in range(n) if sol[j+1]]
        viol=violated(P,J,maxdim)
        if not viol: return ('FOUND',J)
        new=sum(1 for kind,lab in viol if kind=='U' and add(lab))
        if new==0: return ('STUCK',J)
    return ('TIMEOUT',it,len(added))
if __name__=='__main__':
    n=int(sys.argv[1]); ms=[int(x) for x in sys.argv[2].split(',')]
    print(n,ms,search(n,ms,float(sys.argv[3]) if len(sys.argv)>3 else 60),flush=True)
