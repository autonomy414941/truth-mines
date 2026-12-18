# all-even cylinders over a (float) planar all-even base Q: S subset Q x {0..H}, every fibre nonempty.
# Numeric CEGAR: classes of all candidates modulo lines / planes, clustered with tolerance.
import sys, itertools, time, math
import numpy as np
from pycryptosat import Solver
TOL=1e-6
def classes(X, key):
    K=np.array([key(x) for x in X]); lab=[]; reps=[]
    for k in K:
        for i,r in enumerate(reps):
            if np.max(np.abs(k-r))<TOL: lab.append(i); break
        else: reps.append(k); lab.append(len(reps)-1)
    return tuple(lab)
def run(Q,H,tlimit,label=''):
    pts=[np.array([q[0],q[1],float(z)]) for q in Q for z in range(H+1)]
    N=len(pts); s=Solver(threads=1); nv=[N]; added=set()
    def newvar(): nv[0]+=1; return nv[0]
    s.add_xor_clause(list(range(1,N+1)),False)
    for i in range(len(Q)): s.add_clause([i*(H+1)+z+1 for z in range(H+1)])
    s.add_clause([i*(H+1)+1 for i in range(len(Q))])
    def add(lab):
        if lab in added: return 0
        added.add(lab); cls={}
        for j,l in enumerate(lab): cls.setdefault(l,[]).append(j+1)
        occ=[]
        for vs in cls.values():
            if len(vs)==1: occ.append(vs[0]); continue
            y=newvar(); s.add_clause([-y]+vs)
            for v in vs: s.add_clause([y,-v])
            occ.append(y)
        s.add_xor_clause(occ,False); return 1
    def line_lab(d):
        d=d/np.linalg.norm(d); return classes(pts, lambda x: x-(x@d)*d)
    def plane_lab(nrm):
        nrm=nrm/np.linalg.norm(nrm); return classes(pts, lambda x: np.array([x@nrm]))
    for d in (np.array([0,0,1.0]),): add(line_lab(d))
    add(plane_lab(np.array([0,0,1.0])))
    t0=time.time(); it=0
    while time.time()-t0<tlimit:
        it+=1
        sat,sol=s.solve()
        if not sat: print(label,'H',H,'UNSAT it',it,'cons',len(added),'t %.1f'%(time.time()-t0),flush=True); return None
        idx=[j for j in range(N) if sol[j+1]]; S=[pts[j] for j in idx]
        new=0; nviol=0
        if len(S)%2: nviol+=1
        seen=[]
        for a,b in itertools.combinations(range(len(S)),2):
            d=S[b]-S[a]; d=d/np.linalg.norm(d)
            if d[np.argmax(np.abs(d))]<0: d=-d
            if any(np.max(np.abs(d-e))<1e-9 for e in seen): continue
            seen.append(d); lab=line_lab(d)
            if len(set(lab[j] for j in idx))%2: nviol+=1; new+=add(lab)
        seenn=[]
        for a,b,c in itertools.combinations(range(len(S)),3):
            nrm=np.cross(S[b]-S[a],S[c]-S[a]); L=np.linalg.norm(nrm)
            if L<1e-9: continue
            nrm=nrm/L
            if nrm[np.argmax(np.abs(nrm))]<0: nrm=-nrm
            if any(np.max(np.abs(nrm-e))<1e-9 for e in seenn): continue
            seenn.append(nrm); lab=plane_lab(nrm)
            if len(set(lab[j] for j in idx))%2: nviol+=1; new+=add(lab)
            if new>=60: break
        if nviol==0: print(label,'FOUND',[tuple(np.round(p,6)) for p in S],flush=True); return S
        if new==0: print('stuck'); return None
    print(label,'H',H,'timeout it',it,flush=True)
if __name__=='__main__':
    n=int(sys.argv[1]); J=[int(x) for x in sys.argv[2].split(',')]; H=int(sys.argv[3]); tl=float(sys.argv[4])
    Q=[(math.cos(2*math.pi*j/n),math.sin(2*math.pi*j/n)) for j in J]
    run(Q,H,tl,label='n%d J%s'%(n,J))
