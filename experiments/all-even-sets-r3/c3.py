# C3-invariant all-even CEGAR search: S subset of [-R,R]^3 invariant under (x,y,z)->(y,z,x)
import sys, itertools, time, random
from pycryptosat import Solver
from cegar import prim, cross, dot, odd_constraints
def rot(p): return (p[1],p[2],p[0])
def canon_dir(d):
    return min(prim(d), prim(rot(d)), prim(rot(rot(d))))
class C3Search:
    def __init__(self, R, threads=1, minorb=0):
        self.pts=list(itertools.product(range(-R,R+1),repeat=3))
        self.orb={}; self.nv=0; reps=[]
        for p in self.pts:
            if p in self.orb: continue
            self.nv+=1
            for q in (p,rot(p),rot(rot(p))): self.orb[q]=self.nv
            reps.append(p)
        self.norb=self.nv
        self.s=Solver(threads=threads); self.added=set()
        # size parity: sum over points
        from collections import Counter
        C=Counter(self.orb[p] for p in self.pts)
        self.s.add_xor_clause([v for v,m in C.items() if m%2], False)
        self.s.add_clause(list(range(1,self.norb+1)))
        # exclude sets with a half-turn? (Jain: impossible) -- not encoded; fine
    def newvar(self):
        self.nv+=1; return self.nv
    def add_partition(self,key):
        cls={}
        for p in self.pts: cls.setdefault(key(p),set()).add(self.orb[p])
        occ=[]; cnt={}
        for c,vs in cls.items():
            vs=sorted(vs)
            if len(vs)==1: occ.append(vs[0]); continue
            y=self.newvar()
            self.s.add_clause([-y]+vs)
            for v in vs: self.s.add_clause([y,-v])
            occ.append(y)
        # XOR over occupancy literals; duplicates cancel, handle via counting
        from collections import Counter
        C=Counter(occ); lits=[v for v,m in C.items() if m%2]
        if lits: self.s.add_xor_clause(lits, False)
        else: pass
    def add(self,c):
        kind,v=c
        if kind!='size': c=(kind,canon_dir(v))
        if c in self.added: return False
        self.added.add(c)
        kind,v=c
        if kind=='line': self.add_partition(lambda p,d=v: cross(p,d))
        elif kind=='plane': self.add_partition(lambda p,n=v: dot(p,n))
        return True
LINESONLY=False
def run(R, tlimit, seed=0):
    random.seed(seed)
    srch=C3Search(R)
    t0=time.time()
    for n in [(1,0,0),(1,1,0),(1,-1,0),(1,1,1),(1,1,-1),(1,2,0),(1,-2,0)]:
        srch.add(('line',n))
        if not LINESONLY: srch.add(('plane',n))
    from lae import atmost
    atmost(srch.s,[-v for v in range(1,srch.norb+1)],srch.norb-4,srch.newvar)  # at least 4 orbits (|S|>=10)
    it=0
    while time.time()-t0<tlimit:
        it+=1
        sat,sol=srch.s.solve()
        if not sat:
            print('R',R,'UNSAT it',it,'cons',len(srch.added),'t %.1f'%(time.time()-t0),flush=True); return None
        S=[p for p in srch.pts if sol[srch.orb[p]]]
        viol,nv=odd_constraints(S,maxret=80,planes=not LINESONLY)
        if LINESONLY:
            viol=[c for c in viol if c[0]!='plane']; nv=len(viol)
        if True:
            print('it',it,'|S|',len(S),'viol',nv,'cons',len(srch.added),'t %.1f'%(time.time()-t0),flush=True)
        if nv==0:
            print('FOUND',S,flush=True); return S
        newc=sum(1 for c in viol if srch.add(c))
        # eager: also add (satisfied) line conditions for all pair directions of S
        from cegar import prim as _prim
        ds=list(set(_prim(tuple(b-a for a,b in zip(p,q))) for p in S for q in S if p<q))
        random.shuffle(ds)
        newc+=sum(1 for d in ds[:150] if srch.add(('line',d)))
        if newc==0:
            print('no new constraint',viol[:4]); return None
    print('timeout R',R,'it',it,'cons',len(srch.added))
if __name__=='__main__':
    if len(sys.argv)>3 and sys.argv[3]=='lines': LINESONLY=True
    run(int(sys.argv[1]), float(sys.argv[2]))
