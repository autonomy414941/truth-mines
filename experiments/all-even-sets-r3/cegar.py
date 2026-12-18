import sys, itertools, math, time, random
from pycryptosat import Solver

def prim(v):
    g=0
    for c in v: g=math.gcd(g,abs(c))
    v=tuple(c//g for c in v)
    for c in v:
        if c!=0:
            if c<0: v=tuple(-x for x in v)
            break
    return v
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]

def odd_constraints(S, maxret=200, planes=True):
    """return list of ('line',d) / ('plane',n) violated by S (S list of int triples)"""
    out=[]
    if len(S)%2: out.append(('size',None))
    dirs=set()
    for i in range(len(S)):
        for j in range(i+1,len(S)):
            dirs.add(prim(tuple(b-a for a,b in zip(S[i],S[j]))))
    dirs=list(dirs)
    for d in dirs:
        L=len(set(cross(p,d) for p in S))
        if L%2: out.append(('line',d))
    if not planes:
        random.shuffle(out); return out[:maxret], len(out)
    normals=set()
    # normals of planes through 3 non-collinear points of S
    n=len(S)
    for i in range(n):
        for j in range(i+1,n):
            a=tuple(y-x for x,y in zip(S[i],S[j]))
            for k in range(j+1,n):
                b=tuple(y-x for x,y in zip(S[i],S[k]))
                c=cross(a,b)
                if c!=(0,0,0): normals.add(prim(c))
    for nn in normals:
        P=len(set(dot(p,nn) for p in S))
        if P%2: out.append(('plane',nn))
    random.shuffle(out)
    return out[:maxret], len(out)

class Search:
    def __init__(self, pts, threads=4):
        self.pts=pts; self.idx={p:i+1 for i,p in enumerate(pts)}
        self.nv=len(pts); self.s=Solver(threads=threads); self.added=set()
        self.s.add_xor_clause([self.idx[p] for p in pts], False)
        self.s.add_clause([self.idx[p] for p in pts])
    def newvar(self):
        self.nv+=1; return self.nv
    def add_partition(self,key):
        cls={}
        for p in self.pts: cls.setdefault(key(p),[]).append(self.idx[p])
        occ=[]
        for c,vs in cls.items():
            if len(vs)==1: occ.append(vs[0]); continue
            y=self.newvar()
            self.s.add_clause([-y]+vs)
            for v in vs: self.s.add_clause([y,-v])
            occ.append(y)
        self.s.add_xor_clause(occ, False)
    def add(self,c):
        if c in self.added: return False
        self.added.add(c)
        kind,v=c
        if kind=='line': self.add_partition(lambda p,d=v: cross(p,d))
        elif kind=='plane': self.add_partition(lambda p,n=v: dot(p,n))
        return True

def run(pts, init_lines=True, maxsize=None, tlimit=1e9, seed=0, log=sys.stdout):
    random.seed(seed)
    srch=Search(pts)
    t0=time.time()
    if init_lines:
        dirs=set()
        for a in pts:
            for b in pts:
                if a<b: dirs.add(prim(tuple(y-x for x,y in zip(a,b))))
        for d in dirs: srch.add(('line',d))
        # axis planes
    for n in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,-1,0),(1,0,-1),(0,1,-1),(1,1,1)]:
        srch.add(('plane',prim(n)))
    it=0
    while time.time()-t0<tlimit:
        it+=1
        sat,sol=srch.s.solve()
        if not sat:
            print('UNSAT after',it,'iters, constraints',len(srch.added),'time %.1f'%(time.time()-t0),file=log,flush=True); return None
        S=[p for p in pts if sol[srch.idx[p]]]
        viol,nv=odd_constraints(S)
        if it%20==0 or nv==0:
            print('it',it,'|S|',len(S),'viol',nv,'cons',len(srch.added),'t %.1f'%(time.time()-t0),file=log,flush=True)
        if nv==0:
            print('FOUND',S,file=log,flush=True); return S
        newc=0
        for c in viol:
            if srch.add(c): newc+=1
        if newc==0:
            print('no new constraint?!',viol[:5],file=log); return None
    print('timeout',file=log)

if __name__=='__main__':
    k=int(sys.argv[1]); tl=float(sys.argv[2]) if len(sys.argv)>2 else 3000
    pts=list(itertools.product(range(k+1),repeat=3))
    run(pts,tlimit=tl)
