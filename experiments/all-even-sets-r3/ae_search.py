import sys, itertools, math, time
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

def build(dim, lo, hi, mode, minsize=2, maxsize=None, extra=None):
    pts=list(itertools.product(range(lo,hi+1),repeat=dim))
    idx={p:i+1 for i,p in enumerate(pts)}
    nv=[len(pts)]
    s=Solver(threads=4)
    def newvar():
        nv[0]+=1; return nv[0]
    # line directions: primitive differences
    diffs=set()
    for a in pts:
        for b in pts:
            if a<b: diffs.add(prim(tuple(bb-aa for aa,bb in zip(a,b))))
    diffs=sorted(diffs)
    ncons=0
    def parity_classes(keyf):
        nonlocal ncons
        cls={}
        for p in pts: cls.setdefault(keyf(p),[]).append(idx[p])
        occ=[]
        for c,vs in cls.items():
            if len(vs)==1: occ.append(vs[0]); continue
            y=newvar()
            # y <-> OR vs
            s.add_clause([-y]+vs)
            for v in vs: s.add_clause([y,-v])
            occ.append(y)
        s.add_xor_clause(occ, False)
        ncons+=1
    # generic direction: |S| even
    s.add_xor_clause([idx[p] for p in pts], False)
    if dim==2:
        for d in diffs:
            n=(-d[1],d[0])
            parity_classes(lambda p,n=n: n[0]*p[0]+n[1]*p[1])
    else:
        # lines parallel to d: key = cross product p x d
        if mode in ('line','all'):
            for d in diffs:
                parity_classes(lambda p,d=d:(p[1]*d[2]-p[2]*d[1],p[2]*d[0]-p[0]*d[2],p[0]*d[1]-p[1]*d[0]))
        if mode=='all':
            normals=set()
            for i in range(len(diffs)):
                for j in range(i+1,len(diffs)):
                    a,b=diffs[i],diffs[j]
                    n=(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
                    if n!=(0,0,0): normals.add(prim(n))
            print('normals',len(normals),file=sys.stderr)
            for n in sorted(normals):
                parity_classes(lambda p,n=n: n[0]*p[0]+n[1]*p[1]+n[2]*p[2])
    # nonempty
    s.add_clause([idx[p] for p in pts])
    print('vars',nv[0],'cons',ncons,file=sys.stderr)
    return s,pts,idx

if __name__=='__main__':
    dim=int(sys.argv[1]); lo=int(sys.argv[2]); hi=int(sys.argv[3]); mode=sys.argv[4] if len(sys.argv)>4 else 'all'
    t=time.time()
    s,pts,idx=build(dim,lo,hi,mode)
    print('built',time.time()-t,file=sys.stderr)
    sat,sol=s.solve()
    print('sat',sat,'time',time.time()-t)
    if sat:
        S=[p for p in pts if sol[idx[p]]]
        print(len(S),S)
