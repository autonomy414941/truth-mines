# all-even search over cylinders S subset Q x [0,H], Q a planar all-even set (every projection of an
# all-even set in R^3 is planar all-even, so the vertical projection of S may be taken to be Q)
import sys, time, random
from pycryptosat import Solver
import cegar
from cegar import odd_constraints
S8=[(0,-1),(3,-1),(-4,0),(0,0),(6,0),(-1,1),(2,1),(0,2)]
def run(Q,H,tlimit,lines_only=False):
    pts=[(x,y,z) for (x,y) in Q for z in range(H+1)]
    srch=cegar.Search.__new__(cegar.Search)
    srch.pts=pts; srch.idx={p:i+1 for i,p in enumerate(pts)}; srch.nv=len(pts)
    srch.s=Solver(threads=1); srch.added=set()
    srch.s.add_xor_clause([srch.idx[p] for p in pts], False)
    for (x,y) in Q:  # every fibre nonempty (a proper subset of Q has <8 points)
        srch.s.add_clause([srch.idx[(x,y,z)] for z in range(H+1)])
    srch.s.add_clause([srch.idx[(x,y,0)] for (x,y) in Q])  # min z = 0
    for n in [(0,0,1),(1,0,0),(0,1,0)]: srch.add(('plane',n))
    t0=time.time(); it=0
    while time.time()-t0<tlimit:
        it+=1
        sat,sol=srch.s.solve()
        if not sat:
            print('Q',len(Q),'H',H,'UNSAT it',it,'cons',len(srch.added),'t %.1f'%(time.time()-t0),flush=True); return None
        S=[p for p in pts if sol[srch.idx[p]]]
        viol,nv=odd_constraints(S,maxret=60,planes=not lines_only)
        if lines_only: viol=[c for c in viol if c[0]!='plane']; nv=len(viol)
        if it%10==0 or nv==0:
            print('it',it,'|S|',len(S),'viol',nv,'cons',len(srch.added),'t %.1f'%(time.time()-t0),flush=True)
        if nv==0:
            # reject coplanar solutions (not spanning)
            import itertools
            from cegar import cross, dot
            a=S[0]; nrm=None
            for b,c in itertools.combinations(S[1:],2):
                v=cross(tuple(y-x for x,y in zip(a,b)),tuple(y-x for x,y in zip(a,c)))
                if v!=(0,0,0): nrm=v; break
            if nrm is not None and len(set(dot(p,nrm) for p in S))==1:
                srch.s.add_clause([srch.idx[p] for p in pts if dot(p,nrm)!=dot(S[0],nrm)]); continue
            print('FOUND',S,flush=True); return S
        if sum(1 for c in viol if srch.add(c))==0:
            print('stuck',viol[:3]); return None
    print('timeout it',it,'cons',len(srch.added),flush=True)
if __name__=='__main__':
    H=int(sys.argv[1]); tl=float(sys.argv[2]); lo=len(sys.argv)>3 and sys.argv[3]=='lines'
    run(S8,H,tl,lo)
