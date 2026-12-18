# search spanning line-all-even (or all-even) S in [0,C]^2 x [0,H] whose vertical projection has <= M points
import sys, time, itertools
from pycryptosat import Solver
import cegar
from cegar import odd_constraints, cross, dot
from lae import atmost
def run(C,H,M,tlimit,mode):
    cols=list(itertools.product(range(C+1),repeat=2))
    pts=[(x,y,z) for (x,y) in cols for z in range(H+1)]
    sr=cegar.Search.__new__(cegar.Search)
    sr.pts=pts; sr.idx={p:i+1 for i,p in enumerate(pts)}; sr.nv=len(pts)
    sr.s=Solver(threads=1); sr.added=set()
    sr.s.add_xor_clause([sr.idx[p] for p in pts], False)
    colv={}
    for c in cols:
        y=sr.newvar(); colv[c]=y; xs=[sr.idx[(c[0],c[1],z)] for z in range(H+1)]
        sr.s.add_clause([-y]+xs)
        for v in xs: sr.s.add_clause([y,-v])
    atmost(sr.s,[colv[c] for c in cols],M,sr.newvar)
    # every projection of a spanning line-all-even (hence of an all-even) set has >= 8 points
    # (Kalmanovich-Nivasch Thm 8.1 + rigidity reduction): at least 8 occupied lines in each axis direction
    for ax in range(3):
        fib={}
        for p in pts: fib.setdefault(tuple(c for i,c in enumerate(p) if i!=ax),[]).append(sr.idx[p])
        occ=[]
        for key,xs in fib.items():
            if ax==2: occ.append(colv[key]); continue
            y=sr.newvar(); sr.s.add_clause([-y]+xs)
            for v in xs: sr.s.add_clause([y,-v])
            occ.append(y)
        atmost(sr.s,[-v for v in occ],len(occ)-8,sr.newvar)
    sr.s.add_clause([colv[c] for c in cols if c[0]==0])
    sr.s.add_clause([colv[c] for c in cols if c[1]==0])
    sr.s.add_clause([sr.idx[p] for p in pts if p[2]==0])
    for n in [(0,0,1),(1,0,0),(0,1,0)]:
        sr.add(('line',n))
        if mode=='all': sr.add(('plane',n))
    t0=time.time(); it=0
    while time.time()-t0<tlimit:
        it+=1
        sat,sol=sr.s.solve()
        if not sat:
            print(mode,'C',C,'H',H,'M',M,'UNSAT it',it,'cons',len(sr.added),'t %.1f'%(time.time()-t0),flush=True); return None
        S=[p for p in pts if sol[sr.idx[p]]]
        viol,nv=odd_constraints(S,maxret=60,planes=(mode=='all'))
        if it%10==0 or nv==0:
            print('it',it,'|S|',len(S),'viol',nv,'cons',len(sr.added),'t %.1f'%(time.time()-t0),flush=True)
        if nv==0:
            a=S[0]; nrm=None
            for b,c in itertools.combinations(S[1:],2):
                v=cross(tuple(y-x for x,y in zip(a,b)),tuple(y-x for x,y in zip(a,c)))
                if v!=(0,0,0): nrm=v; break
            if nrm is not None and len(set(dot(p,nrm) for p in S))==1:
                # coplanar: forbid this plane entirely (all points of S on it is a nonspanning set)
                onpl=[sr.idx[p] for p in pts if dot(p,nrm)!=dot(a,nrm)]
                sr.s.add_clause(onpl); continue
            print('FOUND',S,flush=True); return S
        if sum(1 for c in viol if sr.add(c))==0:
            print('stuck',viol[:3]); return None
    print('timeout it',it,'cons',len(sr.added),flush=True)
if __name__=='__main__':
    C,H,M=map(int,sys.argv[1:4]); tl=float(sys.argv[4]); mode=sys.argv[5]
    run(C,H,M,tl,mode)
