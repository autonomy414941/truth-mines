import sys, itertools, math, time, random
from cegar import prim, cross, dot, odd_constraints
from pycryptosat import Solver

def run(K, R, tlimit, seed=0, maxret=60, extra_pts=None):
    random.seed(seed)
    grid=[(x,y) for x in range(-R,R+1) for y in range(-R,R+1)]
    var={p:i+1 for i,p in enumerate(grid)}
    cand=[]  # (3d point, var)
    for p in grid:
        for k in K:
            cand.append(((k*p[0],k*p[1],k),var[p]))
    s=Solver(threads=2); nv=[len(grid)]
    def newvar():
        nv[0]+=1; return nv[0]
    added=set()
    def add(c):
        if c in added: return False
        added.add(c)
        kind,v=c
        key=(lambda q: cross(q,v)) if kind=='line' else (lambda q: dot(q,v))
        cls={}
        for q,x in cand: cls.setdefault(key(q),set()).add(x)
        occ=[]
        for c_,vs in cls.items():
            vs=sorted(vs)
            if len(vs)==1: occ.append(vs[0]); continue
            y=newvar(); s.add_clause([-y]+vs)
            for x in vs: s.add_clause([y,-x])
            occ.append(y)
        # XOR of occupancies must be 0; occ may repeat a var? classes are disjoint in 3D but a var appears in several classes -> fine
        s.add_xor_clause(occ, False)
        return True
    s.add_clause(list(var.values()))
    # normalize: some point with x==0? skip
    t0=time.time(); it=0
    while time.time()-t0<tlimit:
        it+=1
        sat,sol=s.solve()
        if not sat:
            print('K',K,'R',R,'UNSAT it',it,'cons',len(added),'t %.1f'%(time.time()-t0),flush=True); return None
        P=[p for p in grid if sol[var[p]]]
        S=sorted(set((k*p[0],k*p[1],k) for p in P for k in K))
        viol,n=odd_constraints(S,maxret)
        if it%25==0: print('it',it,'|P|',len(P),'viol',n,'cons',len(added),'t %.1f'%(time.time()-t0),flush=True)
        if n==0:
            print('K',K,'R',R,'FOUND P=',P,'|S|=',len(S),flush=True); return P
        new=0
        for c in viol:
            if c[0]=='size': continue
            if add(c): new+=1
        if new==0:
            print('stuck',viol[:3]); return None
    print('K',K,'R',R,'timeout it',it,flush=True)

if __name__=='__main__':
    K=[int(x) for x in sys.argv[1].split(',')]; R=int(sys.argv[2]); tl=float(sys.argv[3])
    run(K,R,tl)
