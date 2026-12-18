import sys, itertools, math, time, random
from cegar import prim, cross, dot, Search

def atmost(s, lits, K, newvar):
    # sequential counter (Sinz)
    n=len(lits)
    if K>=n: return
    if K<=0:
        for x in lits: s.add_clause([-x])
        return
    R=[[newvar() for j in range(K)] for i in range(n)]
    for i in range(n):
        x=lits[i]
        s.add_clause([-x,R[i][0]])
        if i>0:
            for j in range(K):
                s.add_clause([-R[i-1][j],R[i][j]])
            for j in range(1,K):
                s.add_clause([-x,-R[i-1][j-1],R[i][j]])
            s.add_clause([-x,-R[i-1][K-1]])
        for j in range(1 if i==0 else K, K):
            if i==0: s.add_clause([-R[0][j]])

def run(k, K, tlimit, mode='line'):
    pts=list(itertools.product(range(k+1),repeat=3))
    sr=Search(pts)
    dirs=set()
    for a in pts:
        for b in pts:
            if a<b: dirs.add(prim(tuple(y-x for x,y in zip(a,b))))
    for d in dirs: sr.add(('line',d))
    lits=[sr.idx[p] for p in pts]
    atmost(sr.s, lits, K, sr.newvar)
    # symmetry-ish: require some point with x=0,y=0,z=0 coordinates min
    sr.s.add_clause([sr.idx[p] for p in pts if p[0]==0])
    sr.s.add_clause([sr.idx[p] for p in pts if p[1]==0])
    sr.s.add_clause([sr.idx[p] for p in pts if p[2]==0])
    t0=time.time(); it=0
    while time.time()-t0<tlimit:
        it+=1
        sat,sol=sr.s.solve()
        if not sat: print('k',k,'K',K,'UNSAT it',it,'t %.1f'%(time.time()-t0),flush=True); return None
        S=[p for p in pts if sol[sr.idx[p]]]
        # planarity check
        a=S[0]; vecs=[tuple(y-x for x,y in zip(a,b)) for b in S[1:]]
        n=None
        for i in range(len(vecs)):
            for j in range(i+1,len(vecs)):
                c=cross(vecs[i],vecs[j])
                if c!=(0,0,0): n=c; break
            if n: break
        if n is None:
            # collinear: forbid this line... add clause: some point off the line
            off=[sr.idx[p] for p in pts if cross(tuple(y-x for x,y in zip(a,p)),vecs[0])!=(0,0,0)]
            sr.s.add_clause(off); continue
        c0=dot(n,a)
        if all(dot(n,p)==c0 for p in S):
            off=[sr.idx[p] for p in pts if dot(n,p)!=c0]
            # clause: if all of S's plane... simply require a point off this plane OR not containing these points
            sr.s.add_clause(off+[-sr.idx[p] for p in S[:3]])
            continue
        print('k',k,'K',K,'FOUND |S|=',len(S),S,'it',it,'t %.1f'%(time.time()-t0),flush=True)
        return S
    print('k',k,'K',K,'timeout',flush=True)

if __name__=='__main__':
    k=int(sys.argv[1]); K=int(sys.argv[2]); tl=float(sys.argv[3])
    run(k,K,tl)
