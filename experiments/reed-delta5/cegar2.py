# Incremental CEGAR: does host H contain a non-q-colourable subgraph F with maxdeg(F) <= D
# (and every used vertex of degree >= q)?  UNSAT => no.  Uses PySAT (CaDiCaL 1.5.3).
import random, time, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
def run(nv,H,D,q=4,maxit=10**7,seed=0,verbose=True,improve_iters=3000):
    rng=random.Random(seed)
    pool=IDPool()
    ev={e:pool.id(('e',e)) for e in H}
    inc=[[] for _ in range(nv)]
    for (a,b),x in ev.items(): inc[a].append(x); inc[b].append(x)
    M=Cadical153()
    for v in range(nv):
        if len(inc[v])>D:
            for cl in CardEnc.atmost(inc[v],bound=D,vpool=pool,encoding=EncType.seqcounter).clauses: M.add_clause(cl)
        if q>1 and inc[v]:
            s=pool.id(('used',v))
            for x in inc[v]: M.add_clause([-x,s])
            if len(inc[v])<q:
                M.add_clause([-s])
            else:
                for cl in CardEnc.atleast(inc[v],bound=q,vpool=pool,encoding=EncType.seqcounter).clauses: M.add_clause(cl+[-s])
    # colouring oracle with selector literals
    cp=IDPool(); X=lambda v,c: cp.id(('x',v,c)); S={e:cp.id(('s',e)) for e in H}
    C=Cadical153()
    for v in range(nv): C.add_clause([X(v,c) for c in range(q)])
    for (a,b) in H:
        for c in range(q): C.add_clause([-S[(a,b)],-X(a,c),-X(b,c)])
    Hadj=[[] for _ in range(nv)]
    for a,b in H: Hadj[a].append(b); Hadj[b].append(a)
    t0=time.time(); it=0
    while it<maxit:
        it+=1
        evl=list(ev.values())
        M.set_phases([x if rng.random()<0.9 else -x for x in evl])
        tm=time.time()
        rM=M.solve()
        tM=time.time()-tm
        if verbose and tM>2: print('slow master solve %.1fs it %d'%(tM,it),flush=True)
        if not rM:
            if verbose: print('UNSAT D=%d iters %d time %.1f'%(D,it,time.time()-t0),flush=True)
            return None
        model=set(l for l in M.get_model() if l>0)
        F=[e for e in H if ev[e] in model]
        Fset=set(F)
        assum=[S[e] if e in Fset else -S[e] for e in H]
        if F: assum+= [X(F[0][0],0), X(F[0][1],1)]
        tm=time.time()
        rC=C.solve(assumptions=assum)
        tC=time.time()-tm
        if verbose and tC>2: print('slow colour solve %.1fs it %d |F| %d'%(tC,it,len(F)),flush=True)
        if not rC:
            if verbose: print('FOUND D=%d |F|=%d iters %d time %.1f'%(D,len(F),it,time.time()-t0),flush=True)
            return F
        cm=set(l for l in C.get_model() if l>0)
        col=[next(c for c in range(q) if X(v,c) in cm) for v in range(nv)]
        Fadj=[[w for w in Hadj[v] if (min(v,w),max(v,w)) in Fset] for v in range(nv)]
        for rep in range(3):
            cc=list(col)
            for _ in range(improve_iters):
                v=rng.randrange(nv); k=rng.randrange(q)
                if k==cc[v] or any(cc[w]==k for w in Fadj[v]): continue
                dlt=sum(1 for w in Hadj[v] if cc[w]==k)-sum(1 for w in Hadj[v] if cc[w]==cc[v])
                if dlt<=0: cc[v]=k
            M.add_clause([ev[e] for e in H if cc[e[0]]==cc[e[1]]])
        if verbose and it%20==0: print('it',it,'|F|',len(F),'time %.1f'%(time.time()-t0),flush=True)
    return 'TIMEOUT'
if __name__=='__main__':
    from col import schrijver
    n,k,D=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
    nv,H=schrijver(n,k); print(run(nv,H,D) is not None)
