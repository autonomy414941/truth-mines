import sys, itertools, time
from ortools.sat.python import cp_model

def nbrs(v):
    i,j=v
    out=[(i-1,j),(i+1,j)]
    out.append((i,j+1) if (i+j)%2==0 else (i,j-1))
    return out
def cn(v): return [v]+nbrs(v)

def build(a,c,d):
    # lattice basis u=(a,0), w=(c,d); need a even, c+d even
    assert a%2==0 and (c+d)%2==0
    N=a*d
    def red(p):
        x,y=p
        k=y//d; j0=y-k*d; x2=x-k*c; i0=x2%a
        return i0*d+j0
    dom=[(i,j) for i in range(a) for j in range(d)]
    clauses=set()
    for v in dom:
        clauses.add(frozenset(red(w) for w in cn(v)))
        # vertices within distance 2
        ball=set([v]);
        for w in nbrs(v):
            ball.add(w); ball.update(nbrs(w))
        Nv=set(cn(v))
        for u in ball:
            if u==v: continue
            Nu=set(cn(u))
            sd=frozenset(red(w) for w in (Nu^Nv))
            clauses.add(sd)
    return N,red,dom,clauses

def solve(a,c,d,tl=60,ub=None,workers=8,hint=None):
    N,red,dom,clauses=build(a,c,d)
    m=cp_model.CpModel(); x=[m.NewBoolVar(f"x{k}") for k in range(N)]
    for cl in clauses: m.AddBoolOr([x[k] for k in cl])
    if ub is not None: m.Add(sum(x)<=ub)
    m.Minimize(sum(x))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=workers
    r=s.Solve(m)
    if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        sol=[k for k in range(N) if s.Value(x[k])]
        return s.StatusName(r), len(sol), N, s.BestObjectiveBound(), sol
    return s.StatusName(r),None,N,s.BestObjectiveBound(),None

if __name__=="__main__":
    a,c,d,tl=map(int,sys.argv[1:5])
    st,k,N,lb,sol=solve(a,c,d,tl)
    print(a,c,d,st,k,N,(k/N if k else None),lb, flush=True)
