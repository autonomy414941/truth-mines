"""Exact CP-SAT search for n-agent additive-goods MMS counterexamples (generalizes search_exact.py).
L[t][S] <-> v_t(S) >= theta_t; blocked[A][X] for agent groups A (recursive balanced split),
downward closed; top-level group blocked on the full set.  Agent 0 hidden partition canonical.
usage: exact_n.py n m T theta sizes0 types seed time workers
"""
import sys, time
from ortools.sat.python import cp_model
n=int(sys.argv[1]); m=int(sys.argv[2]); T=int(sys.argv[3]); TH=int(sys.argv[4])
sizes0=[int(c) for c in sys.argv[5]]; types=[int(c) for c in sys.argv[6]]
seed=int(sys.argv[7]); tl=float(sys.argv[8]); W=int(sys.argv[9])
assert len(types)==n and len(sizes0)==n and sum(sizes0)==m
F=1<<m; FULL=F-1; nt=max(types)+1
md=cp_model.CpModel()
v=[[md.NewIntVar(0,T,f'v{t}_{j}') for j in range(m)] for t in range(nt)]
blk=[]; pos=0
for sz in sizes0: blk.append(list(range(pos,pos+sz))); pos+=sz
for b,items in enumerate(blk):
    md.Add(sum(v[0][j] for j in items)==T)
    for a,c in zip(items,items[1:]): md.Add(v[0][a]>=v[0][c])
for b in range(n-1):
    if sizes0[b]==sizes0[b+1]: md.Add(v[0][blk[b][0]]>=v[0][blk[b+1][0]])
for t in range(1,nt):
    p=[[md.NewBoolVar('') for b in range(n)] for j in range(m)]
    for j in range(m): md.AddExactlyOne(p[j])
    md.Add(p[0][0]==1)
    for b in range(n):
        w=[]
        for j in range(m):
            wj=md.NewIntVar(0,T,'')
            md.Add(wj==v[t][j]).OnlyEnforceIf(p[j][b]); md.Add(wj==0).OnlyEnforceIf(p[j][b].Not())
            w.append(wj)
        md.Add(sum(w)==T)
L=[[None]*F for _ in range(nt)]
for t in range(nt):
    for S in range(F):
        lit=md.NewBoolVar('')
        s=sum(v[t][j] for j in range(m) if S>>j&1)
        md.Add(s<=TH-1).OnlyEnforceIf(lit.Not()); md.Add(s>=TH).OnlyEnforceIf(lit)
        L[t][S]=lit
    for S in range(F):
        for j in range(m):
            if not S>>j&1: md.AddImplication(L[t][S],L[t][S|1<<j])
# blocked literal for group A on set X; for single agent it's not L.
cache={}
def group(A):
    key=tuple(A)
    if key in cache: return cache[key]
    if len(A)==1:
        arr=[L[types[A[0]]][X].Not() for X in range(F)]
        cache[key]=arr; return arr
    A1=A[:len(A)//2]; A2=A[len(A)//2:]
    g1=group(A1); g2=group(A2)
    arr=[md.NewBoolVar('') for X in range(F)]
    for X in range(F):
        S=X
        while True:
            md.AddBoolOr([arr[X].Not(), g1[S], g2[X^S]])
            if S==0: break
            S=(S-1)&X
        for j in range(m):
            if X>>j&1: md.AddImplication(arr[X],arr[X^(1<<j)])
    cache[key]=arr; return arr
top=group(list(range(n)))
md.AddBoolOr([top[FULL]])
print('built n',n,'m',m,'T',T,'theta',TH,sizes0,types,flush=True)
sol=cp_model.CpSolver(); sol.parameters.num_workers=W; sol.parameters.random_seed=seed; sol.parameters.max_time_in_seconds=tl
t0=time.time(); st=sol.Solve(md)
print('status',sol.StatusName(st),'time',round(time.time()-t0,1),flush=True)
if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    V=[[sol.Value(v[types[i]][j]) for j in range(m)] for i in range(n)]
    print('FOUND'); print(V, flush=True)
