"""Exact model with BOTH hidden partitions fixed (type 0 canonical blocks, type 1 via a contingency
table), solved per table with assumptions on one shared model.  2 types (0011-style).
usage: ctab.py n m T theta shape types shard nshards time [table_index]
Environment: IRR=1 keeps only tables that the nested-block reduction (prune.py) cannot discharge;
WORKERS sets CP-SAT workers; START skips tables with smaller index."""
import sys, time
from ortools.sat.python import cp_model
from tables import tables
from prune import reducible
import os
n=int(sys.argv[1]); m=int(sys.argv[2]); T=int(sys.argv[3]); TH=int(sys.argv[4])
sizes0=[int(c) for c in sys.argv[5]]; types=[int(c) for c in sys.argv[6]]
sh=int(sys.argv[7]); ns=int(sys.argv[8]); tl=float(sys.argv[9])
F=1<<m; FULL=F-1; nt=max(types)+1; assert nt==2
md=cp_model.CpModel()
v=[[md.NewIntVar(0,T,'') for j in range(m)] for t in range(nt)]
blk=[]; pos=0
for sz in sizes0: blk.append(list(range(pos,pos+sz))); pos+=sz
p=[[md.NewBoolVar('') for b in range(n)] for j in range(m)]
for j in range(m): md.AddExactlyOne(p[j])
for items in blk:
    md.Add(sum(v[0][j] for j in items)==T)
    for a,c in zip(items,items[1:]):
        for b in range(n): md.Add(v[0][a]>=v[0][c]).OnlyEnforceIf([p[a][b],p[c][b]])
for b in range(n):
    w=[]
    for j in range(m):
        wj=md.NewIntVar(0,T,''); md.Add(wj==v[1][j]).OnlyEnforceIf(p[j][b]); md.Add(wj==0).OnlyEnforceIf(p[j][b].Not()); w.append(wj)
    md.Add(sum(w)==T)
L=[[None]*F for _ in range(nt)]
for t in range(nt):
    for S in range(F):
        lit=md.NewBoolVar(''); s=sum(v[t][j] for j in range(m) if S>>j&1)
        md.Add(s<=TH-1).OnlyEnforceIf(lit.Not()); md.Add(s>=TH).OnlyEnforceIf(lit); L[t][S]=lit
    for S in range(F):
        for j in range(m):
            if not S>>j&1: md.AddImplication(L[t][S],L[t][S|1<<j])
cache={}
def group(A):
    key=tuple(A)
    if key in cache: return cache[key]
    if len(A)==1:
        arr=[L[types[A[0]]][X].Not() for X in range(F)]; cache[key]=arr; return arr
    A1=A[:len(A)//2]; A2=A[len(A)//2:]; g1=group(A1); g2=group(A2)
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
top=group(list(range(n))); md.AddBoolOr([top[FULL]])
tabs=sorted(tables(sizes0,n))
if os.environ.get('IRR'): tabs=[t for t in tabs if reducible(t) is None]
print('built; tables',len(tabs),flush=True)
sol=cp_model.CpSolver(); sol.parameters.num_workers=int(os.environ.get('WORKERS','1')); sol.parameters.max_time_in_seconds=tl
cnt={'INFEASIBLE':0,'UNKNOWN':0,'FEASIBLE':0,'OPTIMAL':0}; t0=time.time()
for k,cols in enumerate(tabs):
    if k%ns!=sh or k<int(os.environ.get('START','0')): continue
    if len(sys.argv)>10 and k!=int(sys.argv[10]): continue
    M=list(zip(*cols))  # rows = type-0 blocks, entries = counts per type-1 bundle
    asg=[]
    for a,items in enumerate(blk):
        it=iter(items)
        for b in range(n):
            for _ in range(M[a][b]): asg.append((next(it),b))
    md.ClearAssumptions()
    md.AddAssumptions([p[j][b] for j,b in asg])
    st=sol.Solve(md); name=sol.StatusName(st); cnt[name]+=1
    if name in ('FEASIBLE','OPTIMAL'):
        print('FOUND table',k,cols,[[sol.Value(v[types[i]][j]) for j in range(m)] for i in range(n)],flush=True)
    elif name=='UNKNOWN': print('UNK table',k,cols,flush=True)
    if cnt['INFEASIBLE']%25==0 and name=='INFEASIBLE': print('progress',k,cnt,round(time.time()-t0),flush=True)
print('done',cnt,round(time.time()-t0),flush=True)
