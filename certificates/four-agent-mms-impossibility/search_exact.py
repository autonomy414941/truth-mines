"""Exact CP-SAT search for four-agent additive-goods MMS counterexamples.

Searches for integer valuations where agent type t has a hidden partition into 4 bundles of
value T_t (so MMS >= T_t), while no allocation gives every agent i a bundle worth >= theta_i.
Such an instance shows that alpha-MMS allocations need not exist for alpha > max_i (theta_i-1)/T_i.

Encoding (no CEGAR):
  - L[t][S] <-> v_t(S) >= theta_t for every subset S (2^m reified linear constraints per type);
  - b[X] says that the {agent0, agent1} side fails on X (downward closed, WLOG);
  - (not b[X] or not L[ty0][S] or not L[ty1][X\\S]) for all S subset of X;
  - (b[X] or not L[ty2][S] or not L[ty3][Y\\S]) for all S subset of Y = complement of X.
Agent 0's hidden partition is canonical (consecutive blocks of the given sizes, sorted inside
blocks); the other types' partitions are free.

usage: python3 search_exact.py m T_list theta_list sizes0 types seed time_limit workers
  e.g. python3 search_exact.py 11 21 21 3332 0011 1 600 4   (rediscovers Ezra-Garbuz, ~1-2 min)
       python3 search_exact.py 11 20,41 20,40 3332 0011 1 3600 4   (mixed scales)
"""
import sys, time
from ortools.sat.python import cp_model
m=int(sys.argv[1]); TT=[int(x) for x in sys.argv[2].split(',')]; TH=[int(x) for x in sys.argv[3].split(',')]
sizes0=[int(c) for c in sys.argv[4]]; types=[int(c) for c in sys.argv[5]]
seed=int(sys.argv[6]); tl=float(sys.argv[7]); W=int(sys.argv[8])
n=4; F=1<<m; FULL=F-1
nt=max(types)+1
TT=TT*nt if len(TT)==1 else TT; TH=TH*nt if len(TH)==1 else TH
md=cp_model.CpModel()
v=[[md.NewIntVar(0,TT[t],f'v{t}_{j}') for j in range(m)] for t in range(nt)]
# type 0 (agent 0) partition fixed canonical: consecutive blocks of sizes0, sorted desc within block
assert sum(sizes0)==m and len(sizes0)==n
blk=[]; pos=0
for b,sz in enumerate(sizes0):
    blk.append(list(range(pos,pos+sz))); pos+=sz
for b,items in enumerate(blk):
    md.Add(sum(v[0][j] for j in items)==TT[0])
    for a,c in zip(items,items[1:]): md.Add(v[0][a]>=v[0][c])
# blocks of equal size ordered by first item value (symmetry)
for b in range(n-1):
    if sizes0[b]==sizes0[b+1]: md.Add(v[0][blk[b][0]]>=v[0][blk[b+1][0]])
for t in range(1,nt):
    p=[[md.NewBoolVar(f'p{t}_{j}_{b}') for b in range(n)] for j in range(m)]
    for j in range(m): md.AddExactlyOne(p[j])
    md.Add(p[0][0]==1)
    for b in range(n):
        w=[]
        for j in range(m):
            wj=md.NewIntVar(0,TT[t],'')
            md.Add(wj==v[t][j]).OnlyEnforceIf(p[j][b]); md.Add(wj==0).OnlyEnforceIf(p[j][b].Not())
            w.append(wj)
        md.Add(sum(w)==TT[t])
# L[t][S]: forced true when v_t(S)>=th
L=[[None]*F for _ in range(nt)]
for t in range(nt):
    for S in range(F):
        lit=md.NewBoolVar('')
        md.Add(sum(v[t][j] for j in range(m) if S>>j&1)<=TH[t]-1).OnlyEnforceIf(lit.Not())
        md.Add(sum(v[t][j] for j in range(m) if S>>j&1)>=TH[t]).OnlyEnforceIf(lit)
        L[t][S]=lit
    for S in range(F):  # monotone (redundant)
        for j in range(m):
            if not S>>j&1: md.AddImplication(L[t][S],L[t][S|1<<j])
ty=types
bX=[md.NewBoolVar('') for X in range(F)]
for X in range(F):
    Y=FULL^X
    S=X
    while True:
        md.AddBoolOr([bX[X].Not(),L[ty[0]][S].Not(),L[ty[1]][X^S].Not()])
        if S==0: break
        S=(S-1)&X
    S=Y
    while True:
        md.AddBoolOr([bX[X],L[ty[2]][S].Not(),L[ty[3]][Y^S].Not()])
        if S==0: break
        S=(S-1)&Y
for X in range(F):
    for j in range(m):
        if X>>j&1: md.AddImplication(bX[X],bX[X^(1<<j)])
print('built',m,TT,TH,sizes0,types,flush=True)
sol=cp_model.CpSolver(); sol.parameters.num_workers=W; sol.parameters.random_seed=seed; sol.parameters.max_time_in_seconds=tl
sol.parameters.log_search_progress=False
t0=time.time(); st=sol.Solve(md)
print('status',sol.StatusName(st),'time',round(time.time()-t0,1),flush=True)
if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    V=[[sol.Value(v[ty[i]][j]) for j in range(m)] for i in range(n)]
    print('FOUND'); print(V)
