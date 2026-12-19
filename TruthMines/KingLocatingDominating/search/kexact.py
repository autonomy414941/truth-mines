import sys,json,time
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kgrid import build
from lattices import hnf_pq
from ortools.sat.python import cp_model
from multiprocessing import Pool
kind=sys.argv[1]; r=int(sys.argv[2]); num,den=map(int,sys.argv[3].split('/')); lnum,lden=map(int,sys.argv[4].split('/'))
NMIN,NMAX,NP,TL,OUT=int(sys.argv[5]),int(sys.argv[6]),int(sys.argv[7]),float(sys.argv[8]),sys.argv[9]
OPS=[lambda v:(-v[1],v[0]), lambda v:(v[1],v[0])]
def canon(a,c,d):
    gens=[(a,0),(c,d)]; seen=set(); stack=[tuple(gens)]; best=None
    while stack:
        G=stack.pop(); h=hnf_pq(G)
        if h in seen: continue
        seen.add(h); best=h if best is None or h<best else best
        for op in OPS: stack.append((op(G[0]),op(G[1])))
    return best
def job(arg):
    a,c,d,k=arg; t=time.time()
    N,red,cl=build(r,a,c,d,kind)
    m=cp_model.CpModel(); x=[m.NewBoolVar('') for _ in range(N)]
    for C in cl: m.AddBoolOr([x[i] for i in C])
    m.Add(sum(x)<=k); m.Add(x[0]==1)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=TL; s.parameters.num_workers=2
    st=s.StatusName(s.Solve(m))
    sol=[i for i in range(N) if s.Value(x[i])] if st in('OPTIMAL','FEASIBLE') else None
    return dict(a=a,c=c,d=d,N=N,k=k,status=st,sol=sol,t=round(time.time()-t,1))
rows=[]
from fractions import Fraction as Fr
import math
LB=Fr(515346848263,4348654387200)
for N in range(NMIN,NMAX+1):
    k=(num*N-1)//den
    if Fr(k,N) < LB: continue
    cs=set()
    for d in range(1,N+1):
        if N%d: continue
        a=N//d
        for c in range(a): cs.add(canon(a,c,d))
    for (a,c,d) in sorted(cs): rows.append((a,c,d,k))
print('jobs',len(rows),flush=True)
with Pool(NP) as p, open(OUT,'a') as f:
    for res in p.imap_unordered(job,rows):
        f.write(json.dumps(res)+'\n'); f.flush()
        if res['status']!='INFEASIBLE': print(res['status'],res['N'],res['k'],(res['a'],res['c'],res['d']),res['t'],flush=True)
