import sys,json,time
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kgrid import build
from ortools.sat.python import cp_model
from multiprocessing import Pool
TL=float(sys.argv[1]); NW=int(sys.argv[2]); OUT=sys.argv[3]
jobs=[tuple(map(int,s.split(','))) for s in sys.argv[4:]]
def job(arg):
    a,c,d,k=arg; t=time.time()
    N,red,cl=build(2,a,c,d,'LD')
    m=cp_model.CpModel(); x=[m.NewBoolVar('') for _ in range(N)]
    for C in cl: m.AddBoolOr([x[i] for i in C])
    m.Add(sum(x)<=k); m.Add(x[0]==1)   # translation symmetry: WLOG cell 0 is a codeword
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=TL; s.parameters.num_workers=NW
    st=s.StatusName(s.Solve(m))
    sol=[i for i in range(N) if s.Value(x[i])] if st in('OPTIMAL','FEASIBLE') else None
    return dict(a=a,c=c,d=d,N=N,k=k,status=st,sol=sol,t=round(time.time()-t,1))
with Pool(len(jobs)) as p, open(OUT,'a') as f:
    for res in p.imap_unordered(job,jobs):
        f.write(json.dumps(res)+'\n'); f.flush(); print(res,flush=True)
