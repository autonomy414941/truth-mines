"""Structured MMS-impossibility search.  v_t(x) = K*w(x) + e_t(x).
H = subsets of exact weight Tw.  If every set of weight Tw-j has e_t-sum <= j*K-1, an allocation
giving everyone >= K*Tw must use n disjoint H-sets (total weight n*Tw), each with e_t >= 0.
Outer loop: weight vectors w (nonincreasing, entries 1..Tw, sum n*Tw).
Inner: CP-SAT over e (small ints) with L_t[S] <-> e_t(S) >= 0 on H, each type has an
H-partition in L, and no perfect matching of H admits a type-consistent labelling.
K is computed afterwards (minimal valid), giving T = K*Tw and ratio (T-1)/T."""
import sys, itertools, time, argparse
from ortools.sat.python import cp_model
ap=argparse.ArgumentParser()
ap.add_argument('--n',type=int,default=4); ap.add_argument('--m',type=int,default=11)
ap.add_argument('--Tw',type=int,default=5); ap.add_argument('--r',type=int,default=2)
ap.add_argument('--types',default='0011'); ap.add_argument('--time',type=float,default=20)
ap.add_argument('--maxpm',type=int,default=20000); ap.add_argument('--Tmax',type=int,default=20)
ap.add_argument('--wmin',type=int,default=1); ap.add_argument('--limit',type=int,default=10**9)
ap.add_argument('--workers',type=int,default=1); ap.add_argument('--Kmax',type=int,default=0); ap.add_argument('--shard',default='0/1'); ap.add_argument('--maxzero',type=int,default=99)
a=ap.parse_args()
n,m,Tw,r=a.n,a.m,a.Tw,a.r; types=[int(c) for c in a.types]; nt=max(types)+1
sh,ns=map(int,a.shard.split('/'))
def wvecs(m,total,mx,mn):
    if m==0:
        if total==0: yield ()
        return
    for x in range(min(mx,total-mn*(m-1)),mn-1,-1):
        if x*m<total: break
        for rest in wvecs(m-1,total-x,x,mn): yield (x,)+rest
F=1<<m
def run(w):
    wt=[0]*F
    for S in range(1,F):
        lo=S&-S; wt[S]=wt[S^lo]+w[lo.bit_length()-1]
    H=[S for S in range(F) if wt[S]==Tw]
    byLow={}
    for S in H: byLow.setdefault((S&-S).bit_length()-1,[]).append(S)
    pms=[]
    def rec(rem,cur):
        if len(pms)>a.maxpm: return
        if rem==0: pms.append(tuple(cur)); return
        lo=(rem&-rem).bit_length()-1
        for S in byLow.get(lo,[]):
            if S&rem==S: cur.append(S); rec(rem^S,cur); cur.pop()
    rec(F-1,[])
    if len(pms)<2 or len(pms)>a.maxpm: return None
    md=cp_model.CpModel()
    E=[[md.NewIntVar(-r,r,'') for x in range(m)] for t in range(nt)]
    Hset=sorted(set(S for M in pms for S in M)); hidx={S:k for k,S in enumerate(Hset)}
    L=[[None]*len(Hset) for t in range(nt)]
    for t in range(nt):
        for k,S in enumerate(Hset):
            l=md.NewBoolVar(''); s=sum(E[t][x] for x in range(m) if S>>x&1)
            md.Add(s>=0).OnlyEnforceIf(l); md.Add(s<=-1).OnlyEnforceIf(l.Not()); L[t][k]=l
        z=[md.NewBoolVar('') for M in pms]
        for zi,M in zip(z,pms):
            for S in M: md.AddImplication(zi,L[t][hidx[S]])
        md.AddBoolOr(z)
    if a.Kmax:
        for x in range(m):
            for t in range(nt): md.Add(E[t][x] >= -a.Kmax*w[x])
        for S in range(1,F):
            j=Tw-wt[S]
            if 1<=j<=3 and bin(S).count('1')*r > j*a.Kmax-1:
                for t in range(nt): md.Add(sum(E[t][x] for x in range(m) if S>>x&1) <= j*a.Kmax-1)
    base=2*r+1
    keys=[sum(E[t][x]*base**(nt-1-t) for t in range(nt)) for x in range(m)]
    for x in range(m-1):
        if w[x]==w[x+1]: md.Add(keys[x]>=keys[x+1])
    for t in range(nt):
        tot=sum(E[t]); md.Add(tot>=0)
        for M in pms: md.AddBoolOr([L[t][hidx[S]] for S in M])
    # no labelled perfect matching
    assigns=set(itertools.permutations(types))
    for M in pms:
        for asg in assigns:
            md.AddBoolOr([L[asg[j]][hidx[S]].Not() for j,S in enumerate(M)])
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=a.time; s.parameters.num_workers=a.workers
    st=s.Solve(md)
    if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return ('none' if st==cp_model.INFEASIBLE else 'unk', len(pms))
    e=[[s.Value(E[t][x]) for x in range(m)] for t in range(nt)]
    # minimal K
    K=1
    for t in range(nt):
        es=[0]*F
        for S in range(1,F):
            lo=S&-S; es[S]=es[S^lo]+e[t][lo.bit_length()-1]
        for S in range(F):
            j=Tw-wt[S]
            if j>=1: K=max(K, -(-(es[S]+1)//j))   # need es <= j*K-1
        for x in range(m):
            if e[t][x]<0:
                if w[x]==0: return ('unk',len(pms))
                K=max(K, -(-(-e[t][x])//w[x]))
    return ('found',len(pms),K,e)
cnt=0; t0=time.time(); best=None
for i,w in enumerate(wvecs(m,n*Tw,Tw,a.wmin)):
    if w.count(0)>a.maxzero: continue
    if i%ns!=sh: continue
    cnt+=1
    if cnt>a.limit: break
    res=run(w)
    if res and res[0]=='found':
        T=res[2]*Tw
        print('FOUND w=',w,'pms',res[1],'K',res[2],'T',T,'ratio',(T-1)/T,'e',res[3],flush=True)
    elif res and res[0]=='unk':
        print('UNK w=',w,'pms',res[1],flush=True)
print('done',cnt,'vectors in %.0fs'%(time.time()-t0),flush=True)
