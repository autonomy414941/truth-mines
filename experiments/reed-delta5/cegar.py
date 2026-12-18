import sys, subprocess, random, time, itertools
QCOL=4
from col import schrijver
class CNF:
    def __init__(s): s.n=0; s.cl=[]
    def new(s): s.n+=1; return s.n
    def add(s,c): s.cl.append(c)
    def atmost(s,lits,k):
        # sequential counter
        n=len(lits)
        if k>=n: return
        if k==0:
            for l in lits: s.add([-l]); 
            return
        R=[[s.new() for j in range(k)] for i in range(n)]
        for i in range(n):
            s.add([-lits[i],R[i][0]])
            if i>0:
                for j in range(k): s.add([-R[i-1][j],R[i][j]])
                for j in range(1,k): s.add([-lits[i],-R[i-1][j-1],R[i][j]])
                s.add([-lits[i],-R[i-1][k-1]])
    def solve(s,extra=[]):
        cl=s.cl+extra
        txt='p cnf %d %d\n'%(s.n,len(cl))+'\n'.join(' '.join(map(str,c))+' 0' for c in cl)+'\n'
        r=subprocess.run(['cadical','-q'],input=txt,capture_output=True,text=True)
        if r.returncode==20: return None
        assert r.returncode==10, r.stdout[-300:]
        val=set()
        for line in r.stdout.split('\n'):
            if line.startswith('v'):
                for x in line.split()[1:]:
                    x=int(x)
                    if x>0: val.add(x)
        return val
def color4(nv,F,Hedges,q=4):
    q=QCOL
    c=CNF(); var=lambda v,k: v*q+k+1; c.n=nv*q
    for v in range(nv): c.add([var(v,k) for k in range(q)])
    for a,b in F:
        for k in range(q): c.add([-var(a,k),-var(b,k)])
    if F: c.add([var(F[0][0],0)]); c.add([var(F[0][1],1)])
    val=c.solve()
    if val is None: return None
    col=[next(k for k in range(q) if var(v,k) in val) for v in range(nv)]
    return col
def improve(nv,col,Fset,Hadj,q=None,iters=2000,rng=random):
    # local moves keeping F proper, reduce #monochromatic H edges
    q=QCOL if q is None else q
    col=list(col)
    def mono(): return sum(1 for v in range(nv) for w in Hadj[v] if w>v and col[v]==col[w])
    cur=mono()
    for it in range(iters):
        v=rng.randrange(nv); k=rng.randrange(q)
        if k==col[v]: continue
        if any(col[w]==k for w in Hadj[v] if (min(v,w),max(v,w)) in Fset): continue
        delta=sum(1 for w in Hadj[v] if col[w]==k)-sum(1 for w in Hadj[v] if col[w]==col[v])
        if delta<=0: col[v]=k; cur+=delta
    return col
def run(nv,H,D,mindeg=None,maxit=100000,seed=0):
    rng=random.Random(seed)
    Hadj=[[] for _ in range(nv)]
    for a,b in H: Hadj[a].append(b); Hadj[b].append(a)
    base=CNF(); ev={}
    for e in H: ev[e]=base.new()
    inc=[[] for _ in range(nv)]
    for (a,b),x in ev.items(): inc[a].append(x); inc[b].append(x)
    for v in range(nv):
        base.atmost(inc[v],D)
        # degree 0 or >= mindeg: if any incident edge used then at least mindeg used
        mindeg=QCOL if mindeg is None else mindeg
    if mindeg>1:
            neg=[-x for x in inc[v]]
            # at least mindeg true among inc  <=> at most len-mindeg false ; conditional on used s_v
            s=base.new()
            for x in inc[v]: base.add([-x,s])
            # encode: s -> atmost(len-mindeg) of neg ; do via counter on neg with guard
            n0=base.n; cl0=len(base.cl)
            sub=CNF(); sub.n=base.n
            sub.atmost(neg,len(inc[v])-mindeg)
            base.n=sub.n
            for c in sub.cl: base.add(c+[-s])
    t0=time.time(); it=0; ncl=0
    while it<maxit:
        it+=1
        val=base.solve()
        if val is None: print('UNSAT: no subgraph with maxdeg<=%d'%D, 'iters',it,'time %.1f'%(time.time()-t0)); return None
        F=[e for e in H if ev[e] in val]
        col=color4(nv,F,H)
        if col is None:
            print('FOUND non-4-colorable F with maxdeg<=%d, |F|=%d'%(D,len(F))); return F
        Fset=set(F)
        for rep in range(3):
            col2=improve(nv,col,Fset,Hadj,rng=rng)
            mono=[e for e in H if col2[e[0]]==col2[e[1]]]
            base.add([ev[e] for e in mono]); ncl+=1
        if it%50==0: print('it',it,'|F|',len(F),'lastclause',len(mono),'time %.1f'%(time.time()-t0),flush=True)
if __name__=='__main__':
    n,k,D=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
    nv,H=schrijver(n,k)
    F=run(nv,H,D)
    if F: print(F)
