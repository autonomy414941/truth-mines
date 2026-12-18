# Skew-Hadamard of order f+b*v with a skew automorphism of prime order v: f fixed points, b regular orbits.
# Normal form: indices = f fixed points, then b orbits of size v. Fixed block F skew-type (diag 1).
# Fixed-to-orbit entries constant per orbit; first fixed row normalised to +1 (signs on orbits / fixed points).
import numpy as np, itertools, sys, time, subprocess, collections
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
f=int(sys.argv[1]); b=int(sys.argv[2]); v=int(sys.argv[3]); tl=int(sys.argv[4]); sb=len(sys.argv)>5 and sys.argv[5]=='sb'
n=f+b*v; pool=IDPool(); cnf=CNF()
def lit(s,x): return (s,x)
M=[[None]*n for _ in range(n)]
for i in range(f):
    M[i][i]=(1,None)
    for j in range(i+1,f):
        if i==0: M[i][j]=(1,None)
        else: M[i][j]=(1,pool.id(('F',i,j)))
        M[j][i]=(-M[i][j][0],M[i][j][1])
for i in range(f):
    for o in range(b):
        e=(1,None) if i==0 else (1,pool.id(('B',i,o)))
        for t in range(v):
            M[i][f+o*v+t]=e; M[f+o*v+t][i]=(-e[0],e[1])
s=[[None]*b for _ in range(b)]
for i in range(b):
    d=[(0,None)]*v
    for t in range(1,(v+1)//2):
        x=pool.id(('d',i,t)); d[t]=(1,x); d[v-t]=(-1,x)
    s[i][i]=d
    for j in range(i+1,b):
        s[i][j]=[(1,pool.id(('o',i,j,t))) for t in range(v)]
        s[j][i]=[(-s[i][j][(-t)%v][0],s[i][j][(-t)%v][1]) for t in range(v)]
for r in range(b*v):
    for c in range(b*v):
        R,C=f+r,f+c
        if r==c: M[R][C]=(1,None)
        else: M[R][C]=s[r//v][c//v][(c%v-r%v)%v]
prod={}
def term(a,bb):
    sa,xa=a; sb_,xb=bb; sg=sa*sb_
    if xa is None and xb is None: return ('c',sg)
    if xa is None: return ('l',sg*xb)
    if xb is None: return ('l',sg*xa)
    if xa==xb: return ('c',sg)
    key=(min(xa,xb),max(xa,xb))
    if key not in prod:
        t=pool.id(('p',key)); prod[key]=t; cnf.extend([[-t,-xa,xb],[-t,xa,-xb],[t,xa,xb],[t,-xa,-xb]])
    return ('l',sg*prod[key])
seen=set()
def eq(terms,target):
    const=0; L=collections.Counter()
    for ty,val in terms:
        if ty=='c': const+=val
        else: L[val]+=1
    for l in list(L):
        k=min(L[l],L.get(-l,0))
        if k: L[l]-=k; L[-l]-=k
    key=(const,tuple(sorted((l,w) for l,w in L.items() if w)),target)
    if key in seen: return True
    seen.add(key)
    lits=[]
    for l,w in L.items():
        for t in range(w):
            if t==0: lits.append(l)
            else:
                y=pool.id(('cp',len(cnf.clauses),l,t)); cnf.extend([[-y,l],[y,-l]]); lits.append(y)
    rhs=len(lits)+target-const
    if rhs%2 or rhs<0 or rhs>2*len(lits): return False
    if lits: cnf.extend(CardEnc.equals(lits=lits,bound=rhs//2,vpool=pool,encoding=EncType.seqcounter).clauses)
    return True
reps=list(range(f))+[f+o*v for o in range(b)]
ok=True
for r1 in reps:
    for r2 in range(n):
        if r2==r1: continue
        ok&=eq([term(M[r1][c],M[r2][c]) for c in range(n)],0)
if not ok: print("f b v",f,b,v,"TRIVIALLY UNSAT (parity/range)"); sys.exit()
if sb and b>1:
    def code(bits): return sum((1<<(v-1-i)) for i,x in enumerate(bits) if x)
    # use first orbit's row blocks s_0j, j>=1 : lex-max rotation (orbit shifts), sorted codes (perm of orbits 1..b-1)
    # only valid if fixed-to-orbit borders are invariant: borders are constant per orbit, so shifts are fine; orbit perms
    # also permute border columns B[i][o] -> ordering by code only among orbits; we break perms only by codes, which is
    # sound only if we sort by (code) and borders follow: permutation is a symmetry, so sorting is fine.
    def sv(j): return [s[0][j][t][1] for t in range(v)]
    for j in range(1,b):
        xs=sv(j)
        for bits in itertools.product([0,1],repeat=v):
            if code(bits)<max(code(bits[r:]+bits[:r]) for r in range(v)):
                cnf.append([(-x if bt else x) for x,bt in zip(xs,bits)])
    for j in range(1,b-1):
        xa,xb=sv(j),sv(j+1)
        for ba in itertools.product([0,1],repeat=v):
            for bb in itertools.product([0,1],repeat=v):
                if code(ba)<code(bb): cnf.append([(-x if bt else x) for x,bt in zip(xa,ba)]+[(-x if bt else x) for x,bt in zip(xb,bb)])
fn=f"f{f}_b{b}_v{v}.cnf"; cnf.to_file(fn)
t=time.time(); r=subprocess.run(["cadical","-q","-t",str(tl),fn],capture_output=True,text=True)
res={10:"SAT",20:"UNSAT"}.get(r.returncode,"UNKNOWN")
extra=""
if res=="SAT":
    model=set()
    for line in r.stdout.splitlines():
        if line.startswith('v'): model.update(int(z) for z in line.split()[1:] if int(z)>0)
    Mv=np.array([[e[0] if e[1] is None else (e[0] if e[1] in model else -e[0]) for e in row] for row in M])
    extra="valid=%s"%bool((Mv@Mv.T==n*np.eye(n,dtype=int)).all() and ((Mv+Mv.T)==2*np.eye(n,dtype=int)).all())
if res=="SAT": np.save(f"M_f{f}_b{b}_v{v}.npy",Mv)
print("order",n,"f b v",f,b,v,"sb" if sb else "","vars",pool.top,"clauses",len(cnf.clauses),res,extra,"%.0fs"%(time.time()-t),flush=True)
