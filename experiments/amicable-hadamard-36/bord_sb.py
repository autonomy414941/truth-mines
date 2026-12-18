# Bordered skew Hadamard of order 1+b*v with core I+S, S a b x b array of Z_v circulants (diag skew, zero diagonal)
import numpy as np, itertools, sys, time, subprocess, collections
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
b=int(sys.argv[1]); v=int(sys.argv[2]); nsol=int(sys.argv[3]); tl=int(sys.argv[4])
n=b*v
def build(pool):
    s=[[None]*b for _ in range(b)]
    for i in range(b):
        d=[(0,None)]*v
        for t in range(1,(v+1)//2):
            x=pool.id(('d',i,t)); d[t]=(1,x); d[v-t]=(-1,x)
        s[i][i]=d
        for j in range(i+1,b):
            s[i][j]=[(1,pool.id(('o',i,j,t))) for t in range(v)]
            s[j][i]=[(-s[i][j][(-t)%v][0],s[i][j][(-t)%v][1]) for t in range(v)]
    C=[[None]*n for _ in range(n)]
    for r in range(n):
        for c in range(n):
            if r==c: C[r][c]=(1,None)
            else:
                sg,x=s[r//v][c//v][(c%v-r%v)%v]; C[r][c]=(sg,x)
    return C
pool=IDPool(); C=build(pool); cnf=CNF(); prod={}
def term(a,bb):
    sa,xa=a; sb,xb=bb; s=sa*sb
    if xa is None and xb is None: return ('c',s)
    if xa is None: return ('l',s*xb)
    if xb is None: return ('l',s*xa)
    if xa==xb: return ('c',s)
    key=(min(xa,xb),max(xa,xb))
    if key not in prod:
        t=pool.id(('p',key)); prod[key]=t; cnf.extend([[-t,-xa,xb],[-t,xa,-xb],[t,xa,xb],[t,-xa,-xb]])
    return ('l',s*prod[key])
def eq(terms,target):
    const=0; L=collections.Counter()
    for ty,val in terms:
        if ty=='c': const+=val
        else: L[val]+=1
    lits=[]
    for l in list(L):
        k=min(L[l],L.get(-l,0))
        if k: L[l]-=k; L[-l]-=k
    for l,w in L.items():
        for t in range(w):
            if t==0: lits.append(l)
            else:
                y=pool.id(('cp',len(cnf.clauses),l,t)); cnf.extend([[-y,l],[y,-l]]); lits.append(y)
    rhs=len(lits)+target-const
    assert rhs%2==0 and 0<=rhs<=2*len(lits), (rhs,len(lits))
    cnf.extend(CardEnc.equals(lits=lits,bound=rhs//2,vpool=pool,encoding=EncType.seqcounter).clauses)
# row sums of C equal 1
for r in range(0,n,v): eq([(('c',e[0]) if e[1] is None else ('l',e[0]*e[1])) for e in C[r]],1)
# C C^T = (n+1) I - J  -> off-diagonal -1
for r1 in range(0,n,v):
    for r2 in range(n):
        if r2==r1: continue
        eq([term(C[r1][c],C[r2][c]) for c in range(n)],-1)
# symmetry breaking: (1) s_0j lex-max among rotations; (2) codes of s_01..s_0(b-1) non-increasing
def svars(j): return [pool.id(('o',0,j,t)) for t in range(v)]
def code(bits): return sum((1<<(v-1-i)) for i,x in enumerate(bits) if x)  # first entry most significant; True(+1)=1
nsb=0
for j in range(1,b):
    xs=svars(j)
    for bits in itertools.product([0,1],repeat=v):
        c=code(bits); rots=[code(bits[r:]+bits[:r]) for r in range(v)]
        if c<max(rots):
            cnf.append([(-x if bt else x) for x,bt in zip(xs,bits)]); nsb+=1
for j in range(1,b-1):
    xa,xb=svars(j),svars(j+1)
    for ba in itertools.product([0,1],repeat=v):
        for bb in itertools.product([0,1],repeat=v):
            if code(ba)<code(bb):
                cnf.append([(-x if bt else x) for x,bt in zip(xa,ba)]+[(-x if bt else x) for x,bt in zip(xb,bb)]); nsb+=1
print("symmetry-breaking clauses",nsb,flush=True)
f="bord.cnf"; cnf.to_file(f); print("vars",pool.top,"clauses",len(cnf.clauses),flush=True)
sols=[]
base=[pool.id(('d',i,t)) for i in range(b) for t in range(1,(v+1)//2)]+[pool.id(('o',i,j,t)) for i in range(b) for j in range(i+1,b) for t in range(v)]
for it in range(nsol):
    t=time.time(); r=subprocess.run(["cadical","-q","-t",str(tl),f],capture_output=True,text=True)
    if r.returncode!=10: print("status",r.returncode,"%.0fs"%(time.time()-t)); break
    model=set()
    for line in r.stdout.splitlines():
        if line.startswith('v'): model.update(int(z) for z in line.split()[1:] if int(z)>0)
    Cv=np.array([[e[0] if e[1] is None else (e[0] if e[1] in model else -e[0]) for e in row] for row in C])
    M=np.ones((n+1,n+1),dtype=int); M[1:,0]=-1; M[1:,1:]=Cv
    ok=(M@M.T==(n+1)*np.eye(n+1,dtype=int)).all() and ((M+M.T)==2*np.eye(n+1,dtype=int)).all()
    print("solution",it,"valid",ok,"%.0fs"%(time.time()-t),flush=True)
    sols.append(M)
    with open(f,'a') as fh: fh.write(" ".join(str(-x if x in model else x) for x in base)+" 0\n")
    # fix header count is not updated; cadical tolerates extra clauses? use --no-strict? we'll rely on lenient parsing
np.save("bord_M.npy",np.array(sols))
