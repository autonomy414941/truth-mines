# Lattice lifts: T subset of {0..k}^N.  A generic linear image of T in R^3 is all-even iff |T| is even and,
# for every subspace U spanned by differences of T with dim U <= 2, the number of cosets of U meeting T is even.
import sys, itertools, math, time, random
from pycryptosat import Solver
def gcdn(v):
    g=0
    for c in v: g=math.gcd(g,abs(c))
    return g
def norm(v):
    g=gcdn(v); v=tuple(c//g for c in v)
    for c in v:
        if c: return v if c>0 else tuple(-x for x in v)
    return v
def wedge2(a,b):
    N=len(a); return tuple(a[i]*b[j]-a[j]*b[i] for i in range(N) for j in range(i+1,N))
def wedge3(a,b,c):
    N=len(a); out=[]
    for i,j,k in itertools.combinations(range(N),3):
        out.append(a[i]*(b[j]*c[k]-b[k]*c[j])-a[j]*(b[i]*c[k]-b[k]*c[i])+a[k]*(b[i]*c[j]-b[j]*c[i]))
    return tuple(out)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def key_fun(U):
    kind,data=U
    if kind=='L': return lambda t: wedge2(data,t)
    d1,d2=data; return lambda t: wedge3(d1,d2,t)
def ukey(kind,vecs):
    if kind=='L': return ('L',norm(vecs[0]))
    return ('P',norm(wedge2(*vecs)))
import os
MAXDIM=int(os.environ.get('LAT_MAXDIM','2'))
def violated(T, maxret=100, all_=False):
    out=[]; seen=set()
    if len(T)%2: out.append(None)
    for a,b in itertools.combinations(T,2):
        d=norm(sub(b,a)); k=('L',d)
        if k in seen: continue
        seen.add(k)
        if all_ or len(set(wedge2(d,t) for t in T))%2: out.append((k,('L',d)))
    for a,b,c in (itertools.combinations(T,3) if MAXDIM>=2 else []):
        d1=sub(b,a); d2=sub(c,a); w=wedge2(d1,d2)
        if not any(w): continue
        k=('P',norm(w))
        if k in seen: continue
        seen.add(k)
        if all_ or len(set(wedge3(d1,d2,t) for t in T))%2: out.append((k,('P',(d1,d2))))
    random.shuffle(out)
    return out[:maxret], len(out)
def run(N,k,tlimit,minpts=0):
    pts=list(itertools.product(range(k+1),repeat=N))
    idx={p:i+1 for i,p in enumerate(pts)}; nv=[len(pts)]
    def newvar(): nv[0]+=1; return nv[0]
    import os
    if os.environ.get('LAT_CNF'):
        from cnfxor import CNFXorSolver; s=CNFXorSolver(newvar)
    else: s=Solver(threads=1)
    added=set()
    s.add_xor_clause(list(range(1,len(pts)+1)),False)
    for i in range(N): s.add_clause([idx[p] for p in pts if p[i]==0])
    def add(kk,U):
        if kk in added: return False
        added.add(kk); f=key_fun(U); cls={}
        for p in pts: cls.setdefault(f(p),[]).append(idx[p])
        occ=[]
        for vs in cls.values():
            if len(vs)==1: occ.append(vs[0]); continue
            y=newvar(); s.add_clause([-y]+vs)
            for v in vs: s.add_clause([y,-v])
            occ.append(y)
        s.add_xor_clause(occ,False); return True
    for i in range(N):
        e=tuple(1 if j==i else 0 for j in range(N)); add(('L',e),('L',e))
    if minpts:
        from lae import atmost
        atmost(s,[-idx[p] for p in pts],len(pts)-minpts,newvar)
    t0=time.time(); it=0
    while time.time()-t0<tlimit:
        it+=1
        sat,sol=s.solve()
        if not sat: print('N',N,'k',k,'UNSAT it',it,'cons',len(added),'t %.1f'%(time.time()-t0),flush=True); return None
        T=[p for p in pts if sol[idx[p]]]
        viol,nvio=violated(T)
        if it%10==0 or nvio==0: print('it',it,'|T|',len(T),'viol',nvio,'cons',len(added),'t %.1f'%(time.time()-t0),flush=True)
        if nvio==0:
            print('FOUND',T,flush=True); return T
        new=sum(1 for v in viol if v and add(*v))
        extra,_=violated(T,maxret=200,all_=True)
        new+=sum(1 for v in extra if v and add(*v))
        if new==0: print('stuck'); return None
    print('timeout',flush=True)
if __name__=='__main__':
    run(int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]) if len(sys.argv)>4 else 10)
