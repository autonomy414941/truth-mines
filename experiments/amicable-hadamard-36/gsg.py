# GS arrays and typed partner search over an arbitrary abelian group (spec like "3x3" or "9")
import numpy as np, itertools, sys, time, collections
import mitm
def group(spec):
    mods=[int(x) for x in spec.split('x')]
    els=list(itertools.product(*[range(m) for m in mods])); idx={e:i for i,e in enumerate(els)}
    add=lambda a,b: idx[tuple((x+y)%m for x,y,m in zip(els[a],els[b],mods))]
    neg=lambda a: idx[tuple((-x)%m for x,m in zip(els[a],mods))]
    return len(els),add,neg
def setup(spec):
    global V,ADD,NEG,SUB
    V,ADD,NEG=group(spec); SUB=lambda a,b: ADD(a,NEG(b))
def dev(a): return np.array([[a[SUB(h,g)] for h in range(V)] for g in range(V)])
def Rm(): return np.array([[1 if ADD(g,h)==0 else 0 for h in range(V)] for g in range(V)])
def paf(a): return tuple(int(sum(a[g]*a[ADD(g,s)] for g in range(V))) for s in range(1,V))
def quads(limit=None):
    pairs=[]; seen=set()
    for g in range(1,V):
        if g not in seen and NEG(g)!=g: pairs.append(g); seen.add(g); seen.add(NEG(g))
    A1=[]
    for bits in itertools.product([1,-1],repeat=len(pairs)):
        a=np.zeros(V,int); a[0]=1
        for g,b in zip(pairs,bits): a[g]=b; a[NEG(g)]=-b
        A1.append(a)
    allseq=[np.array(b) for b in itertools.product([1,-1],repeat=V)]
    P=[np.array(paf(a)) for a in allseq]
    right=collections.defaultdict(list)
    for i in range(len(allseq)):
        for j in range(i,len(allseq)): right[tuple(-(P[i]+P[j]))].append((i,j))
    out=[]
    for a in A1:
        pa=np.array(paf(a))
        for j,b in enumerate(allseq):
            for (i3,i4) in right.get(tuple(pa+P[j]),[]):
                out.append((a,b,allseq[i3],allseq[i4]))
                if limit and len(out)>=limit: return out
    return out
def gs(a1,a2,a3,a4):
    R=Rm(); A1,A2,A3,A4=map(dev,(a1,a2,a3,a4))
    return np.block([[A1,A2@R,A3@R,A4@R],[-A2@R,A1,A4.T@R,-A3.T@R],[-A3@R,-A4.T@R,A1,A2.T@R],[-A4@R,A3.T@R,-A2.T@R,A1]])
def param(typing,k=4):
    n=k*V; cols=[]
    for i in range(k):
        for j in range(i,k):
            t=typing[(i,j)]
            if i==j and t==1:
                done=set()
                for r in range(V):
                    if r in done: continue
                    cl={r,NEG(r)}; done|=cl
                    E=np.zeros((n,n),int)
                    for g in range(V):
                        for h in range(V):
                            if SUB(h,g) in cl: E[i*V+g,j*V+h]=1
                    cols.append(E.ravel())
            else:
                for r in range(V):
                    E=np.zeros((n,n),int)
                    for g in range(V):
                        for h in range(V):
                            if (SUB(h,g) if t==1 else ADD(g,h))==r: E[i*V+g,j*V+h]=1; E[j*V+h,i*V+g]=1
                    cols.append(E.ravel())
    return np.array(cols).T
if __name__=="__main__":
    spec=sys.argv[1]; cnt=int(sys.argv[2]); mode=sys.argv[3]; seed=int(sys.argv[4]) if len(sys.argv)>4 else 0
    setup(spec); k=4; n=4*V; keys=[(i,j) for i in range(k) for j in range(i,k)]
    PRI=[(1,1,2,1,2,1,1,1,1,2),(1,1,1,2,2,1,1,2,1,1),(1,2,1,1,1,1,1,2,1,2),(2,1,1,1,2,2,2,2,2,2),(2,1,1,2,2,2,1,2,1,2),(2,1,2,2,2,1,1,2,2,2)]
    ORDER=PRI if mode=='pri' else list(itertools.product([1,2],repeat=10))
    t0=time.time(); Q=quads(); print(spec,"GS quads",len(Q),"%.0fs"%(time.time()-t0),flush=True)
    PH={tt:param(dict(zip(keys,tt))) for tt in ORDER}
    rng=np.random.default_rng(seed); nf=0
    for t,i in enumerate(rng.permutation(len(Q))[:cnt]):
        M=gs(*Q[i]); assert (M@M.T==n*np.eye(n,dtype=int)).all() and ((M+M.T)==2*np.eye(n,dtype=int)).all()
        hit=None; t1=time.time()
        for tt in ORDER:
            sols,d=mitm.search(M,PH[tt])
            if sols: hit=(tt,sols[0]); break
        print(t,i,("FOUND",hit[0]) if hit else "none","%.1fs"%(time.time()-t1),flush=True)
        if hit: nf+=1; np.save(f"gsg_found_{spec}_{i}.npy",np.stack([M,hit[1]]))
    print("found",nf,"of",cnt)
