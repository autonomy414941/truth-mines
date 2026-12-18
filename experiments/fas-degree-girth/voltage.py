import os
# Search Z_N voltage lifts of small cubic base multidigraphs (vertex types in1/out2 or in2/out1)
# for lifts with directed girth >= G admitting a fractional packing of G-cycles saturating every arc,
# with G not dividing the number of arcs  ->  fas(lift) >= ceil(a/G) > a/G.
import itertools, sys, numpy as np
from scipy.optimize import linprog
G=int(sys.argv[1]) if len(sys.argv)>1 else 7
m=int(sys.argv[2]) if len(sys.argv)>2 else 4
NMAX=int(sys.argv[3]) if len(sys.argv)>3 else 24
def bases(m):
    seen=set(); out=[]
    for types in itertools.product([0,1],repeat=m):   # 0: in1/out2, 1: in2/out1
        if sum(types)!=m//2: continue
        outs=[v for v in range(m) for _ in range(2 if types[v]==0 else 1)]
        ins=[v for v in range(m) for _ in range(1 if types[v]==0 else 2)]
        for perm in set(itertools.permutations(ins)):
            arcs=tuple(sorted(zip(outs,perm)))
            # canonical form under vertex relabeling
            best=min(tuple(sorted((p[u],p[v]) for u,v in arcs)) for p in itertools.permutations(range(m)))
            if best in seen: continue
            seen.add(best)
            # connected (weakly)
            adj={v:set() for v in range(m)}
            for u,v in best: adj[u].add(v); adj[v].add(u)
            st=[0]; vis={0}
            while st:
                x=st.pop()
                for y in adj[x]:
                    if y not in vis: vis.add(y); st.append(y)
            if len(vis)<m: continue
            out.append(best)
    return out
def closed_walks(arcs, L):
    # all closed walks (as arc index tuples) of length exactly L, rooted (all rotations included)
    outa={}
    for i,(u,v) in enumerate(arcs): outa.setdefault(u,[]).append(i)
    res=[]
    def go(start, x, path):
        if len(path)==L:
            if x==start: res.append(tuple(path))
            return
        for i in outa.get(x,[]):
            go(start, arcs[i][1], path+[i])
    for s in set(u for u,v in arcs): go(s,s,[])
    return res
found=0
B=bases(m); print("bases:",len(B), flush=True)
for arcs in B:
    ne=len(arcs)
    short=[closed_walks(arcs,L) for L in range(1,G)]
    shortvec=[]
    for lst in short:
        for w in lst:
            vec=[0]*ne
            for i in w: vec[i]+=1
            shortvec.append(vec)
    # parallel arcs: same endpoints -> must have different voltages
    par=[(i,j) for i in range(ne) for j in range(i+1,ne) if arcs[i]==arcs[j]]
    for (i,j) in par:
        vec=[0]*ne; vec[i]=1; vec[j]=-1; shortvec.append(vec)
    shortvec=np.array(shortvec,dtype=np.int64) if shortvec else np.zeros((0,ne),dtype=np.int64)
    wG=closed_walks(arcs,G)
    # rotation classes
    cls={}
    for w in wG:
        k=min(w[r:]+w[:r] for r in range(G))
        cls[k]=1
    wG=list(cls.keys())
    Gvec=np.array([[w.count(i) for i in range(ne)] for w in wG],dtype=np.int64) if wG else np.zeros((0,ne),dtype=np.int64)
    # spanning tree: fix voltages of a spanning tree to 0 (undirected BFS)
    tree=set(); vis={arcs[0][0]}; changed=True
    while changed:
        changed=False
        for i,(u,v) in enumerate(arcs):
            if (u in vis) != (v in vis): tree.add(i); vis.add(u); vis.add(v); changed=True
    free=[i for i in range(ne) if i not in tree]
    for N in range(3,NMAX+1):
        if (N*ne)%G==0: continue
        grid=np.array(list(itertools.product(range(N),repeat=len(free))),dtype=np.int64)
        if len(free)>0: grid=grid[grid[:,0]<=N//2] if True else grid
        volt=np.zeros((len(grid),ne),dtype=np.int64); volt[:,free]=grid
        ok=np.ones(len(grid),dtype=bool)
        if len(shortvec): ok &= np.all((volt@shortvec.T)%N!=0,axis=1)
        idx=np.nonzero(ok)[0]
        if len(idx)==0: continue
        for t in idx:
            vt=volt[t]
            zero=[k for k in range(len(wG)) if (Gvec[k]@vt)%N==0]
            if not zero: continue
            M=Gvec[zero].T.astype(float)     # ne x cycles: n_A(C)
            # each arc covered at least once by some cycle?
            if np.any(M.sum(axis=1)==0): continue
            r=linprog(-np.ones(len(zero)),A_ub=M,b_ub=np.ones(ne),bounds=(0,None),method='highs')
            if r.status!=0: continue
            val=-r.fun*N    # fractional cycle packing value in the lift
            a=N*ne
            if val > (a/G)-1e-9:
                import math
                print("FOUND base",arcs,"N",N,"volt",list(vt),"arcs",a,"frac packing",val,"a/G",a/G,"fas>=",math.ceil(val-1e-9), flush=True)
                found+=1
                if found>5: sys.exit(0)
print("done, found",found)
