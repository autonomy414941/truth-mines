import mitm, typed as T, partner as P, numpy as np, sys, time, itertools
v=int(sys.argv[1]); cnt=int(sys.argv[2]); seed=int(sys.argv[3]); mode=sys.argv[4]
k=4; n=4*v; keys=[(i,j) for i in range(k) for j in range(i,k)]
PRI=[(1,1,2,1,2,1,1,1,1,2),(1,1,1,2,2,1,1,2,1,1),(1,2,1,1,1,1,1,2,1,2)]
ALL=list(itertools.product([1,2],repeat=len(keys)))
PRI2=[(2,1,1,1,2,2,2,2,2,2),(2,1,1,2,2,2,1,2,1,2),(2,1,2,2,2,1,1,2,2,2)]
ORDER=PRI if mode=='pri' else (PRI2 if mode=='pri2' else ALL)
PH={}
qs=P.gs_quads(v); print("v",v,"quads",len(qs),"typings",len(ORDER),flush=True)
rng=np.random.default_rng(seed); nf=0
for t,i in enumerate(rng.permutation(len(qs))[:cnt]):
    M=P.gs(*qs[i]); t0=time.time(); hit=None; dmax=0
    for tt in ORDER:
        if tt not in PH: PH[tt]=T.param(v,k,dict(zip(keys,tt)))
        sols,d=mitm.search(M,PH[tt]); dmax=max(dmax,d)
        if sols: hit=(tt,sols[0]); break
    print(t,i,("FOUND",hit[0]) if hit else "none","dmax",dmax,"%.1fs"%(time.time()-t0),flush=True)
    if hit: nf+=1; np.save(f"mitm_found_{v}_{i}.npy",np.stack([M,hit[1]]))
print("found",nf,"of",cnt)
