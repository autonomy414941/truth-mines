import mitm, typed as T, partner as P, prop, numpy as np, sys, time, itertools, collections
v=int(sys.argv[1]); want=sys.argv[2]; seed=int(sys.argv[3])
k=4; n=4*v; keys=[(i,j) for i in range(k) for j in range(i,k)]
qs=P.gs_quads(v); rng=np.random.default_rng(seed)
for i in rng.permutation(len(qs)):
    if (want=='noprop' and not prop.prop(qs[i])) or want=='any': break
M=P.gs(*qs[i]); print("v",v,"quad",i,"prop",prop.prop(qs[i]),flush=True)
t0=time.time(); dist=collections.Counter(); found=[]
for c,tt in enumerate(itertools.product([1,2],repeat=10)):
    Phi=T.param(v,k,dict(zip(keys,tt)))
    sols,d=mitm.search(M,Phi); dist[d]+=1
    if sols: found.append(tt); print("FOUND",tt,flush=True); np.save(f"all_found_{v}_{i}.npy",np.stack([M,sols[0]]))
    if c%64==63: print(c+1,"typings","%.0fs"%(time.time()-t0),"dims",dict(sorted(dist.items())),"found",len(found),flush=True)
print("DONE found",len(found),found[:5])
