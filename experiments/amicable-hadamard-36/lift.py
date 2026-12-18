import numpy as np, sys, time, re, collections, itertools
import partner as P, typed as T, mitm
import compress as C0
v=9; k=4; keys=[(i,j) for i in range(k) for j in range(i,k)]
per=int(sys.argv[1]); maxlive=int(sys.argv[2]); seed=int(sys.argv[3]) if len(sys.argv)>3 else 0
t0=time.time(); qs=P.gs_quads(v); Q=np.array([np.stack(q) for q in qs],dtype=np.int8)  # N x 4 x 9
comp=Q.reshape(len(Q),4,3,3).sum(axis=2).astype(np.int64)  # [s,t] -> sum over s gives t
code=np.zeros(len(Q),dtype=np.int64)
for c in comp.reshape(len(Q),-1).T: code=code*8+(c+3)
order=np.argsort(code); cs=code[order]
print("indexed",len(Q),"%.0fs"%(time.time()-t0),flush=True)
def ccode(qd):
    c=0
    for x in np.concatenate(qd): c=c*8+(int(x)+3)
    return c
live=[]
for line in open('compress2.log'):
    m=re.match(r"LIVE (\d+) (\d+) (\d+)",line)
    if m: live.append((int(m.group(1)),tuple(int(ch) for ch in m.group(2))))
rng=np.random.default_rng(seed); rng.shuffle(live)
PH={}; tried=0; found=0
for qi,tt in live[:maxlive]:
    cc=ccode(C0.quads[qi]); lo=np.searchsorted(cs,cc,'left'); hi=np.searchsorted(cs,cc,'right')
    idx=order[lo:hi]
    if tt not in PH: PH[tt]=T.param(v,k,dict(zip(keys,tt)))
    sel=rng.permutation(idx)[:per]; nf=0
    for i in sel:
        M=P.gs(*qs[i]); sols,d=mitm.search(M,PH[tt]); tried+=1
        if sols:
            nf+=1; found+=1; np.save(f"lift_found_{i}.npy",np.stack([M,sols[0]])); print("FOUND",i,tt,flush=True)
    print("live",qi,"".join(map(str,tt)),"lifts",len(idx),"tried",len(sel),"found",nf,"%.0fs"%(time.time()-t0),flush=True)
print("DONE tried",tried,"found",found)
