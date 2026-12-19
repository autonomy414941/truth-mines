from check_mult9_boundary_second import *
from pivot_lift import Ring
for s in (229,797):
    found=[];n=0
    for ks,used,V0 in lattice(s):
        J=[i for i in range(len(ks)) if i not in used]
        for T in product(roots,repeat=len(J)):
            V=V0[:]
            for i,u in zip(J,T):V[i]=u
            U=sorted(set(V)-{Z});W={j:U.index(v) if any(v) else None for j,v in zip(ks,V)}
            rational=all(not any(v[1:]) for v in U)
            r=Ring(9,scale(s),(0,1) if rational else P)
            A=[v[:1] if rational else v for v in U]
            D=r.reject(s,W,[1]*len(U),A,[10]+[10]*len(U),3,9)
            n+=1
            if not D:found.append([roots.index(u) for u in V])
    print(s,n,found,flush=True)
