from check_mult9_boundary_second import *
from pivot_lift import Ring
s=1017
ks,used,V=next(lattice(s));assert [ks[i] for i in used]==[9,17,18]
print('initial',[(ks[i],roots.index(V[i])) for i in used],flush=True)
for j,F in enumerate(roots):
    v=V[:];v[ks.index(16)]=F;U=sorted(set(v)-{Z});W={k:U.index(x) if any(x) else None for k,x in zip(ks,v)}
    small=all(not any(x[1:]) for x in U)
    rr=Ring(9,scale(s),(0,1) if small else P)
    eq=rr.reject(s,W,[1]*len(U),[x[:1] if small else x for x in U],[10]+[10]*len(U),2,9)
    print(j,eq,flush=True)
