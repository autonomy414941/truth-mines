from check_mult9_boundary_m1 import allocations
from pivot_lift import Ring
from math import comb

def scale(s):
    g=[0]*20
    for k in range(18,1,-1):
        if k<9 or s>>(k-9)&1:
            g[k]=(-comb(20,k)//19-sum(comb(j,k)*g[j] for j in range(k+1,19)))%19
    L=(comb(20,10)//19+sum(comb(j,10)*g[j] for j in range(10,19)))%19
    return L*pow(17,-1,19)%19
for s in (149,261,293,329,521,641):
    for ks,V in allocations(s):
        assert all(not any(v[1:]) for v in V)
        r=sorted({u[0] for u in V if u[0]})
        W={k:r.index(v[0]) if v[0] else None for k,v in zip(ks,V)}
        D=Ring(9,scale(s)).reject(s,W,[1]*len(r),[(x,) for x in r],[10]+[10]*len(r),5,9)
        print(s,V,D,flush=True)
