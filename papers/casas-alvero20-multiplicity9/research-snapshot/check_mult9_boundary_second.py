from check_mult9_boundary_m1 import *
from math import comb
from functools import lru_cache

def scale(s):
    g=[0]*20
    for k in range(18,1,-1):
        if k<9 or s>>(k-9)&1:
            g[k]=(-comb(20,k)//19-sum(comb(j,k)*g[j] for j in range(k+1,19)))%19
    L=(comb(20,10)//19+sum(comb(j,10)*g[j] for j in range(10,19)))%19
    return L*pow(17,-1,19)%19
@lru_cache(None)
def pw(v,n):return power(v,n)
@lru_cache(None)
def inv(v):return power(v,19**8-2)
def val(F,V):
    z=Z
    for a,k in F:
        w=(a,)+(0,)*7
        for v,j in zip(V,k):
            if j:w=R.fmul(w,pw(v,j))
        z=R.fadd(z,w)
    return z
def coeff(F,weight,K):
    return [(c*pow(K,1-v,19)%19,k) for (w,v,k),c in F.items() if w==weight]
def lattice(s):
    ks,data0=data(s);K=scale(s)
    h,q=initial_forms(s,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),9,11,9)
    H0,H1=coeff(h,10,K),coeff(h,11,K);E1=coeff(q,11,K)
    used=[i for i in range(len(ks)) if data0[i] or any(k[i] for c,k in H1) or any(k[i] for c,k in E1)]
    D0=inv((9*K%19,)+(0,)*7)
    def D(r):
        return inv(R.fmul((K,)+(0,)*7,R.fadd((17,)+(0,)*7,pw(r,9),10)))
    for V0 in product(roots,repeat=len(used)-1):
        V=[Z]*len(ks);V[0]=ONE
        for i,v in zip(used[1:],V0):V[i]=v
        if any(val(H0,V)):continue
        S=val(H1,V);b0=R.fmul(D0,val(E1,(*V,ONE)))
        S=R.fadd(S,b0,-data0[0])
        for i,v in enumerate(V[1:],1):
            if not data0[i] or not any(v):continue
            w=R.fmul(D(v),R.fadd(val(E1,(*V,v)),b0,-K))
            S=R.fadd(S,w,-data0[i])
        if not any(S):yield ks,used,V
if __name__=='__main__':
    for s in MASKS:
        out=list(lattice(s))
        print(s,len(out),[(tuple(ks[i] for i in used),[roots.index(V[i]) for i in used]) for ks,used,V in out[:15]],flush=True)
