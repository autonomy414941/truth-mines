"""First residue allocations in the degree-20 exact-multiplicity-nine boundary."""
from itertools import product
from pivot_lift import Ring
from weighted_pivot import initial_forms,show
from math import comb

MASKS=(149,229,233,261,293,329,369,521,609,613,641,649,781,797,1013,1017)
P=(3,6,-4,4,9,5,-7,-5,1)
R=Ring(9,1,P)
Z=(0,)*8;ONE=(1,)+(0,)*7
T=(0,1)+(0,)*6
def power(x,n):
    r=ONE
    while n:
        if n&1:r=R.fmul(r,x)
        n//=2
        if n:x=R.fmul(x,x)
    return r
roots=[Z,ONE,(13,)+(0,)*7,T]
while len(roots)<11:roots.append(power(roots[-1],19))
assert len(set(roots))==11
assert all(not any(R.fadd(R.fadd(power(t,10),t,-2),ONE)) for t in roots[1:])

def data(s):
    ks=[k for k in range(9,19) if s>>(k-9)&1];assert ks[0]==9
    H,_=initial_forms(s,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),9,10,9)
    cf=show(H,10)
    v=[next((c for m,c in cf.items() if m[i]),0) for i in range(len(ks))]
    return ks,v
def allocations(s):
    ks,v=data(s)
    j=next((i for i in range(1,len(ks)) if v[i]),None)
    if j is None:
        assert v[0]
        return
    J=[i for i in range(1,len(ks)) if i!=j]
    I=pow(v[j],-1,19)
    for tail in product(roots,repeat=len(J)):
        H=tuple((-I*((v[0] if k==0 else 0)+sum(v[i]*r[k] for i,r in zip(J,tail))))%19
                for k in range(8))
        if H not in roots:continue
        V=[Z]*len(ks);V[0]=ONE;V[j]=H
        for i,r in zip(J,tail):V[i]=r
        yield ks,V

if __name__=='__main__':
    for s in MASKS:
        a=list(allocations(s));nl=[j for _,v in a for j in v if any(j[1:])]
        print(s,data(s),len(a),len(nl),flush=True)
