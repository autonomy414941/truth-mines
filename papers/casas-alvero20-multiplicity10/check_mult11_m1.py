"""Multiplicity 11, the four masks with first nonzero correction m=1."""
from itertools import product
from check_masks import initial_mask,h_residue,exact_centered
from padic_lift import Ring
from weighted_descent import initial_forms,show

def powf(R,x,n):
    v=R.one[:R.d]
    for _ in range(n):v=R.fmul(v,x)
    return v

for mask in (45,181,281,397):
    L=h_residue(initial_mask(mask),11)
    R=Ring(8,-L,(1,0,1))
    mu=[x for x in product(range(19),repeat=2) if powf(R,x,8)==(1,0)]
    assert len(mu)==8
    ks=[k for k in range(11,19) if mask>>(k-10)&1]
    W={10:None}|{k:i for i,k in enumerate(ks)}
    h,e=initial_forms(mask,W,[1]*(len(ks)+1),8,9)
    cf=show(h,9)
    found=[];n=0
    for k in range(len(ks)):
        for tail in product([(0,0),*mu],repeat=len(ks)-k-1):
            V=((0,0),)*k+((1,0),)+tail
            H=(0,0)
            for p,c in cf.items():
                z=(c,0)
                for x,d in zip(V,p):
                    z=R.fmul(z,powf(R,x,d))
                H=R.fadd(H,z)
            if any(H):continue
            n+=1
            U=sorted(set(V)-{(0,0)})
            w={10:None}|{k:U.index(u) if any(u) else None for k,u in zip(ks,V)}
            Q=R.reject(mask,w,[1]*len(U),U,[9]*(len(U)+1),5)
            if not Q:found.append(V)
    assert sum(k*a for k,a in enumerate(exact_centered(mask)))!=0
    print(mask,ks,n,found,flush=True)
