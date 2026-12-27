"""Compare reduced diagonal HNF lifting to all primitive ideal cosets."""
from stair15 import *
def law(p,b,j):
    # For given gaps b, choose entries p^sum(b) times independent Haar values,
    # and choose p times Haar for zero-exponent entries.
    mod=p**j;d=len(b)+1
    def run(F):
        k=len(F)
        if k>d:
            yield tuple(F[-1][:-1])
            return
        runs=[range(0,mod,p**max(1,sum(b[i:k-1]))) for i in range(k)]
        for steps in product(*runs):
            v=[0]+list(F[-1])
            for i,t in enumerate(steps):
                for r,f in enumerate(F[i]):v[r]=(v[r]+t*f)%mod
            yield from run(F+[v])
    out=Counter(run([[1]]))
    return {key:Q(v,out.total()) for key,v in out.items()}
def brute(p,d,j,N):
    P=p**j
    checked=0;seen=set();cn=0
    candidates=list(product(range(0,P,p),repeat=d))
    for n in range(N+1):
        F={}
        for L in hnf(p,n,d):
            b=tuple(vcap(L[i][i],p,N+1)-vcap(L[i+1][i+1],p,N+1) for i in range(d-1))
            if not b in F:F[b]=Counter()
            # Values of f form the coset T*L[-1]+L, count residues uniformly.
            w={(0,)+L[-1][:-1]}
            for v in L:
                if not any(t%P for t in v):continue
                w={tuple((t+(v[i] if i<len(v) else 0)*a)%P for i,t in enumerate(z)) for z in w for a in range(P)}
            for z in candidates:
                if z in w:F[b][z]+=Q(1,len(w))
            cn+=1
        for b,L in F.items():
            assert sum(L.values())==Q(p**n,p**d)
            target={f:v*p**d/p**n for f,v in L.items()}
            clip=tuple(min(j,r) for r in b)
            assert law(p,clip,j)==target,(b,L,target)
            seen.add(clip)
            checked+=1
    print(p,d,j,N,cn,checked,len(seen),'ok',flush=True)
if __name__=='__main__':
    for v in [(2,3,2,6),(3,3,2,4),(5,3,2,3),(2,4,2,4),(2,5,2,3),(2,3,3,4)]:
        brute(*v)
