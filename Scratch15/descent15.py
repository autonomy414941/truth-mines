"""Count the ordinary all-place Selmer group for y²=x(x-n)(x+n), n=2m, m=1 mod 8.
Use the first two square classes (x+n,x). Includes infinity and p=2.
The good odd places impose the unramified condition. No analytic input.
"""
from itertools import product
from math import prod

def cls(p,a):
    if p==-1:
        return int(a<0)
    v=0
    while a%p==0:
        a//=p
        v^=1
    if p==2:
        return v*4+{1:0,3:1,5:2,7:3}[a%8]
    return 2*v+int(pow(a,(p-1)//2,p)==p-1)

def count(n,odd):
    assert n==2*prod(odd) and n%16==2 and len(set(odd))==len(odd)
    assert all(p%2 and p>2 and all(p%i for i in range(2,p)) for p in odd)
    places=[-1,2,*odd]
    reps=[prod(p for p,b in zip(places,x) if b) for x in product((0,1),repeat=len(places))]
    pairs=list(product(reps,repeat=2))
    for p in places:
        def sig(a,b):return cls(p,a)*8+cls(p,b)
        # x=0 and x=n. At 2, x=5 gives a point since 5(25-n²)=1 mod 8.
        generators=[sig(n,-1),sig(2*n,n)]+([sig(5+n,5)] if p==2 else [])
        image={0}
        for g in generators:image|={a^g for a in image}
        assert len(image)==(2 if p==-1 else 8 if p==2 else 4)
        pairs=[(a,b) for a,b in pairs if sig(a,b) in image]
    print("n",n,"Sel_2 order",len(pairs))
    return len(pairs)

assert count(34,[17])==16
assert count(3026,[17,89])==64
