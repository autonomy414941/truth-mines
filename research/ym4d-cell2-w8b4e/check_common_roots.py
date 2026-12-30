"""Three winding grids, common mixed site variable and spectral comparisons."""
from itertools import product,permutations
from math import factorial
import numpy as np
from check_curvature_metric import mul,conj,unit,im,need,near

rng=np.random.default_rng(7516372)


def embedding(L):
    h=L//2
    a=1<<(h.bit_length()-1)
    t,s=divmod(h-a,2)
    r=a-t-s

    def phi(i):
        q,p=divmod(i,2*a)
        if p>a:
            return (q+1)*L-phi(2*a-p)
        return q*L+p+max(0,p-r)+max(0,p-r-s)

    return a,r,phi


def geometry():
    count=0
    for L in list(range(4,2002,2))+[2**i+j for i in range(11,130,3)
                                     for j in [-6,-2,0,2,6]]:
        a,r,x=embedding(L)
        need(r>=a//2 and x(a)==L//2 and x(-a)==-L//2)
        test=(range(2*a) if L<=2010 else [0,r-1,r,r+1,a//2,a-1,a,a+1,2*a-1])
        for u in test:
            need(x(u+1)-x(u) in [1,2,3])
            need(x(-u)==-x(u) and x(u+2*a)==L+x(u))
            if u<=a//2:
                need(x(u)==u)
        count+=1
    print(count,"three-grid embeddings with coincident root boxes")


def common_average():
    # The first level mixed site rule using actual displacement
    # marginals and all shortest orderings, including zero.
    L=30
    X,Y=unit(rng.normal(size=(2,L,L,L,3,4)))

    def mean(axis,misplaced):
        half,_,phi=embedding(L)
        def x(i):
            return phi(i+half)-phi(half) if misplaced else phi(i)
        def site(a):
            return tuple((x(j) if k==axis else j)%L for k,j in enumerate(a))
        out=np.zeros(4)
        for z in product((-1,0,1),repeat=3):
            walk=tuple((j+1)*i for j,i in enumerate(z) if i)
            weight=2**(-3-len(walk))/factorial(len(walk))
            for path in permutations(walk):
                p=[0,0,0]
                f=np.array([1.,0,0,0])
                g=f.copy()
                for s in path:
                    k=abs(s)-1
                    r=1 if k!=axis else x(1)
                    a=list(site(p))
                    for _ in range(r):
                        if s<0:
                            a[k]=(a[k]-1)%L
                        ptr=tuple(a)+(k,)
                        f=mul(f,X[ptr] if s>0 else conj(X[ptr]))
                        g=mul(g,Y[ptr] if s>0 else conj(Y[ptr]))
                        if s>0:
                            a[k]=(a[k]+1)%L
                    p[k]+=1 if s>0 else -1
                    need(tuple(a)==site(p))
                # For a nonuniform embedding with the exceptional
                # cells at the root, the means can differ.
                out+=weight*mul(f,conj(g))
        return out

    # Move the 3-cells to the root to force immediate disagreement.
    G=[mean(i,False) for i in range(3)]
    near(G[0],G[1])
    near(G[0],G[2])
    H=[mean(i,True) for i in range(3)]
    distances=[np.linalg.norm(H[a]-H[b]) for a in range(3) for b in range(a)]
    need(min(distances)>.01)
    print("common root error",np.linalg.norm(G[0]-G[1]),"foil",min(distances))


def signs():
    def seven(a):
        b=im(a)
        return np.concatenate((a[...,0],np.sum(b*np.roll(b,-1,axis=-2),axis=-1),
                               np.linalg.det(b)[...,None]),axis=-1)
    x=unit(rng.normal(size=(4000,3,4)))
    v=seven(x)
    c=np.array([1,1,1,2,2,2,1])
    need(np.min((v*v)@c)>=1-1.e-12)
    frame=unit(rng.normal(size=(len(x),1,4)))
    near(seven(mul(mul(frame,x),conj(frame))),v)
    for a in product((-1,1),repeat=3):
        m=np.array(a)
        signs=np.concatenate((m,m*np.roll(m,-1),[np.prod(m)]))
        near(seven(x*m[:,None]),v*signs)
    i,j,k=np.eye(4)[1:]
    a=seven(np.stack([i,j,k]))
    near(a,[0,0,0,0,0,0,1])
    # Individual conjugations need not preserve the other readings.
    p=unit(i+j)
    b=seven(np.stack([mul(mul(p,i),conj(p)),j,k]))
    need(np.linalg.norm(a-b)>1)
    print("4000 triples, all eight signs, and independent-frame failure")


def spectra():
    # R1 >= R3 and R1+R3 >= 2 R2 imply singleton leading
    # eigenvalue at least as large as each of the others at long time.
    # Positivity of just the time-direction twists is not enough.
    for x,y,z in product(range(20),repeat=3):
        if x>=z and x+z>=2*y:
            need(x>=max(y,z))
        if x<max(y,z):
            need(x<z or x+z<2*y)
    for t in [1,2,4,8,16]:
        a=.9**t
        b=.05**t
        vals=[]
        for mask in range(8):
            vals.append(1+sum((-1)**((i&mask).bit_count())*
                              (a if i==7 else b) for i in range(1,8)))
        need(min(vals)>0 and a>b)
    print("sector ordering and a positive ordinary-twist foil")


if __name__=="__main__":
    geometry()
    common_average()
    signs()
    spectra()
