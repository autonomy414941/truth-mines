"""Adversarial checks on the reflected comparison in SquareExclusion.md."""
from collections import Counter
import numpy as np
from check_curvature_metric import mul, unit, conj, rot, near, need

rng=np.random.default_rng(141311)


def tally(w):
    # cyclic word: per-scale letters and threshold crossings
    costs=Counter(w)
    for a,b in zip(w,w[1:]+w[:1]):
        costs.update(range(min(a,b),max(a,b)))
    return max(costs.values())


def layers(word,cuts):
    # List powers of two by exponent. Cuts and endpoints are site coordinates.
    for k in range(max(word),0,-1):
        out=[]
        x=0
        s=1<<k
        for h in word:
            if h==k and any(x-2*s<=cut<=x+3*s for cut in cuts):
                out.extend([k-1,k-1])
            else:
                out.append(h)
            x+=1<<h
        yield out
        word=out


def supports(word,cuts):
    x=0
    for k in word:
        s=1<<k
        if k>0:
            need(all(cut<x-2*s or cut>x+3*s for cut in cuts))
        else:
            need(all(cut<=x or cut>=x+1 for cut in cuts))
        x+=s


def refine():
    highs=[0,0,0]
    for j in [1,2,3,7,11,17,33,64,91]:
        for h in range(12,73,12):
            word=[j]*(h+1)
            d=(h+1)*(1<<j)
            a=word
            for b in layers(word,[d//2]):
                need(b==b[::-1])
                need(sum(1<<i for i in b)==d)
                highs[0]=max(highs[0],len(b)-len(a))
                highs[1]=max(highs[1],tally(b))
                need(tally(b+b[::-1])<180)
                a=b
            supports(a,[d//2])
            need(len(a)%2==0 and sum(1<<i for i in a[:len(a)//2])==d//2)
            # Initial unsplit product straddles the mirror at its middle step.
            need(len(word)%2 and word[len(word)//2]>0)
    for j in [1,2,4,8,16,28,45,64,91]:
        r=1<<j
        for u in [0,1,r-1,r//2,sum(1<<i for i in range(0,j,2)),
                  sum(1<<i for i in range(1,j,2))]:
            # Use smaller fixed principal multiplicities for the cost check.
            n=43*r+u
            half=[j]*43+[i for i in range(j-1,-1,-1) if (u>>i)&1]
            for part in layers(half,[0,n]):
                need(sum(1<<i for i in part)==n)
                highs[2]=max(highs[2],tally(part+part[::-1]))
            supports(part,[0,n])
    print("max splits, connector charges, winding charges at a level",*highs)
    need(highs[0]<=6 and highs[1]<90 and highs[2]<150)
    # Bounded total variation per level does not follow from O(m) letters.
    m=201
    need(tally([0,m]*m)>2*m)


def relation():
    # Fix the last segment, Q=A B^{-1}, and reflect the path.
    q=unit(rng.normal(size=(5000,4,4)))
    a,b,h,u=(q[:,k] for k in range(4))
    D=mul(a,conj(b))
    refl=mul(conj(a),b)
    near(refl,mul(conj(b),mul(conj(D),b)))
    near(rot(mul(h,b),refl[:,1:]),-rot(h,D[:,1:]))
    # The wrong reference and omission of the final segment really fail.
    need(np.linalg.norm(rot(mul(h,u),refl[:,1:])+rot(h,D[:,1:]))>30)
    need(np.linalg.norm(rot(h,refl[:,1:])+rot(h,D[:,1:]))>30)
    # In fact using A instead of B is also correct by the same identity.
    near(rot(mul(h,a),refl[:,1:]),-rot(h,D[:,1:]))
    # For a rectangle Q=U V use the first path as last segment of connector.
    R=mul(a,u)
    Rr=mul(conj(u),conj(a))
    # Rr above is at the original corner. Move to the right corner.
    right=mul(conj(a),mul(Rr,a))
    near(rot(mul(h,a),right[:,1:]),-rot(h,R[:,1:]))
    print("5000 reflected path pairs, rectangle identities and two negative controls")


def gram():
    # Six vectors can all have nonpositive off-diagonal inner products.
    a=np.vstack((np.eye(3),-np.eye(3)))
    g=a@a.T
    need(np.max(g-np.eye(6))==0)
    need(np.trace(g@g)==12)
    # If x<=eps for all off-diagonal entries then x^2+x<=eps+eps^2.
    # Tr(G^2) <= 14+42 eps(1+eps), whereas rank <=3 gives >=49/3.
    need(14+42*.05*1.05<49/3)
    # Odd separations alone can all be negative.
    v=np.array([(-1.)**j for j in range(73)])
    need(np.max(v[::2,None]*v[None,1::2])==-1.)
    need(np.min(v[::12,None]*v[None,::12])==1.)
    # A small local price per step cannot justify summing the connector:
    # commuting errors can reach the far central element.
    s=4096
    z=np.exp(1j*np.pi/s)
    need(abs(z-1)<.001 and abs(z**s+1)<1e-12)
    # Conditional independent halves imply the cap-collision bound.
    a=rng.dirichlet(np.full(128,.75),size=500)
    need(np.min(np.sum(a*a,axis=1))>=1/128)
    print("rank obstruction, odd-separation foil, long coherent rotations, cap bound")


if __name__=="__main__":
    refine()
    relation()
    gram()
