"""Exact reduced 64-sector tests for the two occupation lower bounds.
The examples certify sharpness of selected algebraic constraints only.
These arrays are not Wilson data.
"""
from itertools import combinations,permutations
from fractions import Fraction as Q

edges=list(combinations(range(4),2))

def require(x):
    if not x:
        raise ArithmeticError("sector check failed")

def weight(which,chosen):
    k=len(chosen)
    if k==0:
        return Q(1)
    if which==1:
        if k==1:
            return Q(2,3)
        if k==2 and set(chosen[0])&set(chosen[1]):
            return Q(1,3)
        return Q(0)
    return Q(3,13) if k==1 else Q(0)

def sector(which,order,b,m,h):
    # A permutation chooses time and spatial axes. m specifies the
    # three spatial signs and h specifies the three temporal signs.
    edges_m=[(order[i],order[j]) for i,j in ((1,2),(1,3),(2,3))]
    edges_h=[(order[0],order[i]) for i in (1,2,3)]
    signs=[e for i,e in enumerate(edges_m) if m>>i&1]
    signs.extend(e for i,e in enumerate(edges_h) if h>>i&1)
    z=weight(which,signs)
    # Optional strictly positive perturbation by a uniform twist array.
    return (1-b)*z+b

def run():
    num=0
    for which in (1,2):
        for order in permutations(range(4)):
            for eps in [Q(0),Q(1,10**8)]:
                for m in range(8):
                    z=[sector(which,order,eps,m,h) for h in range(8)]
                    require(min(z)>=eps and max(z)<=1)
                    p=[sum(u*(-1)**(e&h).bit_count() for h,u in enumerate(z))/8
                       for e in range(8)]
                    require(min(p)>=0 and sum(p)==z[0])
                    if m==0 and eps==0:
                        q=sum(p[1::2])
                        require(q==(Q(1,6) if which==1 else Q(5,13)))
                        require(p[0]<=(Q(1,2) if which==1 else Q(1,4)))
                    if eps==0:
                        require(2*p[0]<=z[0])
                    num+=8
    print(num,"exact Fourier tests on all choices of time passed")
    print("SECTOR_CHECKS_OK")

if __name__=="__main__":
    run()
