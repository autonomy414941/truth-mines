"""Rational checks on finite spectral data, including zero eigenvalues."""
from random import Random
from fractions import Fraction as Q

def require(ok,*msg):
    if not ok:
        raise ArithmeticError(msg)

def run():
    rng=Random(29237)
    n=0
    for m in (0,1,2,3,5,7,11,17):
        for _ in range(160):
            h=m+1
            pairs=[(rng.randrange(8),rng.randrange(10),rng.randrange(-5,6))
                   for _ in range(rng.randrange(1,20))]
            X=sum(x**(2*h)*d*d for x,y,d in pairs)
            Y=sum(y**(2*h)*d*d for x,y,d in pairs)
            V=X+Y
            T=sum((x**(2*m+1)*y+y**(2*m+1)*x)*d*d for x,y,d in pairs)
            C=2*sum((x*y)**h*d*d for x,y,d in pairs)
            if V==0:
                require(C==T==0)
                continue
            r=Q(T,V)
            require(0<=r<=1 and V*r**h<=C<=V)
            require((V*r**h)**2+(V-2*Y)**2<=V**2)
            require(V*r**(2*h)<=4*Y)
            n+=1
    # Equality in the visible-sector bound.
    for h in (1,2,4,8):
        d=Q(1,4)
        X=Y=d*d
        V=X+Y
        r=1
        require((r**h*V)**2+(V-2*Y)**2==V**2)
    # Dropping positive semidefiniteness can reverse Jensen at odd powers.
    # x=-1, y=1, exponent 3, tangent point 0 has tangent line zero at -1.
    require((-1)**3<0)
    # Discarding invisible neutral levels before normalizing can overstate
    # occupation by an arbitrary factor.
    for size in (10,1000,1000000):
        V=Q(2,size+2)
        q=Q(1,size+2)
        require(q==V/2 and q<Q(1,10))
    print(n,"finite spectral occupation tests passed")
    print("SPECTRAL_CHECKS_OK")

if __name__=="__main__":
    run()
