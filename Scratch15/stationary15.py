"""Slow stationary defect over integer lags. All tests use exact arithmetic.
These are signed-kernel tests and make no assertion about elliptic coefficients."""
from fractions import Fraction as Q
from random import Random
rng=Random(9621513)
# Truncate w_j=1/(j(j+1)) by placing all remaining mass at the final scale.
# Each triangle is positive definite.
b=3
def q(n,j):
    # sum (n-|k|)(1-|k|/2^j)_+ / n² including 0
    d=2**j
    m=min(n,d)-1
    s1=m*(m+1)//2
    s2=m*(m+1)*(2*m+1)//6
    return Q(n*d+2*(n*d*m-(n+d)*s1+s2),n*n*d)
def weights(J):
    return [Q(1,j*(j+1)) for j in range(1,J)]+[Q(1,J)]
def test():
    J=128
    w=weights(J)
    print("log2 R, error of the primary coefficient, log2 R times this error")
    for k in (6,12,24,48,96):
        n=2**k
        err=sum(t*q(n,j+1) for j,t in enumerate(w))-Q(b+1,n)
        assert err>=Q(1,2*(k+1))-Q(b+1,n)
        print(k, float(err), float(k*err))
    J=12
    w=weights(J)
    lags=[Q(b)+sum(t*max(0,1-Q(k,2**(j+1))) for j,t in enumerate(w))
          for k in range(128)]
    lags[0]=0
    def pairing(I,J):
        x,r=I
        y,s=J
        z=sum(lags[abs(k)]*max(0,min(x+r,y+s-k)-max(x,y-k))
              for k in range(int(y-x-r)-2,int(y+s-x)+2))
        return z/(r*s)
    C=2*(b+1)
    for _ in range(1500):
        x,y=[Q(rng.randrange(-160,160),5) for _ in range(2)]
        r,s=[Q(rng.randrange(5,125),5) for _ in range(2)]
        I,J=(x,r),(y,s)
        u,v,z=pairing(I,I),pairing(J,J),pairing(I,J)
        assert (z-b)**2<=(u-b+C/r)*(v-b+C/s)
        assert u>=b-C/r and v>=b-C/s
    print("Fractional windows paired at signed lags",1500)
if __name__=='__main__': test()
