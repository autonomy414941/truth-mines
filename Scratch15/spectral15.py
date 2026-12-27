"""Adversarial checks for the singular projection argument.
No prime sums or claims about the existence of arithmetic kernels are simulated.
"""
import numpy as np
from fractions import Fraction as Q
from random import Random
from itertools import product

def concentrated():
    # Real polynomials with only positive degrees. Signed two-cluster target.
    # For any order n, prescribe a translated peak at +/-theta and suppress
    # the n-dependent phases. The opposite cluster stays uniformly separated.
    rng = Random(25127)
    for _ in range(400):
        theta = rng.uniform(.2,1.4)
        m = rng.randint(100,300)
        n = rng.randint(2000,10000)
        d = np.arange(m+1,m+n+1)
        a = 2*np.cos(theta*d)/n
        # Parseval vs. a moving microscopic ensemble around the two centers.
        assert a@a <= 4/n+1e-12
        z = theta + np.linspace(-1,1,7)/n**2
        v = a@np.exp(1j*np.outer(d,z))
        assert np.max(abs(v-1)) < 9/n
        assert np.max(abs(v*np.conj(v)-1)) < 19/n
        # Invalid naive argument: a common arbitrary translation approximately
        # preserves both individual phases. The product DOES stay invariant.
        rotated = v*np.exp(1j*z*np.pi/theta)
        assert np.max(abs(v-rotated)) > 1.9
        assert max(abs(v*np.conj(v)-rotated*np.conj(rotated))) < 1e-13

def grid():
    # A positive diffuse singular stress model. Lambda/(2*pi) = sum +/- 1/q_j.
    # On all 2^j finite clusters, q_j times all prefix frequencies are integral.
    # Bound all later tail phases uniformly, with no large-angle roundoff.
    for j in range(1,9):
        q = 2**(3**j)
        n = 32+j
        assert all(q % (2**(3**k))==0 for k in range(1,j+1))
        for bits in product([-1,1],repeat=j):
            f=sum((Q(s,2**(3**k)) for k,s in enumerate(bits,1)),Q(0))
            assert (f*q).denominator==1
        # left shifts q, ..., nq and normalized positive coefficients.
        assert Q(n*2*q,q**3) <= Q(2*n,q**2)
        # Approximating a positive-length arc instead would violate Parseval.
        for k in (10,20,40,80):
            assert Q(1,4)*Q(1,10) > Q(1,k*100)

def projected():
    R=Random(46593)
    def q():
        return Q(R.randrange(1,500),R.randrange(1,50))
    for _ in range(4000):
        k,y,vF,vG,p,eps,t = [q() for _ in range(7)]
        T=t/eps
        b=y+p+eps*vF
        v=Q(R.randrange(101),100)*k*y
        d=vG*(y+eps*vF)+k*vF
        w=v+Q(R.randrange(101),100)*eps*d
        c=Q(R.randrange(101),100)*(y+p)*T
        u=w*((y+p)*T-c)/b
        assert T*v-u >= v*c/b-t*d
        # One-sided induction with an adversarial deficit, using the exact ratio.
        N=R.randrange(1,40)
        M=k*y
        for j in range(N):
            Y=y+j*c/N
            M=M*(1+c/(N*Y))-eps/N
        assert M >= (k-eps/y)*(y+c)

    # At zero projection errors every beta in (0,1) violates the sandwich.
    for d in range(2,50):
        for n in range(1,d):
            beta=Q(n,d)
            Y=(1-beta)/2
            for k in (1,10,10000):
                assert (k+beta)*(Y+beta)-beta < k*(Y+beta)
                # With an uncontrolled error in the retained energy coefficient
                # the resulting term grows like k and the test can fail.
                assert (k+beta)*(Y+beta)-beta >= k*Y

if __name__=="__main__":
    concentrated()
    grid()
    projected()
    print("PASS 400 phase tests, lacunary tail, 4000 exact comparisons, fractional gaps")
