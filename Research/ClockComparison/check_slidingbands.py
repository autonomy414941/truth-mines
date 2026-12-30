"""Numerical models for the sliding range in slidingbands.tex."""
import math

import numpy as np


def initial(c):
    b = [1+c[0]]
    for ci in c[1:]:
        b.append(ci+b[-1]/math.sqrt(2))
    b = np.array(b)
    assert b.sum() <= (1+c.sum())/(1-2**(-.5))+1.e-12
    return b


def window(c, b, alpha, m, I, C0, D, gamma):
    j = np.arange(I+C0+4,len(c)-C0)
    i = I+np.maximum(0,j-m)
    # Early amplitude and late coefficient sum for each moving window.
    sums = np.r_[0.,np.cumsum(c)]
    w = sums[j+C0+1]-sums[i-1]
    assert w.min()>=0
    late = j>m
    assert w[late].sum() <= (m+C0+2)*c[I-1:].sum()+1.e-7
    prescribed = D*(b[i]+w+np.exp2(-gamma*j))
    beta = np.maximum.reduce([prescribed, np.r_[0,prescribed[:-1]],
                              np.r_[prescribed[1:],0]])
    assert beta.max()<alpha
    beta[~late] = alpha
    assert np.all(beta>=D*w)
    # Values of the dyadic log of lambda at the lower ends of the bands.
    powers = (j[0]-1)*alpha+np.cumsum(beta)
    assert np.all(powers<=j*alpha+1.e-6)
    assert powers[-1] <= (alpha+(1-alpha)*.5)*m+1
    # The expensive early factor, divided by the prescribed slope.
    cost = np.exp2(powers[late]+i[late]-j[late])*b[i[late]]**2/beta[late]
    bound = np.exp2(powers[-1]+I-m)*b[I+1:].sum()/D
    assert cost.sum() <= bound*(1+1.e-7)+1.e-240
    return powers[-1]-alpha*m


def stieltjes():
    # Compare against atomic cumulative errors that may saturate the bound.
    rng = np.random.default_rng(900327)
    for _ in range(200):
        n = 450
        beta = rng.uniform(0,.94,n)
        r = np.exp2(-np.arange(1.,n+1))
        mass = rng.exponential(size=n)*r**.61
        eps = .02
        err = eps*mass+np.r_[r[:-1]-r[1:],r[-1]]
        lam = np.exp2(np.cumsum(beta))
        cumulative = np.cumsum(err[::-1])[::-1]
        assert np.isclose(lam @ err,np.diff(np.r_[0,lam]) @ cumulative)
        assert lam @ err <= eps*(lam @ mass)+1/(1-2**(-.06))
        assert np.all(lam<=r**(-.94))


def test():
    j = np.arange(1.,100001.)
    sparse = np.zeros(len(j))
    sparse[2**np.arange(16)-1] = 1/np.arange(1.,17.)**2
    rng = np.random.default_rng(4917841)
    # All examples have tail size made small after the fixed index I.
    for c in [j**(-1.05),1/(j*np.log(1+j)**1.1),sparse,
              rng.pareto(2,len(j))/(j*np.log(1+j)**1.1)]:
        I, C0, D = 256,3,12.
        c *= 2.e-5/c[I-3:].sum()
        b = initial(c)
        for alpha in [.53,.75,.875]:
            for m in [300,600,1000,2000,5000,25000]:
                tail = window(c,b,alpha,m,I,C0,D,(1-alpha)*.7)
                assert tail >= -1.e-6
    print("72 sliding ranges to 100000 bands, log profiles and sparse spikes")
    stieltjes()
    print("200 weighted cumulative error comparisons passed")


if __name__ == "__main__":
    test()
