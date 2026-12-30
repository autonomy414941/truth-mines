"""Model checks for multihits.tex and passages.tex. No spacetime simulation."""
from fractions import Fraction as Q
from random import Random
import math
import numpy as np

rng = Random(12306193)


def ranks(values):
    # Entries per row are the descending ranks strictly before this visit.
    n = len(values)
    before = np.zeros((n, n))
    for i in range(1, n):
        before[i, :i] = np.sort(values[:i])[::-1]
    inc = np.maximum(values[:, None] - before, 0)
    assert np.allclose(inc.sum(0), np.cumsum(np.sort(values)[::-1]))
    # Sum 2^{-l} for l>=n equals 2^{1-n}.
    powers = np.exp2(-np.arange(1., n+1))
    powers[-1] *= 2
    roots = np.sqrt((inc*inc) @ powers)
    assert roots @ roots <= 2 + 1e-11
    assert np.all((roots > 0) == (values > 0))
    return roots


def rank_check():
    for n in [1, 2, 9, 32, 120, 460]:
        for it in range(25):
            vals = np.array([rng.randrange(10)/10 for _ in range(n)])
            if it == 0:
                vals.fill(1.)
            elif it == 1:
                vals.sort()
            elif it == 2:
                vals = -np.sort(-vals)
            perturb = np.array([rng.uniform(-1,1) for _ in range(n)])
            updated = np.clip(vals + 1e-5*perturb, 0, 1)
            assert np.max(np.abs(ranks(vals)-ranks(updated))) <= 2.000001e-5


def ration():
    return Q(rng.randint(-45,45), rng.randint(1,12))


def comparisons():
    # Angular metric in normal coordinates. Control difference from the drift.
    a, mu, R = (1+abs(ration()) for _ in range(3))
    Z, b, w = ([ration(),ration()] for _ in range(3))
    inner = lambda x,y: x[0]*y[0]+x[1]*y[1]
    W = (mu*R**2 + inner(Z,Z))/2
    ds_u = (W-inner(Z,b))/a
    ds = ds_u+inner(Z,[b[i]+w[i] for i in (0,1)])/a
    Zw = [Z[i]+w[i] for i in (0,1)]
    assert 2*a*ds+inner(w,w) == mu*R**2+inner(Zw,Zw) >= 0
    # Cut vector N+w-(W+Z.w)L has time zero and squared norm below.
    assert inner(w,w)+2*a*ds == mu*R**2+inner(Zw,Zw)
    d_hit = ds_u+inner(Z,[b[i]-Z[i] for i in (0,1)])/a
    assert d_hit == (mu*R**2-inner(Z,Z))/(2*a)
    # The complementary minor at a fixed u in arbitrary coordinates.
    J = np.array([[ration() for _ in range(4)] for _ in range(4)])
    def det(M):
        if len(M)==1:
            return M[0,0]
        return sum((-1)**j*M[0,j]*det(np.delete(M[1:], j, axis=1))
                   for j in range(len(M)))
    m = [(-1)**i*det(np.delete(J[:,1:],i,axis=0)) for i in range(4)]
    assert list(m @ J)==[det(J),0,0,0]


def floors():
    # Include a slowly falling tail and sparse spikes in the band envelope.
    j = np.arange(1,351)
    c = j.astype(float)**(-2.05)
    c[[10, 55, 130, 210]] += [0.3,0.1,0.02,0.01]
    delta = .16
    eta = np.array([c[max(0,int(i*delta)-5):].sum() for i in j])
    assert eta.sum() <= np.sum((j+6)*c)/delta
    raw = eta+2.**(-.07*j)
    floor = (2.**(-abs(j[:,None]-j[None,:])))@raw
    assert np.all(floor>=raw-1.e-13)
    assert np.max(np.abs(np.diff(np.log2(floor)))) < 1.000001
    assert np.all(eta**2/floor <= floor+1.e-12)
    assert floor.sum() <= 3*raw.sum()+1.e-12
    # Freeze the tail integral at each transition, with a uniform bound.
    beta = .75
    assert beta+delta+.07 < 1
    for t in range(2,320,7):
        b = np.minimum(beta, floor/100)
        b[:t] = beta
        ratio = np.cumsum(b)-beta*np.minimum(j,t)
        assert -1.e-10 < ratio.min() and ratio.max() < 3*raw.sum()/100
        # Early contribution after the logarithmic derivative division.
        assert np.all(2.**((beta+delta-1)*j)/floor <=
                      2.**((beta+delta+.07-1)*j)*(1+1e-12))


def edge_cases():
    # On x>0 extended by zero count on x<0 take s=x^a, S=s.
    # No positive a allows both moment and gradient integrals for alpha>=1/2.
    for alpha in [.5,.51,.88,.999]:
        for a in np.geomspace(.01,100.,500):
            assert not (a*alpha < 1 and a*(1-alpha) > 1)
    # At smaller exponents both tests alone can miss an edge.
    a,alpha = 2.,.4
    assert a*alpha < 1 and a*(1-alpha) > 1
    # Cumulative critical bound for the truncated moments of a model tail.
    # Distribution m(r)=r^p on (0,1), m(1)=1. At p=1 the ratio diverges.
    for p in [.4,.7,.9,1.]:
        t = np.arange(1.,301.)
        I = t+1 if p==1. else 1+np.expm1((1-p)*t)/(1-p)
        ratio = I*np.exp((p-1)*t)
        if p<1:
            assert math.isclose(ratio[-1],1/(1-p),rel_tol=1.e-9)
        else:
            assert ratio[-1]>300


if __name__ == "__main__":
    rank_check()
    print("150 paired rank tests, ties, insertions, visits up to multiplicity 460")
    for _ in range(700):
        comparisons()
    print("700 rational tests of comparison speeds, lifted norms and projection minor")
    floors()
    edge_cases()
    print("Dyadic slowdown, zero-depth edge and critical moment checks passed")
