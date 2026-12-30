"""Open stencil, radial integration by parts and dilution diagnostics."""
from itertools import product
import numpy as np
from scipy.integrate import quad
from stencil import (gauge, energy, expq, OFFSETS, ONE, E, D, qmul, adj,
                     average)


def patch_mean(u,x,mu):
    def connectors(y):
        a = {(0,)*4:ONE}
        for z in OFFSETS[1:]:
            parts = []
            for i in D:
                if z[i]:
                    w = tuple(z-z[i]*E[i])
                    v = u[tuple(y+(w if z[i]>0 else z))+(i,)]
                    parts.append(qmul(a[w],v if z[i]>0 else adj(v)))
            a[z] = np.mean(parts,axis=0)
        return a
    p = connectors(x)
    r = connectors(x+2*E[mu])
    M = np.zeros(4)
    for z in OFFSETS:
        a = u[tuple(x+z)+(mu,)]
        b = u[tuple(x+z+E[mu])+(mu,)]
        M += 2.**(-4-sum(map(abs,z)))*qmul(qmul(p[z],a),qmul(b,adj(r[z])))
    return M


def test_odd_box():
    rng = np.random.default_rng(283231)
    n = 7
    x = 2*np.ones(4,dtype=int)
    u = expq(.2*rng.normal(size=(n,)*4+(4,3)))
    g = np.broadcast_to(ONE,(n,)*4+(4,)).copy()
    for z in product(range(1,5),repeat=4):
        if any(i%2 for i in z):
            g[z] = expq(rng.normal(size=3))
    v = gauge(u,g)
    assert abs(energy(v)-energy(u))<1e-9
    assert np.max(abs(v[-1]-u[-1]))<1e-14
    m = patch_mean(u,x,1)
    assert np.max(abs(m-patch_mean(v,x,1)))<1e-14
    w = u[:6,:6,:6,:6].copy()
    assert np.max(abs(m-average(w)[1,1,1,1,1]))<1.e-13
    # An artificial period too close to the output cuts the shifted end.
    short = u[:4,:4,:4,:4]
    e = np.linalg.norm(m-average(short)[1,1,1,1,1])
    print("odd bare torus, spurious short-wrap error",n,e)
    assert e>.01


def radial():
    # Piecewise primitive for a centered sublevel set of a triangle wave.
    tri = lambda r: abs((r+1)%4-2)-1
    rng = np.random.default_rng(715981)
    maxloss = 0.
    for _ in range(150):
        c = rng.uniform(-1,1)
        w = 10**rng.uniform(-6,-.1)
        lo,hi = max(-1,c-w),min(1,c+w)
        # tri descends from 0 to -1, rises to +1, returns to 0.
        chunks = [(max(0,-hi),min(1,-lo)),(lo+2,hi+2),(max(3,4-hi),min(4,4-lo))]
        t = np.r_[np.geomspace(1.e-8,10,2000),rng.uniform(0,50,1000)]
        z = t%4
        rho = (hi-lo)/2
        P = sum(np.maximum(0,np.minimum(b,z)-a) for a,b in chunks)-rho*z
        f = (abs(tri(t)-c)<w).astype(float)
        deriv = f-rho
        assert np.min(P/t)>=-rho-1.e-9 and max(abs(P))<=4*w+1.e-12
        div = deriv+2*P/t
        maxloss = max(maxloss,np.max((f-div)/rho))
        assert np.min(div-f+3*rho)>-1.e-9
    print('radial maximum loss in units of mean',maxloss)

    # A narrow Gaussian shell at a stationary point of cosine. Its
    # conditional Fisher cost times variance degenerates quadratically.
    for sigma in (.08,.04,.02,.01):
        def ratio(F):
            def avg(n):
                return quad(lambda u:F(2*np.pi+sigma*u)**n*np.exp(-u*u/2),-10,10,
                            epsabs=1.e-13,epsrel=1.e-13)[0]/np.sqrt(2*np.pi)
            return (avg(2)-avg(1)**2)/sigma**2
        c = ratio(np.cos)
        k = ratio(lambda r:tri(r-2*np.pi+1)) # at a corner
        print("width, rescaled cosine and triangle variances",sigma,c,k)
        assert c<sigma**2 and .35<k<.37


def conditional():
    # Unconditional variance cannot replace exterior-conditional variance.
    # Each subbox is diffuse on average, but pins can nearly determine it.
    rng = np.random.default_rng(78)
    ext = rng.choice([-1.,1.],size=10000)
    data = ext[:,None]+.0002*rng.normal(size=(10000,4))
    ev = np.linalg.eigvalsh(np.cov(data.T))
    assert np.min(np.var(data,axis=0))>.99 and ev[2]<1.e-6
    print("shared exterior example spectrum",ev)
    for sig in (.72,.749,.7499):
        a,b = sig/3,2*sig/3
        y = .5
        k = 0
        while b+a*y>=.5:
            assert 2*a-.5<0 and a*(1+y)<.5
            k += 1
            y /= 2
        print("initial exponent one half, sigma and passes",sig,k)


if __name__=='__main__':
    test_odd_box()
    radial()
    conditional()
