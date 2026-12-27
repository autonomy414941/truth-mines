"""Test closed horizontal commutators at invariant angular two-tori.

A is the spatial spin connection of the regular horizontal metric, plus
a Clifford-linear coupling to the unscaled physical twist. Matrices are
constant along each angular leg in a local Cholesky spin frame. Signs
arising from a full turn in this frame cancel in a commutator.
"""
from stationary_metrics import mp, examples, two_forms, horizontal, advanced

I = mp.j
gamma = [
    mp.matrix([[0,0,I,0],[0,0,0,I],[I,0,0,0],[0,I,0,0]]),
    mp.matrix([[0,0,1,0],[0,0,0,1],[-1,0,0,0],[0,-1,0,0]]),
    mp.matrix([[0,I,0,0],[I,0,0,0],[0,0,0,-I],[0,0,-I,0]]),
    mp.matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]])]


def operators(metric, u, r, simple=False, cylinder=False):
    def spatial(a,b):
        g = metric(a,b)
        if cylinder:
            return (1+g[0,0])*g[1:,1:]-g[1:,0]*g[1:,0].T
        return g[1:, 1:] if simple else horizontal(g)
    g = spatial(u,r)
    E = mp.inverse(mp.cholesky(g).T)
    assert mp.norm(E.T*g*E-mp.eye(4)) < mp.mpf('1e-41')
    # Complex step in the two base coordinates. No complex conjugation in g.
    eps = mp.mpf('1e-31')
    dh = [spatial(u+I*eps,r), spatial(u,r+I*eps)]
    dh = [A.apply(lambda x: mp.im(x)/eps) for A in dh] + [mp.zeros(4)]*2
    _, omega, _, _, _ = two_forms(metric,u,r)
    pair = []
    for k in (2,3):
        LC = mp.matrix([[(dh[j][a,k]-dh[a][k,j])/2 for j in range(4)]
                         for a in range(4)])
        rot = E.T*LC*E
        C = -sum(rot[a,b]*gamma[a]*gamma[b] for a in range(4)
                 for b in range(4))/4
        for j in range(4):
            assert mp.norm(C*gamma[j]-gamma[j]*C-
                           sum(rot[a,j]*gamma[a] for a in range(4))) < mp.mpf('1e-41')
        torsion = sum((omega[k,:]*E)[j]*gamma[j] for j in range(4))
        pair.append((C,torsion))
    return pair


def additive_gap(pair, coupling):
    U,V = [mp.expm(-2*mp.pi*(C+coupling*W)) for C,W in pair]
    assert max(mp.norm(Q.H*Q-mp.eye(4)) for Q in [U,V]) < mp.mpf('1e-41')
    M = U*V*U.H*V.H
    N = U*M*U.H
    S = mp.svd(M*N-N*M,compute_uv=False)
    return min(S)


if __name__ == '__main__':
    for name, data, far in examples():
        seed, _, h, e, u0 = data
        print(name, 'unmodified / twist coupled')
        a, r = map(mp.mpf,far)
        for region,metric,u,rad in [
                ('end',seed,a,r),
                ('ergo+',seed,u0,e+mp.mpf('1e-8')),
                ('ergo-',seed,u0,e-mp.mpf('1e-8')),
                ('H+',advanced(data),u0+mp.mpf('0.1'),h+mp.mpf('1e-7')),
                ('H-',advanced(data),u0+mp.mpf('0.1'),h-mp.mpf('1e-7'))]:
            F = operators(metric,u,rad)
            vals = [additive_gap(F,c) for c in [0,mp.mpf(1)/4]]
            assert min(vals) > mp.mpf('1e-10')
            print(region,*[mp.nstr(v,11) for v in vals],flush=True)
