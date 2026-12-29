"""Principal Einstein variation, directional derivatives and Fourier commutator."""
from itertools import product
from random import Random
from sympy import Matrix as M, diag, eye, zeros, symbols

rng = Random(5100420)


def require(b, label):
    if not b:
        raise ArithmeticError(label)


def mat(m, n):
    return M(m, n, lambda i, j: rng.randrange(-3, 4))


def sym(n):
    m = mat(n, n)
    return m+m.T


def principal(e, f, l, k):
    # l is the inverse metric. Work at a point of a constant background.
    # Contract the Christoffel variation, with Fourier factors i*i = -1.
    r = range(5)
    c = [l*(k[i]*e+e[:, i]*k.T-k*e[i, :])/2 for i in r]
    d = M(5, 5, lambda i, j: -k.dot(c[i][:, j])+k[j]*c[i].trace())
    require((d-d.T).expand() == zeros(5), "symbol is symmetric")
    return 2*(l*f*l*d).trace()-(l*d).trace()*(l*f).trace()


def verify():
    l0 = diag(-1, 1, 1, 1, 1)
    for i in range(12):
        g = eye(5)
        for _ in range(5):
            a, b = rng.sample(range(5), 2)
            g[a, b] += rng.randrange(-2, 3)
        l = g*l0*g.T
        if l.det() == 0:
            l = l0
        k = mat(5, 1)
        e, f = sym(5), sym(5)
        je, jf = e*l*k, f*l*k
        u, v = (l*e).trace(), (l*f).trace()
        form = (k.dot(l*k)*((e*l*f*l).trace()-u*v)-2*je.dot(l*jf)
                +u*jf.dot(l*k)+v*je.dot(l*k))
        require(principal(e, f, l, k) == form == principal(f, e, l, k),
                'full Einstein density symbol')

    def screen(i):
        e = zeros(5)
        if i < 2:
            e[2+i, 2+i] = 1
            e[4, 4] = -1
        else:
            a, b = [(2, 3), (3, 4), (2, 4)][i-2]
            e[a, b] = e[b, a] = 1
        return e

    # All directions of inverse-metric and covector change at once,
    # retaining e,f fixed while differentiating.
    dl = M(5, 5, lambda i, j: symbols(f'h{min(i,j)}{max(i,j)}'))
    dk = M(symbols('k0:5'))
    k0 = M([-1, 1, 0, 0, 0])
    dp = k0.dot(dl*k0)+2*dk.dot(l0*k0)
    for i, j in product(range(5), repeat=2):
        e, f = screen(i), screen(j)
        # Dual number products: symbol is degree 3 in l and degree 2 in k.
        def dualmul(a, b):
            return a[0]*b[0], a[1]*b[0]+a[0]*b[1]

        t = k0
        h0 = [t[x]*e+e[:, x]*t.T-t*e[x, :] for x in range(5)]
        h1 = [dk[x]*e+e[:, x]*dk.T-dk*e[x, :] for x in range(5)]
        c = [dualmul((l0, dl), (a/2, b/2)) for a, b in zip(h0, h1)]
        d = M(5, 5, lambda x, y:
              -t.dot(c[x][1][:, y])-dk.dot(c[x][0][:, y])
              +dk[y]*c[x][0].trace()+t[y]*c[x][1].trace())
        # Linearized Ricci and trace of f both vanish at s=0.
        h = 2*(l0*f*l0*d).trace()
        require((h-dp*(l0*e*l0*f).trace()).expand() == 0, 'differential')


def hodge():
    # Drop i in every differentiation. The total number of derivatives
    # in each homogeneous expression is one.
    def project(k):
        return k*k.T/k.dot(k) if k.dot(k) else zeros(4)

    for i in range(32):
        k = mat(4, 1)
        if i == 0:
            k = zeros(4, 1)
        a = mat(4, 1) if i % 3 else -k
        b = k+a
        f = mat(4, 1)
        for t in range(4):
            d = k[t]*f
            r, s = project(k), project(b)
            u = k.dot(d)/k.dot(k) if k.dot(k) else 0
            V = (eye(4)-r)*d
            W = (V*k.T-k*V.T)/k.dot(k) if k.dot(k) else zeros(4)
            require(W.T == -W and W*k == V, 'potential')
            require(s*V == s*W.T*a, 'divergence')
            require((s-r)*d == s*W.T*a+(eye(4)-s)*a*u,
                    'one-derivative commutator')


if __name__ == '__main__':
    verify()
    hodge()
    print('PASS: 12 unrestricted Einstein symbols, all 25 screen pairs'
          ' in 20 variation directions, 128 projection identities.')
