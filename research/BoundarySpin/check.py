"""Independent principal symbols, connection products and period sign."""
from itertools import product
from sympy import Matrix, diag, eye, symbols, zeros


def check(p, label):
    if not p:
        raise ArithmeticError(label)


def sym(name, n):
    return Matrix(n, n, lambda i, j:
                  symbols(f'{name}{min(i,j)}{max(i,j)}'))


def symbols_and_gauge(n):
    m = diag(-1, *([1]*(n-1)))
    p = Matrix(symbols(f'p0:{n}'))
    y = Matrix(symbols(f'y0:{n}'))
    b = sym("b", n)
    t, x = p[0], p[1:, 0]
    f = x.dot(x)

    def gauge(h):
        q = h[1:, 1:]
        return t*q.trace()/2-x.dot(h[1:, 0]), q*x

    # Change of coordinates, with y covariant.
    a, d = gauge(p*y.T+y*p.T)
    check((a+f*y[0]).expand() == 0, 'time gauge')
    check((d-f*y[1:, 0]-x*x.dot(y[1:, 0])).expand() == zeros(n-1, 1),
          'spatial gauge')

    # Differentiate all connection components, including 00 and 0j.
    r = range(n)
    c = [Matrix(n, n, lambda k, j:
                m[k, k]*(p[i]*b[k, j]+p[j]*b[k, i]-p[k]*b[i, j])/2)
         for i in r]
    R = Matrix(n, n, lambda i, j: sum(p[k]*c[i][k, j] for k in r)
               -p[j]*c[i].trace())
    H = R-(m*R).trace()*m/2
    a, d = gauge(b)
    u, v, q = b[0, 0], b[1:, 0], b[1:, 1:]
    z = q.trace()
    check((2*H[0, 0]-x.dot(d)+f*z).expand() == 0, 'Hamiltonian')
    check((2*R[0, 0]+2*t*a+f*u).expand() == 0, 'lapse')
    check((2*R[0, 1:].T-t*d+f*v+x*x.dot(v)+2*x*a).expand() == zeros(n-1, 1),
          'momentum')
    check((2*R[1:, 1:]-(t*t-f)*q+t*(x*v.T+v*x.T)
           -x*d.T-d*x.T-x*x.T*(u-z)).expand() == zeros(n-1), 'spatial Ricci')


def product_identity(n):
    # No rank-one assumption on the first jet.
    m = diag(-1, *([1]*(n-1)))
    r = range(n)
    h = [sym(f'h{i}_', n) for i in r]
    c = [Matrix(n, n, lambda k, j:
                m[k, k]*(h[i][k, j]+h[j][k, i]-h[k][i, j])/2)
         for i in r]
    check(all((2*c[i].trace()-(m*h[i]).trace()).expand() == 0
              for i in r), 'connection trace')
    for i, j in product(r, repeat=2):
        # Lower i,j are the free Ricci indices.
        tt = (m*h[i]*m*h[j]).trace()
        div = sum(m[k, k]*m[l, l]*h[l][j, k]*h[k][i, l]
                  for k, l in product(r, repeat=2))
        wave = sum(m[k, k]*m[l, l]*h[l][j, k]*h[l][i, k]
                   for k, l in product(r, repeat=2))
        check((4*(c[i]*c[j]).trace()-tt-2*div+2*wave).expand() == 0,
              'connection product')


def null_stress():
    m = diag(-1, 1, 1, 1, 1)
    k = Matrix([-1, 1, 0, 0, 0])
    q = sym('q', 3)
    q[2, 2] = -q[0, 0]-q[1, 1]
    h = diag(0, 0, q)
    # All five screen polarizations simultaneously.
    r = range(5)
    c = [Matrix(5, 5, lambda a, b:
                m[a, a]*(k[i]*h[a, b]+k[b]*h[a, i]-k[a]*h[i, b])/2)
         for i in r]
    R = Matrix(5, 5, lambda i, j:
               sum(c[s].trace()*c[i][s, j] for s in r)-(c[i]*c[j]).trace())
    check((4*R+(q*q).trace()*k*k.T).expand() == zeros(5), 'stress sign')
    T = Matrix([1, 1, 1, 0, 0])
    X = Matrix([0, -1, -1, 0, 0])
    check(k.dot(T) == 0 and (T.T*m*T)[0] > 0 and (T+X).dot(k) < 0,
          'stationary orthogonality')
    # Tilted time normal, different from T+X. Its slice must contain X.
    n = Matrix([3, 2, -2, 0, 0])
    check(n.dot(m*n) == -1 and n.dot(m*X) == 0 and n.dot(k) == -1,
          'tilted normal')
    check((-2*n.dot(R*X)-(q*q).trace()/2).expand() == 0, 'period sign')


if __name__ == '__main__':
    for dimension in (3, 4, 5):
        symbols_and_gauge(dimension)
        product_identity(dimension)
    null_stress()
    print('PASS: gauge and curvature symbols in 3-5D, 50 full derivative'
          ' product identities, five polarizations, tilted period.')
