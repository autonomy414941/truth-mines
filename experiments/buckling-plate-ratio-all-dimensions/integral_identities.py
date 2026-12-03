"""The integral identities of the proof, each computed on both sides for an explicit function
(standard library only).

The identities hold for every function u of H^2_0 of a bounded open set, with x measured from any
point p. Here u is a polynomial on the cube that vanishes to second order on the boundary, and
both sides are exact rational numbers.
"""
from fractions import Fraction

from product_functions import ProductSum, poly, total


def integrals(u, origin):
    """The integrals of the proof for the function u, with x measured from the point origin."""
    n = u.dimension
    x = [poly(-Fraction(p), 1) for p in origin]
    gradient = [u.derivative(i) for i in range(n)]
    lap = u.laplacian()
    radial = total(gradient[i].times(i, x[i]) for i in range(n))
    x_u = [u.times(i, x[i]) for i in range(n)]
    x_lap = [lap.times(i, x[i]) for i in range(n)]
    square_u = total(x_u[i].times(i, x[i]) for i in range(n))
    return {
        'n': n, 'u': u, 'gradient': gradient, 'laplacian': lap, 'radial': radial, 'x_u': x_u,
        'x_laplacian': x_lap, 'square_u': square_u, 'x': x,
        'M': u.integral_with(u),
        'G': sum(d.integral_with(d) for d in gradient),
        'L': lap.integral_with(lap),
        'R': radial.integral_with(radial),
        'S': sum(f.integral_with(f) for f in x_u),
        'T': sum(d.times(i, x[i]).integral_with(d.times(i, x[i])) for d in gradient for i in range(n)),
        'A': sum(f.integral_with(f) for f in x_lap),
    }


def identities(q):
    """The list of (name, left side, right side)."""
    n, u, gradient, lap = q['n'], q['u'], q['gradient'], q['laplacian']
    x, x_u, radial, square_u = q['x'], q['x_u'], q['radial'], q['square_u']
    M, G, L, R, S, T, A = (q[k] for k in 'MGLRSTA')
    h = Fraction(n, 2)
    out = [
        ('int u Laplace(u) = -int |grad u|^2', u.integral_with(lap), -G),
        ('int u (x.grad u) = -(n/2) int u^2', u.integral_with(radial), -h * M),
        ('int Laplace(u) (x.grad u) = ((n-2)/2) int |grad u|^2', lap.integral_with(radial), (h - 1) * G),
        ('int |x|^2 u Laplace(u) = n int u^2 - int |x|^2 |grad u|^2',
         sum(f.integral_with(g) for f, g in zip(x_u, q['x_laplacian'])), 2 * h * M - T),
        ('sum_i int |grad(x_i u)|^2 = int |x|^2 |grad u|^2',
         sum(f.derivative(j).integral_with(f.derivative(j)) for f in x_u for j in range(n)), T),
        ('sum_i int (Laplace(x_i u))^2 = int |x|^2 (Laplace u)^2 + 2n int |grad u|^2',
         sum(f.laplacian().integral_with(f.laplacian()) for f in x_u), A + 4 * h * G),
        ('int Laplace(u) Laplace(|x|^2 u) = int |x|^2 (Laplace u)^2 - 4 int |grad u|^2',
         lap.integral_with(square_u.laplacian()), A - 4 * G),
        ('int grad u . grad(|x|^2 u) = int |x|^2 |grad u|^2 - n int u^2',
         sum(gradient[j].integral_with(square_u.derivative(j)) for j in range(n)), T - 2 * h * M),
    ]
    for i in range(n):
        out.append(('int u d_%d u = 0' % (i + 1), u.integral_with(gradient[i]), Fraction(0)))
        out.append(('int grad(x_%d u) . grad u = int x_%d |grad u|^2' % (i + 1, i + 1),
                    sum(x_u[i].derivative(j).integral_with(gradient[j]) for j in range(n)),
                    sum(gradient[j].times(i, x[i]).integral_with(gradient[j]) for j in range(n))))
    for a, b, c in ((1, 0, 0), (2, -3, 5), (-1, 4, 7)):
        f = u.scaled(a) + lap.scaled(b) + radial.scaled(c)
        out.append(('int (%d u + %d Laplace(u) + %d x.grad u)^2' % (a, b, c), f.integral_with(f),
                    M * a * a + L * b * b + R * c * c - 2 * G * a * b - 2 * h * M * a * c
                    + (2 * h - 2) * G * b * c))
        left = Fraction(0)
        for i in range(n):
            f = gradient[i].scaled(a) + x_u[i].scaled(b) + q['x_laplacian'][i].scaled(c)
            left += f.integral_with(f)
        out.append(('int |%d grad u + %d x u + %d x Laplace(u)|^2' % (a, b, c), left,
                    G * a * a + S * b * b + A * c * c - 2 * h * M * a * b + (2 * h - 2) * G * a * c
                    + 2 * (2 * h * M - T) * b * c))
    return out


def failures(q):
    """The names of the identities whose two sides differ, and of the inequality if it fails."""
    out = [name for name, left, right in identities(q) if left != right]
    if not q['R'] <= q['T']:
        out.append('int (x.grad u)^2 <= int |x|^2 |grad u|^2')
    return out


def shifted_origin(n):
    return [Fraction((-1) ** i * (i + 1), 7) for i in range(n)]
