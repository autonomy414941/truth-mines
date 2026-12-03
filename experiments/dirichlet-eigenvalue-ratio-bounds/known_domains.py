"""Values of the unknowns of moment_model.py on domains whose eigenfunctions are known in closed
form, computed by Gauss quadrature.  Used to test the relations, and as feasible points."""
import numpy as np

from moment_model import AXES, VECTORS


def gauss(n):
    t, w = np.polynomial.legendre.leggauss(n)
    return 0.5 * (t + 1), 0.5 * w


def rectangle(a, n=160):
    """[0, a] x [0, 1] with a > 1: modes (1,1) and (2,1)."""
    t, w = gauss(n)
    X, Y = np.meshgrid(a * t, t, indexing='ij')
    W = np.outer(a * w, w)
    pi = np.pi
    u1 = np.sin(pi * X / a) * np.sin(pi * Y)
    g1 = (pi / a * np.cos(pi * X / a) * np.sin(pi * Y), pi * np.sin(pi * X / a) * np.cos(pi * Y))
    u2 = np.sin(2 * pi * X / a) * np.sin(pi * Y)
    g2 = (2 * pi / a * np.cos(2 * pi * X / a) * np.sin(pi * Y), pi * np.sin(2 * pi * X / a) * np.cos(pi * Y))
    lam = [pi ** 2 * (1 / a ** 2 + 1), pi ** 2 * (4 / a ** 2 + 1),
           pi ** 2 * min(9 / a ** 2 + 1, 1 / a ** 2 + 4)]
    return X, Y, W, u1, g1, u2, g2, lam


def right_isosceles_triangle(n=160):
    """0 < y < x < 1: modes (2,1) and (3,1); the third eigenvalue belongs to (3,2)."""
    t, w = gauss(n)
    S, R = np.meshgrid(t, t, indexing='ij')
    X, Y = S, S * R
    W = np.outer(w, w) * S
    pi = np.pi

    def mode(p, q):
        u = np.sin(p * pi * X) * np.sin(q * pi * Y) - np.sin(q * pi * X) * np.sin(p * pi * Y)
        ux = p * pi * np.cos(p * pi * X) * np.sin(q * pi * Y) - q * pi * np.cos(q * pi * X) * np.sin(p * pi * Y)
        uy = q * pi * np.sin(p * pi * X) * np.cos(q * pi * Y) - p * pi * np.sin(q * pi * X) * np.cos(p * pi * Y)
        return u, (ux, uy)

    u1, g1 = mode(2, 1)
    u1, g1 = -u1, (-g1[0], -g1[1])
    u2, g2 = mode(3, 1)
    return X, Y, W, u1, g1, u2, g2, [5 * pi ** 2, 10 * pi ** 2, 13 * pi ** 2]


def sector(order=3, n=160):
    """Circular sector of radius 1 and angle pi/order.  Its eigenfunctions are
    J_k(j r) sin(k theta) with k a multiple of the order; for order 3 the first three eigenvalues
    are the squares of j_{3,1} < j_{3,2} < j_{6,1}."""
    from scipy.special import jn_zeros, jv, jvp
    t, w = gauss(n)
    R, T = np.meshgrid(t, np.pi / order * t, indexing='ij')
    W = np.outer(w, np.pi / order * w) * R
    X, Y = R * np.cos(T), R * np.sin(T)
    zeros = jn_zeros(order, 3)
    third = min(zeros[2], jn_zeros(2 * order, 1)[0])
    assert zeros[1] < third

    def mode(j):
        u = jv(order, j * R) * np.sin(order * T)
        ur = j * jvp(order, j * R) * np.sin(order * T)
        ut = order * jv(order, j * R) * np.cos(order * T) / R
        return u, (ur * np.cos(T) - ut * np.sin(T), ur * np.sin(T) + ut * np.cos(T))

    u1, g1 = mode(zeros[0])
    u2, g2 = mode(zeros[1])
    return X, Y, W, u1, g1, u2, g2, [zeros[0] ** 2, zeros[1] ** 2, third ** 2]


class Fields:
    """The eleven vectors of the model in the frame of moment_model.py, on quadrature nodes."""

    def __init__(self, domain, beta, al, bb):
        X, Y, W, u1, g1, u2, g2, lam = domain
        beta, al, bb = float(beta), [float(v) for v in al], [float(v) for v in bb]
        sig = np.sqrt(lam[0])                       # scale lengths so that lambda1 = 1
        self.x, self.t = lam[1] / lam[0], lam[2] / lam[0]
        W = W * sig ** 2
        self.W = W
        I = self.integral
        u1 = np.abs(u1)
        n1, n2 = np.sqrt(I(u1 * u1)), np.sqrt(I(u2 * u2))
        f0, d0 = u1 / n1, [g / (n1 * sig) for g in g1]
        U, dU = u2 / n2, [g / (n2 * sig) for g in g2]
        pw = f0 ** beta
        nw = np.sqrt(I(pw * pw))
        f1, d1 = pw / nw, [beta * f0 ** (beta - 1) * g / nw for g in d0]
        if I(f1 * U) < 0:
            U, dU = -U, [-g for g in dU]
        co = [sig * X, sig * Y]
        fy = al[0] * f0 + al[1] * f1
        fx = bb[0] * f0 + bb[1] * f1
        # direction n of Y: the vector <co fy, U> - <fy, U> <co fy, f0> / <fy, f0> is normal to it
        v = [I(c * fy * U) - I(fy * U) * I(c * fy * f0) / I(fy * f0) for c in co]
        nrm = np.hypot(*v)
        n = (-v[1] / nrm, v[0] / nrm) if nrm > 1e-12 else (0.0, 1.0)
        e = (n[1], -n[0])
        Yc = n[0] * co[0] + n[1] * co[1]
        Yc = Yc - I(Yc * fy * f0) / I(fy * f0)
        Xc = e[0] * co[0] + e[1] * co[1]
        Xc = Xc - I(Xc * fx * f0) / I(fx * f0)
        if I(Xc * fx * U) < 0:
            e = (-e[0], -e[1])
            Xc = -Xc
        rot = lambda g: {'x': e[0] * g[0] + e[1] * g[1], 'y': n[0] * g[0] + n[1] * g[1]}
        self.f, self.df, self.U, self.dU = [f0, f1], [rot(d0), rot(d1)], U, rot(dU)
        self.co = {'x': Xc, 'y': Yc}
        self.al, self.bb = al, bb

    def integral(self, f):
        return float((self.W * f).sum())

    def vector(self, v):
        if v[0] == 'F':
            return self.f[v[1]]
        if v[0] == 'P':
            return self.co[v[2]] * self.f[v[1]]
        if v[0] == 'Q':
            return self.df[v[1]][v[2]]
        return self.U

    def gram(self):
        vs = [self.vector(v) for v in VECTORS]
        return np.array([[self.integral(a * b) for b in vs] for a in vs])

    def gradient_of_p(self, i, a):
        """Gradient of a f_i."""
        return {b: (self.f[i] if a == b else 0.0) + self.co[a] * self.df[i][b] for b in AXES}

    def energy(self, i, a, j, b):
        ga, gb = self.gradient_of_p(i, a), self.gradient_of_p(j, b)
        return self.integral(ga['x'] * gb['x'] + ga['y'] * gb['y'])

    def unknowns(self, model):
        I, f, df, co, U, dU = self.integral, self.f, self.df, self.co, self.U, self.dU
        out = {}
        for name in model.names:
            p = name.split('_')
            if p[0] == 'm':
                val = I(f[0] * f[1])
            elif p[0] == 'c':
                val = I(f[1] * U)
            elif p[0] == 'x1':
                val = I(co[p[2]] * f[int(p[1][0])] * f[int(p[1][1])])
            elif p[0] == 'x2':
                val = I(co[p[2][0]] * co[p[2][1]] * f[int(p[1][0])] * f[int(p[1][1])])
            elif p[0] == 'g':
                val = I(df[int(p[1][0])][p[2][0]] * df[int(p[1][1])][p[2][1]])
            elif p[0] == 'r':
                val = I(co[p[2]] * f[int(p[1])] * U)
            else:
                val = I(f[1] * dU[p[1]])
            out[name] = val
        return out


def evaluate(form, values):
    """Value of an affine form of moment_model.py (dict name -> Fraction) at float values."""
    return sum(float(c) * (1.0 if k == '1' else values[k]) for k, c in form.items())


def evaluate_matrix(rows, values):
    return np.array([[evaluate(f, values) for f in row] for row in rows])
