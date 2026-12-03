"""Exact linear relations between integrals of the first two Dirichlet eigenfunctions of a
bounded domain in the plane, and the relaxed system they give on a cell of parameters.

Setting.  lambda1 = 1 after scaling, lambda2 = x, and lambda3 >= t is assumed.
    f0 = u1                     the first eigenfunction, nonnegative, norm 1
    f1 = u1^beta / |u1^beta|    a power of it, beta > 1, norm 1
    U  = u2                     a second eigenfunction, norm 1
X, Y are orthonormal coordinates (see "frame" below).  The eleven vectors are

    F_i = f_i,   P_i^a = a f_i,   Q_i^a = d_a f_i   (i = 0, 1; a = X, Y),   U.

Every inner product of two of them is an affine function of 29 unknown numbers:

    m            <f0, f1>
    x1_ij_a      int a f_i f_j
    x2_ij_ab     int a b f_i f_j
    g_ij_xx, g_ij_xy   int d_a f_i d_b f_j  (symmetric in a, b; the trace is known)
    c            <f1, U>
    r_i_a        <a f_i, U>
    h_a          <f1, d_a U>

Frame.  With fixed numbers al = (al0, al1) and bb = (b0, b1), all positive or zero with
al0, b0 > 0, the direction and origin of Y are chosen so that  phi_Y = Y (al0 f0 + al1 f1)
is orthogonal to u1 and u2, and the origin of X so that  phi_X = X (b0 f0 + b1 f1)  is
orthogonal to u1.  The signs of u2 and of X are chosen so that

    c = <f1, U> >= 0,      p = <phi_X, U> >= 0.

All numbers are fractions.Fraction; nothing here uses floating point.
"""
from fractions import Fraction as Fr

AXES = ('x', 'y')
VECTORS = ([('F', 0), ('F', 1)] + [('P', i, a) for i in (0, 1) for a in AXES]
           + [('Q', i, a) for i in (0, 1) for a in AXES] + [('U',)])
ORDER = {'F': 0, 'P': 1, 'Q': 2, 'U': 3}
ONE = '1'
INEQUALITIES = ('Y', 'X', 'W', 'p_lo', 'p_hi', 'm_lo', 'm_hi', 'c_lo', 'c_hi')
# multipliers that a pair of endpoint certificates must share: the three inequalities whose
# coefficients depend on x, and the two entries of the Gram matrix that depend on x
SHARED_INEQUALITIES = ('Y', 'X', 'W')
SHARED_GRAM_ENTRIES = ((VECTORS.index(('Q', 0, 'x')), VECTORS.index(('U',))),
                       (VECTORS.index(('Q', 0, 'y')), VECTORS.index(('U',))))


def pair(i, j):
    return '%d%d' % (min(i, j), max(i, j))


def add(*forms):
    out = {}
    for f in forms:
        for k, v in f.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v != 0}


def scale(c, f):
    return {k: c * v for k, v in f.items() if c * v != 0}


def const(c):
    return {ONE: Fr(c)} if c != 0 else {}


def secant(lo, hi, form):
    """An affine function that is >= z^2 for every z in [lo, hi], applied to z = form."""
    return add(scale(lo + hi, form), const(-lo * hi))


class Model:
    def __init__(self, beta):
        self.beta = Fr(beta)
        if not self.beta > 1:
            raise ValueError('beta must exceed 1')
        self.b = (Fr(1), self.beta)
        names = ['m']
        for kind, tails in (('x1', AXES), ('x2', ('xx', 'xy', 'yy')), ('g', ('xx', 'xy'))):
            names += ['%s_%s_%s' % (kind, ij, t) for ij in ('00', '01', '11') for t in tails]
        names += ['c'] + ['r_%d_%s' % (i, a) for i in (0, 1) for a in AXES] + ['h_x', 'h_y']
        self.names = names
        self.index = {n: k for k, n in enumerate(names)}

    # ---- integrals of f_i f_j --------------------------------------------------------------
    def mass(self, i, j):
        return const(1) if i == j else {'m': Fr(1)}

    def first(self, i, j, a):
        return {'x1_%s_%s' % (pair(i, j), a): Fr(1)}

    def second(self, i, j, a, b):
        return {'x2_%s_%s' % (pair(i, j), ''.join(sorted(a + b))): Fr(1)}

    def grad(self, i, j, a, b):
        """int d_a f_i d_b f_j.  Symmetric in (a, b) because both are powers of u1; the trace
        is int grad f_i . grad f_j = b_i b_j <f_i, f_j> / (b_i + b_j - 1)."""
        ij = pair(i, j)
        if a != b:
            return {'g_%s_xy' % ij: Fr(1)}
        if a == 'x':
            return {'g_%s_xx' % ij: Fr(1)}
        trace = self.b[i] * self.b[j] / (self.b[i] + self.b[j] - 1)
        return add(scale(trace, self.mass(i, j)), {'g_%s_xx' % ij: Fr(-1)})

    # ---- inner products of the eleven vectors -----------------------------------------------
    def inner(self, v, w, x):
        if ORDER[v[0]] > ORDER[w[0]]:
            v, w = w, v
        tv, tw = v[0], w[0]
        if tv == 'F':
            i = v[1]
            if tw == 'F':
                return self.mass(i, w[1])
            if tw == 'P':
                return self.first(i, w[1], w[2])
            if tw == 'Q':
                return {}                      # int f_i d_a f_j is the integral of a derivative
            return {} if i == 0 else {'c': Fr(1)}
        if tv == 'P':
            i, a = v[1], v[2]
            if tw == 'P':
                return self.second(i, w[1], a, w[2])
            if tw == 'Q':
                j, b = w[1], w[2]
                if a != b:
                    return {}
                return scale(-self.b[j] / (self.b[i] + self.b[j]), self.mass(i, j))
            return {'r_%d_%s' % (i, a): Fr(1)}
        if tv == 'Q':
            i, a = v[1], v[2]
            if tw == 'Q':
                return self.grad(i, w[1], a, w[2])
            # <d_a f_i, U> = -<f_i, d_a U>; for i = 0 the commutator of the Laplacian with the
            # coordinate gives <u1, d_a u2> = (x - 1)/2 <a u1, u2>
            if i == 0:
                return {'r_0_%s' % a: -(Fr(x) - 1) / 2}
            return {'h_%s' % a: Fr(-1)}
        return const(1)

    def gram(self, x):
        return [[self.inner(v, w, x) for w in VECTORS] for v in VECTORS]

    def mixed_moment_block(self):
        """Gram matrix of g, X g, Y g with g = sqrt(f0 f1)."""
        rows = [[self.mass(0, 1), self.first(0, 1, 'x'), self.first(0, 1, 'y')]]
        for a in AXES:
            rows.append([self.first(0, 1, a)] + [self.second(0, 1, a, b) for b in AXES])
        return rows

    def mixed_gradient_block(self):
        """int d_a f0 d_b f1 is a positive multiple of int u1^(beta-1) d_a u1 d_b u1."""
        return [[self.grad(0, 1, a, b) for b in AXES] for a in AXES]

    def energy(self, i, a, j, b):
        """int grad(a f_i) . grad(b f_j)."""
        s = self.b[i] + self.b[j]
        inside = self.second(i, j, a, b)
        if a == b:
            inside = add(inside, scale(2 / s, self.mass(i, j)))
        return scale(self.b[i] * self.b[j] / (s - 1), inside)

    # ---- the three trial functions ----------------------------------------------------------
    def quadratic(self, coef, a, t):
        """E(phi) - t |phi|^2 for phi = a (coef0 f0 + coef1 f1)."""
        terms = []
        for i in (0, 1):
            for j in (0, 1):
                terms.append(scale(coef[i] * coef[j], add(self.energy(i, a, j, a),
                                                          scale(-t, self.second(i, j, a, a)))))
        return add(*terms)

    def overlap_u2(self, coef, a):
        return add(*[scale(coef[i], {'r_%d_%s' % (i, a): Fr(1)}) for i in (0, 1)])

    def overlap_u1(self, coef, a):
        return add(*[scale(coef[i], self.first(0, i, a)) for i in (0, 1)])

    def system(self, al, bb, x, t, cell):
        """The relaxed system at the point (x, t) on a cell
            cell = (p_lo, p_hi, m_lo, m_hi, c_lo, c_hi),   p_hi = None for the tail p >= p_lo.
        Returns (psd, eq, ineq): matrices of affine forms that are positive semidefinite, affine
        forms that vanish, and a dict of affine forms that are nonnegative, for the true values
        of the unknowns of any set with lambda2 = x lambda1, lambda3 >= t lambda1 and (p, m, c)
        in the cell.  Every coefficient is an affine function of (x, t)."""
        x, t = Fr(x), Fr(t)
        p_lo, p_hi, m_lo, m_hi, c_lo, c_hi = cell
        psd = [self.gram(x), self.mixed_moment_block(), self.mixed_gradient_block()]
        eq = [self.overlap_u1(al, 'y'), self.overlap_u2(al, 'y'), self.overlap_u1(bb, 'x')]
        p, m, c = self.overlap_u2(bb, 'x'), {'m': Fr(1)}, {'c': Fr(1)}
        ineq = {'Y': self.quadratic(al, 'y', t)}
        if p_hi is None:
            # p^2 <= |phi_X|^2 because |u2| = 1, so E - t G + (t - x) p^2 >= 0 gives E - x G >= 0
            ineq['X'] = self.quadratic(bb, 'x', x)
        else:
            ineq['X'] = add(self.quadratic(bb, 'x', t), scale(t - x, secant(p_lo, p_hi, p)))
        e_w = self.beta ** 2 / (2 * self.beta - 1)
        ineq['W'] = add(scale(t - 1, secant(m_lo, m_hi, m)), scale(t - x, secant(c_lo, c_hi, c)),
                        const(e_w - t))
        ineq['p_lo'] = add(p, const(-p_lo))
        if p_hi is not None:
            ineq['p_hi'] = add(scale(-1, p), const(p_hi))
        ineq['m_lo'] = add(m, const(-m_lo))
        ineq['m_hi'] = add(scale(-1, m), const(m_hi))
        ineq['c_lo'] = add(c, const(-c_lo))
        ineq['c_hi'] = add(scale(-1, c), const(c_hi))
        return psd, eq, ineq
