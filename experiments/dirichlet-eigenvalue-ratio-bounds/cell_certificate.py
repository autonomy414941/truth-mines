"""Search for the certificates that exact_check.py checks.

Finder.solve asks a floating point solver for multipliers with a margin of positive
definiteness, Finder.exact rounds them to fractions and repairs the rounding error exactly, and
Finder.certify returns the pair only if exact_check.check_pair accepts it.
"""
from fractions import Fraction as Fr

from exact_check import Rejected, check_pair, combination
from moment_model import INEQUALITIES, ONE, SHARED_GRAM_ENTRIES, SHARED_INEQUALITIES, VECTORS

BLOCK_SIZES = (len(VECTORS), 3, 2)


def pivots(model):
    """For every unknown an entry (i, j) of the Gram matrix that is that unknown alone, times a
    constant, and that does not depend on x."""
    gram = model.gram(Fr(2))
    found = {}
    for i in range(len(VECTORS)):
        for j in range(i, len(VECTORS)):
            form = gram[i][j]
            if (i, j) in SHARED_GRAM_ENTRIES or len(form) != 1 or ONE in form:
                continue
            (name, coef), = form.items()
            found.setdefault(name, (i, j, coef))
    assert set(found) == set(model.names)
    return found


def repair(system, cert, piv):
    """Change the pivot entries of the Gram multiplier so that the combination no longer depends
    on the unknowns.  Each pivot entry carries one unknown, so the changes do not interact."""
    total = combination(system, cert)
    z = cert['Z'][0]
    for name, value in total.items():
        if name == ONE or value == 0:
            continue
        i, j, coef = piv[name]
        delta = value / (coef * (1 if i == j else 2))
        z[i][j] -= delta
        if i != j:
            z[j][i] -= delta


def _svec_index(n):
    return [(i, j) for j in range(n) for i in range(j + 1)]


class Finder:
    """Proposes certificate pairs for cells of one interval of x."""

    def __init__(self, model, al, bb, x_lo, x_hi, t_lo, t_hi, margin=1e-6, bits=44):
        import numpy as np
        self.np = np
        self.model, self.al, self.bb = model, al, bb
        self.ends = ((Fr(x_lo), Fr(t_lo)), (Fr(x_hi), Fr(t_hi)))
        self.margin, self.bits = margin, bits
        self.piv = pivots(model)
        self.nv = len(model.names)
        self.sv = [_svec_index(n) for n in BLOCK_SIZES]
        self.nz = sum(len(s) for s in self.sv)
        some_cell = (Fr(0), Fr(1), Fr(0), Fr(1), Fr(0), Fr(1))
        self.fixed = []
        for x, t in self.ends:
            psd, eq, _ = model.system(al, bb, x, t, some_cell)
            cols = np.zeros((self.nv + 1, self.nz))          # effect of each svec coordinate
            shift = np.zeros(self.nv + 1)                    # effect of margin * identity
            k = 0
            for block, sv in zip(psd, self.sv):
                for i, j in sv:
                    w = 1.0 if i == j else np.sqrt(2.0)
                    cols[:, k] = w * self.row(block[i][j])
                    if i == j:
                        shift += self.row(block[i][j])
                    k += 1
            eqs = np.array([self.row(f) for f in eq]).T
            self.fixed.append((cols, shift, eqs))

    def row(self, form):
        r = self.np.zeros(self.nv + 1)
        for key, coef in form.items():
            r[0 if key == ONE else 1 + self.model.index[key]] = float(coef)
        return r

    def solve(self, cell):
        """Return (score, multipliers): score > 0 means a certificate pair is likely."""
        import clarabel
        from scipy import sparse
        np = self.np
        names = [n for n in INEQUALITIES if not (n == 'p_hi' and cell[1] is None)]
        ni, nz, nv = len(names), self.nz, self.nv
        per = nz + ni + 3                       # variables of one endpoint
        nvar = 2 * per + 1                      # ... and the score s
        phi, shifts = [], []
        for (x, t), (cols, shift, eqs) in zip(self.ends, self.fixed):
            _, _, ineq = self.model.system(self.al, self.bb, x, t, cell)
            ine = np.array([self.row(ineq[n]) for n in names]).T
            phi.append(np.hstack([cols, ine, eqs]))
            shifts.append(self.margin * shift)
        rows, rhs = [], []
        for e in (0, 1):                        # the combination does not depend on v
            block = np.zeros((nv, nvar))
            block[:, e * per:(e + 1) * per] = phi[e][1:]
            rows.append(block)
            rhs.append(-shifts[e][1:])
        share = []
        for name in SHARED_INEQUALITIES:
            r = np.zeros(nvar)
            r[nz + names.index(name)], r[per + nz + names.index(name)] = 1.0, -1.0
            share.append(r)
        for i, j in SHARED_GRAM_ENTRIES:
            r = np.zeros(nvar)
            k = self.sv[0].index((i, j))
            r[k], r[per + k] = 1.0, -1.0
            share.append(r)
        rows.append(np.array(share))
        rhs.append(np.zeros(len(share)))
        norm = np.zeros(nvar)                   # normalisation: traces and multipliers sum to 1
        for e in (0, 1):
            k = 0
            for sv in self.sv:
                for i, j in sv:
                    if i == j:
                        norm[e * per + k] = 1.0
                    k += 1
            norm[e * per + nz:e * per + nz + ni] = 1.0
        rows.append(norm[None, :])
        rhs.append(np.array([1.0]))
        n_zero = sum(len(r) for r in rhs)
        nonneg, nonneg_rhs = [], []
        for e in (0, 1):                        # -constant - s >= 0
            r = np.zeros(nvar)
            r[e * per:(e + 1) * per] = phi[e][0]
            r[-1] = 1.0
            nonneg.append(r)
            nonneg_rhs.append(-shifts[e][0])
            for q in range(ni):                 # nu >= 0
                r = np.zeros(nvar)
                r[e * per + nz + q] = -1.0
                nonneg.append(r)
                nonneg_rhs.append(0.0)
        rows.append(np.array(nonneg))
        rhs.append(np.array(nonneg_rhs))
        cones = [clarabel.ZeroConeT(n_zero), clarabel.NonnegativeConeT(len(nonneg))]
        for e in (0, 1):                        # the matrices minus margin * identity
            k = 0
            for n, sv in zip(BLOCK_SIZES, self.sv):
                block = np.zeros((len(sv), nvar))
                for q in range(len(sv)):
                    block[q, e * per + k + q] = -1.0
                rows.append(block)
                rhs.append(np.zeros(len(sv)))
                cones.append(clarabel.PSDTriangleConeT(n))
                k += len(sv)
        A = sparse.csc_matrix(np.vstack(rows))
        b = np.concatenate(rhs)
        q = np.zeros(nvar)
        q[-1] = -1.0
        settings = clarabel.DefaultSettings()
        settings.verbose = False
        settings.tol_feas, settings.tol_gap_abs, settings.tol_gap_rel = 1e-10, 1e-10, 1e-10
        try:
            sol = clarabel.DefaultSolver(sparse.csc_matrix((nvar, nvar)), q, A, b, cones, settings).solve()
        except BaseException as err:            # the solver can panic on an eigenvalue failure
            if isinstance(err, (KeyboardInterrupt, SystemExit)):
                raise
            return None, 'solver error: %s' % type(err).__name__
        status = str(sol.status)
        if 'Solved' not in status:
            return None, status
        y = np.array(sol.x)
        # the multipliers of the rows "the combination does not depend on v" are, up to a
        # factor, the values v of a point that nearly solves the relaxed system at x_lo
        z = np.array(sol.z)
        weight = z[n_zero]
        self.point = None if weight < 1e-12 else dict(zip(self.model.names, z[:nv] / weight))
        out = []
        for e in (0, 1):
            part = y[e * per:(e + 1) * per]
            Z, k = [], 0
            for n, sv in zip(BLOCK_SIZES, self.sv):
                m = np.zeros((n, n))
                for q, (i, j) in enumerate(sv):
                    val = part[k + q] / (1.0 if i == j else np.sqrt(2.0))
                    m[i, j] = m[j, i] = val
                Z.append(m + self.margin * np.eye(n))
                k += len(sv)
            nu = dict(zip(names, part[nz:nz + ni]))
            out.append({'Z': Z, 'nu': nu, 'mu': part[nz + ni:]})
        return float(y[-1]), out

    def exact(self, cell, floats):
        """Round the floating point multipliers and repair them; the result is unchecked."""
        scale_ = 1 << self.bits
        rnd = lambda v: Fr(int(round(float(v) * scale_)), scale_)
        pair = []
        for cert in floats:
            Z = []
            for m in cert['Z']:
                n = len(m)
                Z.append([[rnd(m[min(i, j)][max(i, j)]) for j in range(n)] for i in range(n)])
            nu = {k: max(rnd(v), Fr(0)) for k, v in cert['nu'].items()}
            pair.append({'Z': Z, 'nu': nu, 'mu': [rnd(v) for v in cert['mu']]})
        for name in SHARED_INEQUALITIES:
            pair[1]['nu'][name] = pair[0]['nu'][name]
        for i, j in SHARED_GRAM_ENTRIES:
            pair[1]['Z'][0][i][j] = pair[1]['Z'][0][j][i] = pair[0]['Z'][0][i][j]
        for (x, t), cert in zip(self.ends, pair):
            repair(self.model.system(self.al, self.bb, x, t, cell), cert, self.piv)
        return pair

    def certify(self, cell):
        """Return (pair, info).  pair is an exactly checked certificate pair or None."""
        score, floats = self.solve(cell)
        if score is None:
            return None, {'status': floats}
        info = {'score': score, 'nu': {k: float(v) for k, v in floats[0]['nu'].items()},
                'point': self.point}
        if score <= 0:
            return None, info
        pair = self.exact(cell, floats)
        (x_lo, t_lo), (x_hi, t_hi) = self.ends
        try:
            check_pair(self.model, self.al, self.bb, x_lo, x_hi, t_lo, t_hi, cell, pair)
        except Rejected as err:
            info['rejected'] = str(err)
            return None, info
        return pair, info
