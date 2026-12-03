"""Search for the certificates that verify_bounds.py checks.  Needs numpy, scipy and clarabel.

Finder.solve asks a floating point solver for multipliers with a margin of positive
definiteness, Finder.exact rounds them to fractions and repairs the rounding error exactly, and
Finder.certify returns the certificate only if exact_check.check_point accepts it.

usage:
  find_certificates.py probe KIND T LO HI     one cell; LO or HI may be "none"
  find_certificates.py cover KIND T LEFT RIGHT WIDTH OUT.json [WORKERS]
      end cells kappa <= LEFT and kappa >= RIGHT, cells of at most WIDTH between them
"""
import json
import sys
from fractions import Fraction as Fr

from exact_check import Rejected, check_point, combination
from moment_forms import ONE
from ratio_system import Model

LAM1 = {'buckling': Fr(15), 'plate': Fr(100)}


def _svec_index(n):
    return [(i, j) for j in range(n) for i in range(j + 1)]


def reduced_equations(model):
    """Combinations of the equations of the model that contain only moments of its Gram matrix.
    Returns pairs (form, {index of equation: weight}); they span all such combinations."""
    inside = set(model.keys) | {ONE}
    pivots, out = {}, []
    for l, form in enumerate(model.eq):
        row, weights = dict(form), {l: Fr(1)}
        while True:
            hit = [k for k in row if k in pivots]
            if not hit:
                break
            c = row[hit[0]]
            prow, pweights = pivots[hit[0]]
            for k, v in prow.items():
                row[k] = row.get(k, 0) - c * v
            for k, v in pweights.items():
                weights[k] = weights.get(k, 0) - c * v
            row = {k: v for k, v in row.items() if v}
        away = sorted(k for k in row if k not in inside)
        if away:
            c = row[away[0]]
            pivots[away[0]] = ({k: v / c for k, v in row.items()}, {k: v / c for k, v in weights.items()})
        elif row:
            out.append((row, {k: v for k, v in weights.items() if v}))
    return out


class Finder:
    def __init__(self, model, margin=1e-7, bits=64):
        import numpy as np
        self.np = np
        self.model, self.margin, self.bits = model, margin, bits
        self.index = {k: 1 + i for i, k in enumerate(model.keys)}
        self.index[ONE] = 0
        self.nk = len(model.keys) + 1
        self.pivot = {}
        n = len(model.gram)
        for i in range(n):
            for j in range(i, n):
                (k, _), = model.gram[i][j].items()
                self.pivot.setdefault(k, (i, j))
        self.reduced = reduced_equations(model)
        self.eq_cols = self.columns([form for form, _ in self.reduced])
        self.gram_cols = self.block_columns(model.gram)

    def row(self, form):
        r = self.np.zeros(self.nk)
        for k, v in form.items():
            r[self.index[k]] = float(v)
        return r

    def columns(self, forms):
        return self.np.array([self.row(f) for f in forms]).T.reshape(self.nk, len(forms))

    def block_columns(self, block):
        """Effect of every svec coordinate of the multiplier, and of the identity matrix."""
        np = self.np
        sv = _svec_index(len(block))
        cols = np.zeros((self.nk, len(sv)))
        shift = np.zeros(self.nk)
        for q, (i, j) in enumerate(sv):
            r = self.row(block[i][j])
            cols[:, q] = r if i == j else np.sqrt(2.0) * r
            if i == j:
                shift += r
        return cols, shift

    def solve(self, system):
        """Return (score, multipliers): score > 0 means a certificate is likely."""
        import clarabel
        from scipy import sparse
        np = self.np
        psd, eq, ineq = system
        names = sorted(ineq)
        blocks = [self.gram_cols, self.block_columns(psd[1])]
        sizes = [len(b) for b in psd]
        nz = [c.shape[1] for c, _ in blocks]
        ni, ne = len(names), len(self.reduced)
        nvar = sum(nz) + ni + ne + 1
        phi = np.hstack([blocks[0][0], blocks[1][0], self.columns([ineq[n] for n in names]), self.eq_cols,
                         np.zeros((self.nk, 1))])
        shift = self.margin * (blocks[0][1] + blocks[1][1])
        rows, rhs = [phi[1:]], [-shift[1:]]                    # no dependence on the moments
        norm = np.zeros(nvar)                                  # traces and nu sum to 1
        k = 0
        for size, n_sv in zip(sizes, nz):
            for q, (i, j) in enumerate(_svec_index(size)):
                if i == j:
                    norm[k + q] = 1.0
            k += n_sv
        norm[k:k + ni] = 1.0
        rows.append(norm[None, :])
        rhs.append(np.array([1.0]))
        n_zero = self.nk - 1 + 1
        nonneg = [phi[0].copy()]                               # -constant - score >= 0
        nonneg[0][-1] = 1.0
        nonneg_rhs = [-shift[0]]
        for q in range(ni):
            r = np.zeros(nvar)
            r[sum(nz) + q] = -1.0
            nonneg.append(r)
            nonneg_rhs.append(0.0)
        rows.append(np.array(nonneg))
        rhs.append(np.array(nonneg_rhs))
        cones = [clarabel.ZeroConeT(n_zero), clarabel.NonnegativeConeT(len(nonneg))]
        k = 0
        for size, n_sv in zip(sizes, nz):
            block = np.zeros((n_sv, nvar))
            block[np.arange(n_sv), k + np.arange(n_sv)] = -1.0
            rows.append(block)
            rhs.append(np.zeros(n_sv))
            cones.append(clarabel.PSDTriangleConeT(size))
            k += n_sv
        A = sparse.csc_matrix(np.vstack(rows))
        b = np.concatenate(rhs)
        q = np.zeros(nvar)
        q[-1] = -1.0
        settings = clarabel.DefaultSettings()
        settings.verbose = False
        settings.tol_feas, settings.tol_gap_abs, settings.tol_gap_rel = 1e-10, 1e-10, 1e-10
        try:
            sol = clarabel.DefaultSolver(sparse.csc_matrix((nvar, nvar)), q, A, b, cones, settings).solve()
        except BaseException as err:                           # the solver can panic
            if isinstance(err, (KeyboardInterrupt, SystemExit)):
                raise
            return None, 'solver error: %s' % type(err).__name__
        status = str(sol.status)
        if 'Solved' not in status:
            return None, status
        y = np.array(sol.x)
        Z, k = [], 0
        for size, n_sv in zip(sizes, nz):
            m = np.zeros((size, size))
            for p, (i, j) in enumerate(_svec_index(size)):
                m[i, j] = m[j, i] = y[k + p] / (1.0 if i == j else np.sqrt(2.0))
            Z.append(m + self.margin * np.eye(size))
            k += n_sv
        nu = dict(zip(names, y[k:k + ni]))
        return float(y[-1]), {'Z': Z, 'nu': nu, 'mu': y[k + ni:k + ni + ne]}

    def exact(self, system, floats):
        """Round the floating point multipliers and repair them; the result is unchecked."""
        scale = 1 << self.bits
        rnd = lambda v: Fr(int(round(float(v) * scale)), scale)
        Z = []
        for m in floats['Z']:
            n = len(m)
            Z.append([[rnd(m[min(i, j)][max(i, j)]) for j in range(n)] for i in range(n)])
        mu = [Fr(0)] * len(self.model.eq)
        for value, (_, weights) in zip(floats['mu'], self.reduced):
            value = rnd(value)
            for l, w in weights.items():
                mu[l] += value * w
        cert = {'Z': Z, 'nu': {k: max(rnd(v), Fr(0)) for k, v in floats['nu'].items()}, 'mu': mu}
        # every moment is alone in an entry of the Gram matrix: change that entry of its multiplier
        for k, value in combination(system, cert).items():
            if k == ONE or value == 0:
                continue
            i, j = self.pivot[k]
            delta = value / (1 if i == j else 2)
            Z[0][i][j] -= delta
            if i != j:
                Z[0][j][i] -= delta
        return cert

    def certify(self, t, lo, hi, margins=(1e-7, 1e-6, 1e-8, 1e-9)):
        """Return (certificate or None, info).  The margin of positive definiteness trades the
        room left for the repair against the room left for the certificate; several are tried."""
        system = self.model.system(t, lo, hi)
        info = {}
        for self.margin in margins:
            score, floats = self.solve(system)
            if score is None:
                info = {'status': floats, 'margin': self.margin}
                continue
            if score <= 0:
                info = {'score': score, 'margin': self.margin}
                continue
            cert = self.exact(system, floats)
            try:
                constant = check_point(system, cert)
            except Rejected as err:
                info = {'score': score, 'rejected': str(err), 'margin': self.margin}
                continue
            return cert, {'score': score, 'constant': float(constant), 'margin': self.margin}
        return None, info


def encode(cert, lo, hi):
    text = lambda v: None if v is None else str(v)
    return {'lo': text(lo), 'hi': text(hi),
            'Z': [[[str(z[i][j]) for j in range(i + 1)] for i in range(len(z))] for z in cert['Z']],
            'nu': {k: str(v) for k, v in cert['nu'].items()}, 'mu': [str(v) for v in cert['mu']]}


_FINDERS = {}


def finder(kind, gram_degree):
    if (kind, gram_degree) not in _FINDERS:
        _FINDERS[kind, gram_degree] = Finder(Model(kind, LAM1[kind], gram_degree))
    return _FINDERS[kind, gram_degree]


def attempt(job):
    kind, t, lo, hi = job
    two_ends = lo is not None and hi is not None
    cert, info = finder(kind, 2 if two_ends else 1).certify(t, lo, hi)
    return job, (None if cert is None else encode(cert, lo, hi)), info


def cover(kind, t, left, right, width, workers, min_width=Fr(1, 10 ** 5)):
    """Certificates for kappa <= left, for kappa >= right and for cells that fill [left, right]."""
    from multiprocessing import Pool
    n = max(1, -((left - right) // width))
    jobs = [(kind, t, None, left), (kind, t, right, None)]
    jobs += [(kind, t, left + (right - left) * i / n, left + (right - left) * (i + 1) / n) for i in range(n)]
    done, failed = [], []
    with Pool(workers) as pool:
        while jobs:
            nxt = []
            for job, cert, info in pool.imap_unordered(attempt, jobs):
                _, _, lo, hi = job
                if cert is not None:
                    done.append(cert)
                    continue
                print('no certificate', None if lo is None else float(lo), None if hi is None else float(hi), info, flush=True)
                if lo is not None and hi is not None and hi - lo > min_width:
                    mid = (lo + hi) / 2
                    nxt += [(kind, t, lo, mid), (kind, t, mid, hi)]
                else:
                    failed.append(job)
            jobs = nxt
            print('certified', len(done), 'pending', len(jobs), 'failed', len(failed), flush=True)
    return done, failed


if __name__ == '__main__':
    mode, kind, t = sys.argv[1], sys.argv[2], Fr(sys.argv[3])
    end = lambda s: None if s == 'none' else Fr(s)
    if mode == 'probe':
        job, cert, info = attempt((kind, t, end(sys.argv[4]), end(sys.argv[5])))
        print(kind, 't', float(t), 'cell', sys.argv[4], sys.argv[5], 'certified' if cert else 'NO', info, flush=True)
    else:
        left, right, width, out = Fr(sys.argv[4]), Fr(sys.argv[5]), Fr(sys.argv[6]), sys.argv[7]
        workers = int(sys.argv[8]) if len(sys.argv) > 8 else 4
        done, failed = cover(kind, t, left, right, width, workers)
        print(kind, 't', t, 'cells', len(done), 'failed', len(failed), flush=True)
        if not failed:
            with open(out, 'w') as f:
                json.dump({'lam1': str(LAM1[kind]), 't': str(t), 'cells': done}, f)
