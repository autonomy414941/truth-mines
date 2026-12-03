#!/usr/bin/env python3
"""Clean-room local-geometry verifier for signed contour motifs.

Setting: Blanca-Chen-Galvin-Randall-Tetali (arXiv:1611.01115), Section 3.
R is the component of (I'_O)^+ containing U_m, the contour gamma separates R
from the infinite component of Z^2 minus R, and each contour vertex is the
midpoint of an edge uv with u in R (even, vacant) and v outside R (odd,
exterior). A signed motif is an arc of gamma read counterclockwise (R on the
left): first step (1,1) in doubled coordinates, then per letter 0 = straight,
1 = right turn (concave), 2 = left turn (convex).

For each motif and each start midpoint (1,0) or (0,1) the verifier builds the
arc, checks tangent consistency and self-avoidance, and then asks whether
some assignment on a finite window around the arc satisfies a set of local
constraints that every real configuration satisfies. UNSAT for every
consistent start means the motif cannot occur on the outer contour of a large
R containing U_m.

Window variables (lattice coordinates, parity relative to the first u):
  O[e]  even e occupied                     (box + 2)
  U[z]  odd z unblocked (z in I'_O)         (box + 1)
  P[e]  even e in (I'_O)^+                  (box)
  R[v]  v in R                              (box)
  X[v]  v in the infinite component of Z^2 \\ R ("exterior")   (box)

Local constraints (all hold in every real configuration):
  U[z]  <-> no even neighbour occupied
  P[e]  <-> some odd neighbour unblocked;   plus(z) = U[z] for odd z
  R[v]  -> plus(v)
  R[w] & plus(v) & v~w -> R[v]       (R is a whole component of (I'_O)^+)
  X[v]  -> not R[v]
  X[w] & not R[v] & v~w -> X[v]      (exterior is a whole component of Z^2\\R)
  contour: R[u_k], X[q_k]; consecutive midpoints meeting at u force the
  opposite even corner s out of R (BCGRT case ii) and hence exterior;
  meeting at q puts the opposite odd corner t inside gamma, so not X[t].
Global constraints, added lazily as cuts (CEGAR):
  every R vertex is joined inside R to U_m, which for large m is not inside
  the window: an R vertex walled off from the window boundary by non-R
  vertices is impossible; likewise an exterior vertex walled off by R.
Optional planarity cut (--planar): outside the window, R pieces must be joined
to each other and exterior pieces to infinity without crossing, so the
cyclic boundary sequence may not alternate R_a, X, R_b, X' with R_a != R_b
unless R_a and R_b are already joined inside the window (see README).
"""

import argparse
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cdcl import Solver, rup_check  # noqa: E402

STARTS = ((1, 0), (0, 1))
NB4 = ((1, 0), (-1, 0), (0, 1), (0, -1))


def turn(d, ch):
    if ch == '0':
        return d
    if ch == '1':
        return (d[1], -d[0])      # clockwise / right / concave (CCW traversal)
    if ch == '2':
        return (-d[1], d[0])      # counterclockwise / left / convex
    raise ValueError("bad letter %r" % ch)


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def edge_ends(m):
    """Doubled-coordinate endpoints of the unit edge whose midpoint is m."""
    X, Y = m
    if X % 2 == 1 and Y % 2 == 0:
        return (X - 1, Y), (X + 1, Y)      # horizontal edge
    if X % 2 == 0 and Y % 2 == 1:
        return (X, Y - 1), (X, Y + 1)      # vertical edge
    raise ValueError("not an edge midpoint: %r" % (m,))


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


class Arc:
    """A signed word embedded from one start midpoint."""

    def __init__(self, word, start):
        self.word = word
        self.start = start
        self.status = 'ok'
        self.detail = ''
        self.steps = [(1, 1)]
        for ch in word:
            self.steps.append(turn(self.steps[-1], ch))
        self.mids = [start]
        for s in self.steps:
            self.mids.append(add(self.mids[-1], s))
        self.u, self.q = [], []
        for k, m in enumerate(self.mids):
            a, b = edge_ends(m)
            tang = []
            if k >= 1:
                tang.append(self.steps[k - 1])
            if k < len(self.steps):
                tang.append(self.steps[k])
            lefts = set()
            for d in tang:
                lefts.add(a if cross(d, sub(a, m)) > 0 else b)
            if len(lefts) != 1:
                self.status = 'tangent-mismatch'
                self.detail = 'midpoint %d' % k
                return
            lu = lefts.pop()
            rq = b if lu == a else a
            self.u.append((lu[0] // 2, lu[1] // 2))
            self.q.append((rq[0] // 2, rq[1] // 2))
        par = (self.u[0][0] + self.u[0][1]) % 2
        for k in range(len(self.mids)):
            if (self.u[k][0] + self.u[k][1]) % 2 != par or \
               (self.q[k][0] + self.q[k][1]) % 2 == par:
                self.status = 'parity-mismatch'
                self.detail = 'midpoint %d' % k
                return
        self.even_par = par
        self.meets = []     # (kind, k, corner): kind 'u' -> corner s; 'q' -> corner t
        for k in range(len(self.mids) - 1):
            if self.u[k] == self.u[k + 1]:
                s = sub(add(self.q[k], self.q[k + 1]), self.u[k])
                self.meets.append(('u', k, s))
            elif self.q[k] == self.q[k + 1]:
                t = sub(add(self.u[k], self.u[k + 1]), self.q[k])
                self.meets.append(('q', k, t))
            else:
                self.status = 'meet-mismatch'
                self.detail = 'step %d' % k
                return
        if len(set(self.mids)) != len(self.mids):
            seen = {}
            for k, m in enumerate(self.mids):
                if m in seen:
                    self.status = 'self-intersection'
                    self.detail = 'midpoints %d and %d coincide' % (seen[m], k)
                    return
                seen[m] = k

    def is_even(self, v):
        return (v[0] + v[1]) % 2 == self.even_par

    def points(self):
        pts = set(self.u) | set(self.q)
        for _, _, c in self.meets:
            pts.add(c)
        return pts


class Instance:
    """CNF encoding of the local constraints on a window around an arc."""

    def __init__(self, arc, margin=3, planar=False):
        self.arc = arc
        self.planar = planar
        pts = arc.points()
        xs = [p[0] for p in pts]
        ys = [p[1] for p in pts]
        self.x0, self.x1 = min(xs) - margin, max(xs) + margin
        self.y0, self.y1 = min(ys) - margin, max(ys) + margin
        self.solver = Solver()
        self.clauses = []           # input clauses, for export and ground-truth checks
        self.cut_log = []           # (kind, wall vertices, region vertices) per cut batch
        self.names = {}             # var id -> name
        self.R, self.X, self.U, self.O, self.P = {}, {}, {}, {}, {}
        self.box = [(x, y) for x in range(self.x0, self.x1 + 1)
                    for y in range(self.y0, self.y1 + 1)]
        self.boxset = set(self.box)
        self._build()

    # ---------------------------------------------------------------- helpers
    def inbox(self, v, grow=0):
        return (self.x0 - grow <= v[0] <= self.x1 + grow and
                self.y0 - grow <= v[1] <= self.y1 + grow)

    def on_boundary(self, v):
        return v[0] in (self.x0, self.x1) or v[1] in (self.y0, self.y1)

    def nbrs(self, v):
        return [(v[0] + dx, v[1] + dy) for dx, dy in NB4]

    def var(self, table, key, name):
        if key not in table:
            vid = self.solver.new_var()
            table[key] = vid
            self.names[vid] = '%s%s' % (name, key)
        return table[key]

    def clause(self, lits):
        self.clauses.append(list(lits))
        self.solver.add_clause(lits)

    def plus(self, v):
        return self.P[v] if self.arc.is_even(v) else self.U[v]

    # --------------------------------------------------------------- encoding
    def _build(self):
        arc = self.arc
        for x in range(self.x0 - 2, self.x1 + 3):
            for y in range(self.y0 - 2, self.y1 + 3):
                v = (x, y)
                if arc.is_even(v):
                    self.var(self.O, v, 'O')
        for x in range(self.x0 - 1, self.x1 + 2):
            for y in range(self.y0 - 1, self.y1 + 2):
                v = (x, y)
                if not arc.is_even(v):
                    self.var(self.U, v, 'U')
        for v in self.box:
            if arc.is_even(v):
                self.var(self.P, v, 'P')
            self.var(self.R, v, 'R')
            self.var(self.X, v, 'X')
        # unblocked odd <-> all even neighbours vacant
        for z, uz in self.U.items():
            os_ = [self.O[n] for n in self.nbrs(z)]
            for o in os_:
                self.clause([-uz, -o])
            self.clause([uz] + os_)
        # even in (I'_O)^+ <-> some odd neighbour unblocked
        for e, pe in self.P.items():
            us = [self.U[n] for n in self.nbrs(e)]
            self.clause([-pe] + us)
            for u in us:
                self.clause([pe, -u])
        for v in self.box:
            self.clause([-self.R[v], self.plus(v)])
            self.clause([-self.X[v], -self.R[v]])
            for w in self.nbrs(v):
                if w in self.boxset:
                    self.clause([-self.R[w], -self.plus(v), self.R[v]])
                    self.clause([-self.X[w], self.R[v], self.X[v]])
            if not self.on_boundary(v):
                self.clause([-self.R[v]] + [self.R[w] for w in self.nbrs(v)])
                self.clause([-self.X[v]] + [self.X[w] for w in self.nbrs(v)])
        # contour
        for k in range(len(arc.mids)):
            self.clause([self.R[arc.u[k]]])
            self.clause([self.X[arc.q[k]]])
        for kind, _, c in arc.meets:
            if kind == 'u':
                self.clause([-self.R[c]])
                self.clause([self.X[c]])
            else:
                self.clause([-self.X[c]])

    # ------------------------------------------------------------- model use
    def status_map(self):
        s = self.solver
        st = {}
        for v in self.box:
            if s.model_value(self.R[v]):
                st[v] = 'R'
            elif s.model_value(self.X[v]):
                st[v] = 'X'
            else:
                st[v] = 'H'
        occ = {v for v, o in self.O.items() if s.model_value(o)}
        return st, occ

    def _components(self, st, label):
        comp = {}
        comps = []
        for v in self.box:
            if st[v] != label or v in comp:
                continue
            cid = len(comps)
            stack = [v]
            comp[v] = cid
            members = []
            while stack:
                a = stack.pop()
                members.append(a)
                for b in self.nbrs(a):
                    if b in self.boxset and b not in comp and st[b] == label:
                        comp[b] = cid
                        stack.append(b)
            comps.append(members)
        return comp, comps

    def _wall_for(self, members, st, label):
        """Neighbours of a component that face the window boundary side."""
        mem = set(members)
        wall = set()
        for a in members:
            for b in self.nbrs(a):
                if b in self.boxset and b not in mem:
                    wall.add(b)
        outer = set()
        stack = [v for v in self.box if self.on_boundary(v) and v not in wall
                 and v not in mem]
        outer.update(stack)
        while stack:
            a = stack.pop()
            for b in self.nbrs(a):
                if b in self.boxset and b not in outer and b not in wall:
                    outer.add(b)
                    stack.append(b)
        wall2 = {w for w in wall if self.on_boundary(w) or
                 any(n in outer for n in self.nbrs(w))}
        return sorted(wall2)

    def connectivity_cuts(self, st):
        cuts = []
        for label in ('R', 'X'):
            comp, comps = self._components(st, label)
            for members in comps:
                if any(self.on_boundary(v) for v in members):
                    continue
                wall = self._wall_for(members, st, label)
                if label == 'R':
                    lits_wall = [self.R[w] for w in wall]
                    for s in members:
                        cuts.append([-self.R[s]] + lits_wall)
                else:
                    lits_wall = [-self.R[w] for w in wall]
                    for s in members:
                        cuts.append([-self.X[s]] + lits_wall)
                self.cut_log.append((label, wall, sorted(members)))
        return cuts

    def boundary_cycle(self):
        x0, x1, y0, y1 = self.x0, self.x1, self.y0, self.y1
        cyc = [(x, y0) for x in range(x0, x1 + 1)]
        cyc += [(x1, y) for y in range(y0 + 1, y1 + 1)]
        cyc += [(x, y1) for x in range(x1 - 1, x0 - 1, -1)]
        cyc += [(x0, y) for y in range(y1 - 1, y0, -1)]
        return cyc

    def planarity_cuts(self, st):
        """If the cyclic boundary order reads R_a .. X .. R_b .. X' with R_a,
        R_b distinct window components, joining R_a to R_b outside the window
        must cross every exterior route from X to X' (both reach infinity).
        Cut: some vertex of this window-local picture must change status. The
        clause lists, for the four witnessing components, that one of their
        member vertices is not of the witnessed status, or one wall vertex
        separating R_a from R_b inside the window changes."""
        rc, rcomps = self._components(st, 'R')
        xc, xcomps = self._components(st, 'X')
        seq = []
        for v in self.boundary_cycle():
            if st[v] == 'R':
                tag = ('R', rc[v])
            elif st[v] == 'X':
                tag = ('X', xc[v])
            else:
                continue
            if not seq or seq[-1][0] != tag:
                seq.append((tag, v))
        if len(seq) > 1 and seq[0][0] == seq[-1][0]:
            seq.pop()
        rtags = [i for i, (t, _) in enumerate(seq) if t[0] == 'R']
        n = len(seq)
        for ia in range(len(rtags)):
            for ib in range(ia + 1, len(rtags)):
                a, b = rtags[ia], rtags[ib]
                if seq[a][0] == seq[b][0]:
                    continue
                between = [seq[i][0] for i in range(a + 1, b) if seq[i][0][0] == 'X']
                outside = [seq[i % n][0] for i in range(b + 1, a + n) if seq[i % n][0][0] == 'X']
                if between and outside:
                    va, vb = seq[a][1], seq[b][1]
                    vx, vy = None, None
                    for i in range(a + 1, b):
                        if seq[i][0][0] == 'X':
                            vx = seq[i][1]
                            break
                    for i in range(b + 1, a + n):
                        if seq[i % n][0][0] == 'X':
                            vy = seq[i % n][1]
                            break
                    return self._planar_clause(st, va, vb, vx, vy)
        return []

    def _planar_clause(self, st, va, vb, vx, vy):
        # Generalise: the witnessing boundary vertices keep their statuses and
        # va, vb stay separated inside the window by non-R vertices.
        # Wall = non-R vertices separating va's R-component from vb's.
        rc, rcomps = self._components(st, 'R')
        mem_a = rcomps[rc[va]]
        wall = self._separator(mem_a, vb, st)
        lits = [-self.R[va], -self.R[vb], -self.X[vx], -self.X[vy]]
        lits += [self.R[w] for w in wall]
        self.cut_log.append(('P', wall, [va, vb, vx, vy]))
        return [lits]

    def _separator(self, members, target, st):
        """Non-R vertices adjacent to the R-reachable region of `members`
        (everything reachable through R vertices); these separate it from
        target inside the window."""
        mem = set(members)
        wall = set()
        for a in mem:
            for b in self.nbrs(a):
                if b in self.boxset and b not in mem:
                    wall.add(b)
        return sorted(wall)

    # ------------------------------------------------------------------ solve
    def run(self, max_conflicts=400000, max_rounds=2000):
        rounds = 0
        while True:
            r = self.solver.solve(max_conflicts)
            if r is False:
                return 'UNSAT', rounds
            if r is None:
                return 'UNKNOWN', rounds
            st, occ = self.status_map()
            cuts = self.connectivity_cuts(st)
            if not cuts and self.planar:
                cuts = self.planarity_cuts(st)
            if not cuts:
                self.witness = (st, occ)
                return 'SAT', rounds
            for c in cuts:
                self.clause(c)
            rounds += 1
            if rounds >= max_rounds:
                return 'UNKNOWN', rounds

    def render(self):
        st, occ = self.witness
        arc = self.arc
        us, qs = set(arc.u), set(arc.q)
        lines = []
        for y in range(self.y1, self.y0 - 1, -1):
            row = []
            for x in range(self.x0, self.x1 + 1):
                v = (x, y)
                c = {'R': 'R', 'X': '.', 'H': 'h'}[st[v]]
                if v in occ:
                    c = '*'
                if v in us:
                    c = 'u'
                elif v in qs:
                    c = 'q' if v not in occ else 'Q'
                row.append(c)
            lines.append(' '.join(row))
        return '\n'.join(lines)

    def write_cert(self, path):
        """DIMACS CNF (all input clauses incl. cuts) plus DRUP proof."""
        with open(path + '.cnf', 'w') as f:
            f.write('c word %s start %s\n' % (self.arc.word, self.arc.start))
            f.write('c window x[%d,%d] y[%d,%d]\n' % (self.x0, self.x1, self.y0, self.y1))
            for vid in sorted(self.names):
                f.write('c var %d %s\n' % (vid, self.names[vid]))
            for kind, wall, region in self.cut_log:
                f.write('c cut %s wall %s region %s\n' % (
                    kind, ';'.join('%d,%d' % w for w in wall),
                    ';'.join('%d,%d' % r for r in region)))
            f.write('p cnf %d %d\n' % (self.solver.nv, len(self.clauses)))
            for c in self.clauses:
                f.write(' '.join(map(str, c)) + ' 0\n')
        with open(path + '.drup', 'w') as f:
            for c in self.solver.proof:
                f.write(' '.join(map(str, c)) + ' 0\n')


def verify_word(word, margin=3, escalate=(), planar=False, max_conflicts=400000,
                want_witness=False, certdir=None):
    """Return dict with overall verdict and per-start details.

    verdict: IMPOSSIBLE  every tangent-consistent start is refuted
             POSSIBLE    some start has a locally consistent window assignment
             INVALID     no start is tangent-consistent (orientation rule broken)
             UNKNOWN     solver budget exhausted
    """
    per = []
    for start in STARTS:
        arc = Arc(word, start)
        rec = {'start': start, 'status': arc.status, 'detail': arc.detail}
        if arc.status in ('tangent-mismatch', 'parity-mismatch', 'meet-mismatch'):
            rec['result'] = 'skip'
        elif arc.status == 'self-intersection':
            rec['result'] = 'UNSAT'
            rec['reason'] = 'self-intersection'
        else:
            res = None
            for mg in (margin,) + tuple(escalate):
                t0 = time.time()
                inst = Instance(arc, mg, planar=planar)
                res, rounds = inst.run(max_conflicts)
                rec.update(result=res, margin=mg, rounds=rounds,
                           conflicts=inst.solver.conflicts,
                           seconds=round(time.time() - t0, 3))
                if res == 'UNSAT':
                    rec['reason'] = 'sat-refuted'
                    if certdir:
                        name = '%s_%d%d_m%d' % (word, start[0], start[1], mg)
                        inst.write_cert(os.path.join(certdir, name))
                    break
            if res == 'SAT' and want_witness:
                rec['witness'] = inst.render()
        per.append(rec)
    results = [r['result'] for r in per if r['result'] != 'skip']
    if not results:
        verdict = 'INVALID'
    elif all(r == 'UNSAT' for r in results):
        verdict = 'IMPOSSIBLE'
    elif any(r == 'SAT' for r in results):
        verdict = 'POSSIBLE'
    else:
        verdict = 'UNKNOWN'
    return {'word': word, 'verdict': verdict, 'starts': per}


def _job(args):
    word, opts = args
    return verify_word(word, **opts)


def read_words(path):
    out = []
    with open(path) as f:
        for line in f:
            w = line.strip()
            if w and not w.startswith('#'):
                out.append(w)
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--table', help='file with one signed word per line')
    ap.add_argument('--words', help='comma-separated signed words')
    ap.add_argument('--margin', type=int, default=3)
    ap.add_argument('--escalate', default='',
                    help='comma-separated larger margins tried when not refuted')
    ap.add_argument('--planar', action='store_true',
                    help='add boundary-alternation planarity cuts')
    ap.add_argument('--max-conflicts', type=int, default=400000)
    ap.add_argument('--jobs', type=int, default=1)
    ap.add_argument('--limit', type=int, default=0, help='only first N words')
    ap.add_argument('--out', help='TSV output path')
    ap.add_argument('--show', action='store_true', help='print witness maps')
    ap.add_argument('--certdir', help='write CNF+DRUP certificates here')
    a = ap.parse_args(argv)
    words = []
    if a.table:
        words += read_words(a.table)
    if a.words:
        words += [w for w in a.words.split(',') if w]
    if a.limit:
        words = words[:a.limit]
    if a.certdir:
        os.makedirs(a.certdir, exist_ok=True)
    opts = dict(margin=a.margin,
                escalate=tuple(int(x) for x in a.escalate.split(',') if x),
                planar=a.planar, max_conflicts=a.max_conflicts,
                want_witness=a.show, certdir=a.certdir)
    jobs = [(w, opts) for w in words]
    if a.jobs > 1:
        import multiprocessing as mp
        with mp.Pool(a.jobs) as pool:
            results = pool.map(_job, jobs, chunksize=1)
    else:
        results = [_job(j) for j in jobs]
    counts = {}
    out = open(a.out, 'w') if a.out else None
    if out:
        out.write('word\tverdict\tstart\tstatus\tresult\treason\tmargin\trounds\tconflicts\tseconds\n')
    for r in results:
        counts[r['verdict']] = counts.get(r['verdict'], 0) + 1
        for s in r['starts']:
            line = '\t'.join(str(x) for x in (
                r['word'], r['verdict'], '%d,%d' % s['start'], s['status'],
                s.get('result', ''), s.get('reason', ''), s.get('margin', ''),
                s.get('rounds', ''), s.get('conflicts', ''), s.get('seconds', '')))
            if out:
                out.write(line + '\n')
            else:
                print(line)
            if a.show and 'witness' in s:
                print(s['witness'])
                print()
    if out:
        out.close()
    print('summary', ' '.join('%s=%d' % kv for kv in sorted(counts.items())),
          file=sys.stderr)
    return 0 if counts.get('POSSIBLE', 0) + counts.get('UNKNOWN', 0) == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
