"""Small self-contained CDCL SAT solver.

Watched literals, 1-UIP clause learning, VSIDS-style activities with a lazy
heap, Luby restarts and phase saving. Pure Python, no dependencies. It is sized
for the few-thousand-variable instances produced by hsgeom.py.

Every learned clause is appended to `self.proof` (DRUP: each entry is a
reverse-unit-propagation consequence of the clauses present when it was
learned). Clauses added later by the caller only make the formula stronger,
so the whole learned list stays a valid DRUP derivation for the final clause
set. A refutation ends with the empty clause.
"""

import heapq


def _luby(x):
    # 0-based Luby sequence 1,1,2,1,1,2,4,... (MiniSat formulation)
    size, seq = 1, 0
    while size < x + 1:
        seq += 1
        size = 2 * size + 1
    while size - 1 != x:
        size = (size - 1) >> 1
        seq -= 1
        x = x % size
    return 1 << seq


def _wi(lit):
    return 2 * lit if lit > 0 else -2 * lit + 1


class Solver:
    def __init__(self):
        self.nv = 0
        self.clauses = []
        self.watches = [[], []]
        self.val = [0]
        self.level = [0]
        self.reason = [-1]
        self.act = [0.0]
        self.phase = [False]
        self.seen = [False]
        self.trail = []
        self.lim = []
        self.qhead = 0
        self.inc = 1.0
        self.heap = []
        self.ok = True
        self.conflicts = 0
        self.proof = []
        self.n_input = 0

    # ----------------------------------------------------------------- setup
    def new_var(self):
        self.nv += 1
        self.val.append(0)
        self.level.append(0)
        self.reason.append(-1)
        self.act.append(0.0)
        self.phase.append(False)
        self.seen.append(False)
        self.watches.append([])
        self.watches.append([])
        heapq.heappush(self.heap, (0.0, self.nv))
        return self.nv

    def value(self, lit):
        v = self.val[lit] if lit > 0 else -self.val[-lit]
        return v

    def add_clause(self, lits):
        """Add an input clause (backtracks to level 0 first)."""
        self.n_input += 1
        if not self.ok:
            return False
        self.cancel_until(0)
        seen = set()
        out = []
        for l in lits:
            if -l in seen:
                return True
            if l in seen:
                continue
            v = self.value(l)
            if v == 1:
                return True
            if v == -1:
                continue
            seen.add(l)
            out.append(l)
        if not out:
            self.ok = False
            self.proof.append([])
            return False
        if len(out) == 1:
            self._enqueue(out[0], -1)
            if self.propagate() != -1:
                self.ok = False
                self.proof.append([])
                return False
            return True
        ci = len(self.clauses)
        self.clauses.append(out)
        self.watches[_wi(out[0])].append(ci)
        self.watches[_wi(out[1])].append(ci)
        return True

    # ------------------------------------------------------------ internals
    def _enqueue(self, lit, r):
        v = lit if lit > 0 else -lit
        self.val[v] = 1 if lit > 0 else -1
        self.level[v] = len(self.lim)
        self.reason[v] = r
        self.trail.append(lit)

    def propagate(self):
        clauses = self.clauses
        watches = self.watches
        val = self.val
        trail = self.trail
        while self.qhead < len(trail):
            p = trail[self.qhead]
            self.qhead += 1
            fl = -p
            wi = _wi(fl)
            ws = watches[wi]
            keep = []
            i = 0
            n = len(ws)
            while i < n:
                ci = ws[i]
                i += 1
                c = clauses[ci]
                if c[0] == fl:
                    c[0] = c[1]
                    c[1] = fl
                first = c[0]
                fv = val[first] if first > 0 else -val[-first]
                if fv == 1:
                    keep.append(ci)
                    continue
                moved = False
                for k in range(2, len(c)):
                    lk = c[k]
                    vk = val[lk] if lk > 0 else -val[-lk]
                    if vk != -1:
                        c[1] = lk
                        c[k] = fl
                        watches[_wi(lk)].append(ci)
                        moved = True
                        break
                if moved:
                    continue
                keep.append(ci)
                if fv == -1:
                    keep.extend(ws[i:])
                    watches[wi] = keep
                    self.qhead = len(trail)
                    return ci
                self._enqueue(first, ci)
            watches[wi] = keep
        return -1

    def _bump(self, v):
        self.act[v] += self.inc
        if self.act[v] > 1e100:
            for k in range(1, self.nv + 1):
                self.act[k] *= 1e-100
            self.inc *= 1e-100
            self.heap = [(-self.act[k], k) for k in range(1, self.nv + 1)
                         if self.val[k] == 0]
            heapq.heapify(self.heap)
        elif self.val[v] == 0:
            heapq.heappush(self.heap, (-self.act[v], v))

    def _analyze(self, confl):
        learnt = [0]
        seen = self.seen
        level = self.level
        cur = len(self.lim)
        counter = 0
        p = 0
        it = len(self.trail) - 1
        c = self.clauses[confl]
        while True:
            for q in c:
                if q == p:
                    continue
                v = q if q > 0 else -q
                if not seen[v] and level[v] > 0:
                    seen[v] = True
                    self._bump(v)
                    if level[v] >= cur:
                        counter += 1
                    else:
                        learnt.append(q)
            while not seen[abs(self.trail[it])]:
                it -= 1
            p = self.trail[it]
            it -= 1
            v = abs(p)
            seen[v] = False
            counter -= 1
            if counter == 0:
                break
            c = self.clauses[self.reason[v]]
        learnt[0] = -p
        for q in learnt[1:]:
            seen[abs(q)] = False
        if len(learnt) == 1:
            bt = 0
        else:
            mi = 1
            for k in range(2, len(learnt)):
                if level[abs(learnt[k])] > level[abs(learnt[mi])]:
                    mi = k
            learnt[1], learnt[mi] = learnt[mi], learnt[1]
            bt = level[abs(learnt[1])]
        return learnt, bt

    def cancel_until(self, lvl):
        if len(self.lim) <= lvl:
            return
        stop = self.lim[lvl]
        for k in range(len(self.trail) - 1, stop - 1, -1):
            lit = self.trail[k]
            v = abs(lit)
            self.phase[v] = lit > 0
            self.val[v] = 0
            self.reason[v] = -1
            heapq.heappush(self.heap, (-self.act[v], v))
        del self.trail[stop:]
        del self.lim[lvl:]
        self.qhead = len(self.trail)

    def _pick(self):
        heap = self.heap
        while heap:
            _, v = heapq.heappop(heap)
            if self.val[v] == 0:
                return v
        for v in range(1, self.nv + 1):
            if self.val[v] == 0:
                return v
        return 0

    def _search(self, limit):
        nconf = 0
        while True:
            confl = self.propagate()
            if confl != -1:
                self.conflicts += 1
                nconf += 1
                if not self.lim:
                    self.ok = False
                    self.proof.append([])
                    return False
                learnt, bt = self._analyze(confl)
                self.proof.append(list(learnt))
                self.cancel_until(bt)
                if len(learnt) == 1:
                    self._enqueue(learnt[0], -1)
                else:
                    ci = len(self.clauses)
                    self.clauses.append(learnt)
                    self.watches[_wi(learnt[0])].append(ci)
                    self.watches[_wi(learnt[1])].append(ci)
                    self._enqueue(learnt[0], ci)
                self.inc /= 0.95
            else:
                if nconf >= limit:
                    self.cancel_until(0)
                    return None
                if len(self.heap) > 20 * (self.nv + 10):
                    self.heap = [(-self.act[k], k) for k in range(1, self.nv + 1)
                                 if self.val[k] == 0]
                    heapq.heapify(self.heap)
                v = self._pick()
                if v == 0:
                    return True
                self.lim.append(len(self.trail))
                self._enqueue(v if self.phase[v] else -v, -1)

    def solve(self, max_conflicts=None):
        """Return True (model in self.model()), False (UNSAT) or None (budget)."""
        if not self.ok:
            return False
        self.cancel_until(0)
        if self.propagate() != -1:
            self.ok = False
            self.proof.append([])
            return False
        r_i = 0
        start = self.conflicts
        while True:
            r = self._search(_luby(r_i) * 100)
            r_i += 1
            if r is not None:
                return r
            if max_conflicts is not None and self.conflicts - start > max_conflicts:
                return None

    def model_value(self, v):
        return self.val[v] == 1


def rup_check(input_clauses, proof):
    """Independent (slow, simple) DRUP checker: every proof clause must follow
    by unit propagation from the input clauses plus earlier proof clauses, and
    the proof must end with the empty clause. Returns (ok, message)."""
    db = [list(c) for c in input_clauses]

    def propagates_to_conflict(assign_lits):
        assign = {}
        for l in assign_lits:
            if assign.get(-l):
                return True
            assign[l] = True
        changed = True
        while changed:
            changed = False
            for c in db:
                unassigned = None
                n_un = 0
                sat = False
                for l in c:
                    if assign.get(l):
                        sat = True
                        break
                    if not assign.get(-l):
                        n_un += 1
                        unassigned = l
                        if n_un > 1:
                            break
                if sat:
                    continue
                if n_un == 0:
                    return True
                if n_un == 1:
                    assign[unassigned] = True
                    changed = True
        return False

    if not proof or proof[-1] != []:
        return False, "proof does not end with the empty clause"
    for k, c in enumerate(proof):
        if not propagates_to_conflict([-l for l in c]):
            return False, "proof clause %d is not RUP: %r" % (k, c)
        db.append(list(c))
    return True, "ok (%d proof clauses)" % len(proof)
