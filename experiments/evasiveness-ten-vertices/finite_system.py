"""A complete search for the 0/1 solutions of a small system (standard library only).

The system has 0/1 variables and five kinds of conditions:

    implications   pairs (a, b): x_a <= x_b
    equalities     lists of (variable, coefficient): the weighted sum is 0
    congruences    pairs (list of (variable, coefficient), q): the weighted sum is 0 modulo q
    fixed          a dict variable -> value
    clauses        lists of (variable, value): at least one variable has the listed value

solve() returns one solution as a dict, or None when the full search finds none.
solutions() returns all of them.
"""


class System:
    def __init__(self, implications, equalities, congruences, fixed, clauses=()):
        self.equalities = [list(e) for e in equalities]
        self.congruences = [(list(e), q) for e, q in congruences]
        self.clauses = [list(c) for c in clauses]
        self.fixed = dict(fixed)
        self.variables = sorted({v for e in self.equalities for v, _ in e}
                                | {v for e, _ in self.congruences for v, _ in e}
                                | {v for c in self.clauses for v, _ in c}
                                | {v for pair in implications for v in pair}
                                | set(self.fixed))
        self.up = {v: [] for v in self.variables}      # a -> the b with x_a <= x_b
        self.down = {v: [] for v in self.variables}    # b -> the a with x_a <= x_b
        for a, b in implications:
            self.up[a].append(b)
            self.down[b].append(a)
        self.in_equalities = self._index(self.equalities)
        self.in_congruences = self._index([terms for terms, _ in self.congruences])
        self.in_clauses = self._index(self.clauses)

    def _index(self, rows):
        where = {v: [] for v in self.variables}
        for index, row in enumerate(rows):
            for v, _ in row:
                where[v].append(index)
        return where

    def _bounds(self, index, value_of, queue):
        """Queue what equality number index forces; False when it cannot hold any more."""
        low = high = 0
        for w, c in self.equalities[index]:
            if w in value_of:
                low += c * value_of[w]
                high += c * value_of[w]
            elif c > 0:
                high += c
            else:
                low += c
        if low > 0 or high < 0:
            return False
        for w, c in self.equalities[index]:
            if w in value_of:
                continue
            if c > 0:
                if low + c > 0:
                    queue.append((w, 0))
                elif high - c < 0:
                    queue.append((w, 1))
            else:
                if high + c < 0:
                    queue.append((w, 0))
                elif low - c > 0:
                    queue.append((w, 1))
        return True

    def _residues(self, index, value_of, queue):
        terms, q = self.congruences[index]
        free = [(w, c) for w, c in terms if w not in value_of]
        total = sum(c * value_of[w] for w, c in terms if w in value_of)
        if not free:
            return total % q == 0
        if len(free) == 1:
            w, c = free[0]
            fits = [value for value in (0, 1) if (total + c * value) % q == 0]
            if not fits:
                return False
            if len(fits) == 1:
                queue.append((w, fits[0]))
        return True

    def _clause(self, index, value_of, queue):
        free = []
        for w, value in self.clauses[index]:
            if w not in value_of:
                free.append((w, value))
            elif value_of[w] == value:
                return True
        if not free:
            return False
        if len(free) == 1:
            queue.append(free[0])
        return True

    def assign(self, value_of, trail, variable, value):
        """Set a variable and everything that follows; False on a contradiction."""
        queue = [(variable, value)]
        while queue:
            v, value = queue.pop()
            if v in value_of:
                if value_of[v] != value:
                    return False
                continue
            value_of[v] = value
            trail.append(v)
            for other in (self.up[v] if value else self.down[v]):
                queue.append((other, value))
            for index in self.in_equalities[v]:
                if not self._bounds(index, value_of, queue):
                    return False
            for index in self.in_congruences[v]:
                if not self._residues(index, value_of, queue):
                    return False
            for index in self.in_clauses[v]:
                if not self._clause(index, value_of, queue):
                    return False
        return True

    def _start(self):
        """The values that hold before any choice, as (value_of, trail), or None."""
        value_of, trail = {}, []
        for variable, value in self.fixed.items():
            if not self.assign(value_of, trail, variable, value):
                return None
        checks = ([(self._bounds, i) for i in range(len(self.equalities))]
                  + [(self._residues, i) for i in range(len(self.congruences))]
                  + [(self._clause, i) for i in range(len(self.clauses))])
        for check, index in checks:
            queue = []
            if not check(index, value_of, queue):
                return None
            for variable, value in queue:
                if not self.assign(value_of, trail, variable, value):
                    return None
        return value_of, trail

    def _next_variable(self, value_of):
        """A variable without a value, from the equality with the fewest of them."""
        best, fewest = None, None
        for equality in self.equalities:
            free = [w for w, _ in equality if w not in value_of]
            if free and (fewest is None or len(free) < fewest):
                best, fewest = free[0], len(free)
        if best is not None:
            return best
        for v in self.variables:
            if v not in value_of:
                return v
        return None

    def _search(self, value_of, trail, found, limit):
        variable = self._next_variable(value_of)
        if variable is None:
            found.append(dict(value_of))
            return
        for value in (1, 0):
            mark = len(trail)
            if self.assign(value_of, trail, variable, value):
                self._search(value_of, trail, found, limit)
            while len(trail) > mark:
                del value_of[trail.pop()]
            if len(found) >= limit:
                return

    def solutions(self, limit):
        """The first solutions of the search, at most limit of them."""
        found = []
        start = self._start()
        if start is not None and limit > 0:
            self._search(start[0], start[1], found, limit)
        return found

    def solve(self):
        found = self.solutions(1)
        return found[0] if found else None


def solve(implications, equalities, congruences, fixed, clauses=()):
    return System(implications, equalities, congruences, fixed, clauses).solve()


def solutions(implications, equalities, congruences, fixed, clauses=(), limit=1000000):
    """All solutions; an error when there are limit or more."""
    found = System(implications, equalities, congruences, fixed, clauses).solutions(limit)
    if len(found) >= limit:
        raise OverflowError("the system has at least as many solutions as the limit")
    return found
