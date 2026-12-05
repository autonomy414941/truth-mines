"""Check that no triangulation of the non-orientable surface of genus 7 (N7) with 10 vertices has a polyhedral
realization in R^3. Python standard library only.

Usage: python3 -E -B -O verify.py [--skip-refutations]

1. Enumerate, from scratch, every 10-vertex triangulation of a closed surface with Euler characteristic -5, up to
   isomorphism, and check that there are exactly 14 classes, all non-orientable (so all are triangulations of N7).
2. Check that these 14 classes are the 14 entries of Lutz's list in sources/ (pinned by SHA-256; agreement only,
   the proof does not use the list).
3. For each class, rebuild the CNF of `immersion_cnf` and check the LRAT refutation stored in
   certificates/ten-vertex-refutations.lrat.xz. The CNF has a model whenever the triangulation has a polyhedral
   immersion (README.md, "Why the refutations prove the theorem"), so no class has one.

Exit status 0 means every check passed. With --skip-refutations step 3 is left out and a run without failures ends
with exit status 2, as it does not prove the theorem.
"""
import hashlib
import itertools
import lzma
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REFUTATIONS = os.path.join(HERE, "certificates", "ten-vertex-refutations.lrat.xz")
LUTZ = os.path.join(HERE, "sources", "manifolds_lex_d2_n10_o0_g7.txt")
LUTZ_SHA256 = "7909b5f913bb96873adb18f0357ab39b8f29f68ab9bd545d03c3b405043f2205"
CLASS_COUNT = 14


# ---------------------------------------------------------------------------------------------------------------
# Triangulated surfaces. A triangulation is a sorted tuple of sorted vertex triples on the vertices 0..n-1.

def edge_triangles(triangles):
    out = {}
    for t in triangles:
        for e in itertools.combinations(t, 2):
            out.setdefault(e, []).append(t)
    return out


def vertex_count(triangles):
    return 1 + max(max(t) for t in triangles)


def surface_problem(triangles):
    """None if the triangles form a connected closed surface on all vertices 0..n-1, else a reason."""
    n = vertex_count(triangles)
    if len(set(triangles)) != len(triangles) or any(len(set(t)) != 3 or list(t) != sorted(t) for t in triangles):
        return "triangles must be distinct sorted triples of distinct vertices"
    if {v for t in triangles for v in t} != set(range(n)):
        return "some vertex lies in no triangle"
    et = edge_triangles(triangles)
    if any(len(ts) != 2 for ts in et.values()):
        return "an edge does not lie in exactly two triangles"
    for v in range(n):
        link = {}
        for t in triangles:
            if v in t:
                a, b = (x for x in t if x != v)
                link.setdefault(a, []).append(b)
                link.setdefault(b, []).append(a)
        start = next(iter(link))
        previous, current, length = None, start, 0
        while True:
            nxt = link[current][0] if link[current][0] != previous else link[current][1]
            previous, current, length = current, nxt, length + 1
            if current == start:
                break
        if length != len(link):
            return f"the link of vertex {v} is not a single cycle"
    seen, stack = {0}, [0]
    while stack:
        v = stack.pop()
        for (a, b) in et:
            for x, y in ((a, b), (b, a)):
                if x == v and y not in seen:
                    seen.add(y)
                    stack.append(y)
    if len(seen) != n:
        return "the surface is not connected"
    return None


def euler_characteristic(triangles):
    return vertex_count(triangles) - len(edge_triangles(triangles)) + len(triangles)


def is_orientable(triangles):
    """True if the triangles can be oriented so that every edge is traversed once in each direction."""
    et = edge_triangles(triangles)
    oriented = {triangles[0]: triangles[0]}
    stack = [triangles[0]]
    while stack:
        current = stack.pop()
        a, b, c = oriented[current]
        for x, y in ((a, b), (b, c), (c, a)):
            for t in et[tuple(sorted((x, y)))]:
                if t == current:
                    continue
                z = next(w for w in t if w not in (x, y))
                want = (y, x, z)
                if t not in oriented:
                    oriented[t] = want
                    stack.append(t)
                else:
                    p, q, r = oriented[t]
                    if (y, x) not in ((p, q), (q, r), (r, p)):
                        return False
    return True


def canonical_form(triangles):
    """Lexicographically least relabeling reached from a flag (an ordered triangle) by a fixed labeling rule.

    The rule labels the flag 0, 1, 2 and then, while a vertex is unlabeled, takes the least labeled edge {i, j}
    that lies in a fully labeled triangle and in a triangle with an unlabeled vertex z, and labels z next. The rule
    uses only the labels and the incidences, so isomorphic triangulations get the same form."""
    et = edge_triangles(triangles)
    n = vertex_count(triangles)
    best = None
    for t in triangles:
        for flag in itertools.permutations(t):
            label = {v: i for i, v in enumerate(flag)}
            while len(label) < n:
                choice = None
                for e, ts in et.items():
                    if e[0] in label and e[1] in label:
                        full = [s for s in ts if all(v in label for v in s)]
                        open_ = [s for s in ts if not all(v in label for v in s)]
                        if full and open_:
                            key = tuple(sorted((label[e[0]], label[e[1]])))
                            z = next(v for v in open_[0] if v not in label)
                            if choice is None or key < choice[0]:
                                choice = (key, z)
                label[choice[1]] = len(label)
            form = tuple(sorted(tuple(sorted(label[v] for v in s)) for s in triangles))
            if best is None or form < best:
                best = form
    return best


STAR_OF_ZERO = tuple(sorted((0, i, i % 9 + 1) if i < 9 else (0, 1, 9) for i in range(1, 10)))


def closed_surfaces_on_graph(n, missing, fixed=()):
    """All triangle sets on vertices 0..n-1 that contain `fixed`, in which every edge of K_n minus `missing` lies in
    exactly two triangles, every triangle uses only those edges, and every vertex link is a single cycle."""
    missing = {tuple(sorted(e)) for e in missing}
    edges = [e for e in itertools.combinations(range(n), 2) if e not in missing]
    edge_set = set(edges)
    tris = [t for t in itertools.combinations(range(n), 3) if all(e in edge_set for e in itertools.combinations(t, 2))]
    by_edge = {e: [t for t in tris if e[0] in t and e[1] in t] for e in edges}
    degree = {v: sum(1 for e in edges if v in e) for v in range(n)}
    count = {e: 0 for e in edges}
    link = {v: {} for v in range(n)}  # link[u][x] = neighbours of x in the partial link of u
    chosen, banned = set(), set()

    def path_end(u, x):
        previous, current, size = None, x, 1
        while True:
            nxt = [y for y in link[u].get(current, ()) if y != previous]
            if not nxt:
                return current, size
            previous, current, size = current, nxt[0], size + 1

    def fits(t):
        if t in chosen or t in banned:
            return False
        if any(count[e] == 2 for e in itertools.combinations(t, 2)):
            return False
        for u in t:
            x, y = (w for w in t if w != u)
            if link[u].get(x) and link[u].get(y):
                end, size = path_end(u, x)
                if end == y and size < degree[u]:
                    return False
        return True

    def toggle(t, add):
        step = 1 if add else -1
        for e in itertools.combinations(t, 2):
            count[e] += step
        for u in t:
            x, y = (w for w in t if w != u)
            if add:
                link[u].setdefault(x, []).append(y)
                link[u].setdefault(y, []).append(x)
            else:
                link[u][x].remove(y)
                link[u][y].remove(x)
        if add:
            chosen.add(t)
        else:
            chosen.discard(t)

    def search():
        best = None
        for e in edges:
            if count[e] < 2:
                options = [t for t in by_edge[e] if fits(t)]
                if best is None or len(options) < len(best):
                    best = options
                    if not options:
                        return
        if best is None:
            yield tuple(sorted(chosen))
            return
        newly_banned = []
        for t in best:
            toggle(t, True)
            yield from search()
            toggle(t, False)
            banned.add(t)
            newly_banned.append(t)
        for t in newly_banned:
            banned.discard(t)

    for t in fixed:
        if not fits(t):
            return
        toggle(t, True)
    yield from search()


def relabel(triangles, m):
    return tuple(sorted(tuple(sorted(m[v] for v in t)) for t in triangles))


def ten_vertex_classes():
    """One representative (in canonical form) of each isomorphism class of 10-vertex triangulations of closed
    surfaces with Euler characteristic -5.

    Such a triangulation has 3(10 + 5) = 45 = C(10, 2) edges, so its graph is K10 and every vertex link is a 9-cycle
    through the other nine vertices. Relabeling makes the link of 0 the cycle 1, 2, ..., 9, so every class has a
    member that contains the star STAR_OF_ZERO, and the search below lists all such members. The dihedral
    relabelings of 1..9 that keep that cycle map members to members; the canonical form is computed once per orbit
    of them."""
    rotations = []
    for r in range(9):
        for sign in (1, -1):
            m = {0: 0}
            m.update({i: (sign * (i - 1) + r) % 9 + 1 for i in range(1, 10)})
            rotations.append(m)
    classes = set()
    seen = set()
    for triangles in closed_surfaces_on_graph(10, (), STAR_OF_ZERO):
        if triangles in seen:
            continue
        seen.update(relabel(triangles, m) for m in rotations)
        classes.add(canonical_form(triangles))
    return classes


def parse_lutz(text):
    out = []
    for block in text.split("manifold_lex_")[1:]:
        body = block.split("=", 1)[1]
        numbers = [int(x) for x in body.replace("[", " ").replace("]", " ").replace(",", " ").split()]
        out.append(tuple(sorted(tuple(sorted(x - 1 for x in numbers[i:i + 3])) for i in range(0, len(numbers), 3))))
    return out


# ---------------------------------------------------------------------------------------------------------------
# Chirotope CNF. Variable k + 1 is the sign of the k-th 4-subset of range(n) in itertools.combinations order:
# true means det[(1, psi(a)); (1, psi(b)); (1, psi(c)); (1, psi(d))] > 0 for the sorted subset (a, b, c, d).

class Signs:
    def __init__(self, n):
        self.var = {q: k + 1 for k, q in enumerate(itertools.combinations(range(n), 4))}

    def literal(self, q):
        """Literal that is true when chi(q) = +, for four distinct points in any order."""
        sign = 1
        for i, j in itertools.combinations(range(4), 2):
            if q[i] > q[j]:
                sign = -sign
        return sign * self.var[tuple(sorted(q))]

    def forbid_circuit(self, five, pattern):
        """Clause excluding the circuit signs pattern[i] on the sorted 5-set `five`. The circuit sign of the i-th
        point is (-1)^i chi(five without its i-th point)."""
        return [-((-1) ** i) * pattern[i] * self.var[five[:i] + five[i + 1:]] for i in range(5)]


def immersion_cnf(triangles):
    """Clauses that the signs chi of every general-position polyhedral immersion satisfy, up to a mirror image."""
    n = vertex_count(triangles)
    s = Signs(n)
    clauses = [[s.var[(0, 1, 2, 3)]]]
    for e, f in itertools.combinations(range(n), 2):
        rest = [x for x in range(n) if x not in (e, f)]
        for a, b, c, d in itertools.combinations(rest, 4):
            terms = (((e, f, a, b), (e, f, c, d), 1), ((e, f, a, c), (e, f, b, d), -1), ((e, f, a, d), (e, f, b, c), 1))
            lits = [s.literal(q) for p, r, _ in terms for q in (p, r)]
            for values in itertools.product((1, -1), repeat=6):
                products = {values[2 * i] * values[2 * i + 1] * terms[i][2] for i in range(3)}
                if len(products) == 1:
                    clauses.append([lit if v < 0 else -lit for lit, v in zip(lits, values)])
    for five in itertools.combinations(range(n), 5):
        for sign in (1, -1):
            clauses.append(s.forbid_circuit(five, [sign] * 5))
    seen = set()
    for v in range(n):
        star = sorted(tuple(x for x in t if x != v) for t in triangles if v in t)
        for (a, b), (c, d) in itertools.combinations(star, 2):
            if {a, b} & {c, d}:
                continue
            five = tuple(sorted((v, a, b, c, d)))
            for edge in ((a, b), (c, d)):
                key = (five, edge)
                if key in seen:
                    continue
                seen.add(key)
                for sign in (1, -1):
                    clauses.append(s.forbid_circuit(five, [sign if x in edge else -sign for x in five]))
    return len(s.var), clauses


# ---------------------------------------------------------------------------------------------------------------
# LRAT (RUP steps only).

# A proof line: a positive id, "d" for a deletion, then signed integers without leading zeros, "+" or "-0".
PROOF_LINE = re.compile(r"[1-9][0-9]*(?:[ \t]+d)?(?:[ \t]+(?:-?[1-9][0-9]*|0))*")
TRIANGULATION_LINE = re.compile(r"t(?:[ \t]+(?:0|[1-9][0-9]*))+")


class LratChecker:
    def __init__(self, clauses):
        self.db = {k + 1: list(c) for k, c in enumerate(clauses)}
        self.last = len(clauses)
        self.refuted = False
        self.lemmas = 0

    def step(self, line):
        """Check one proof line; return None or a reason for rejecting it."""
        parts = line.split()
        if not parts:
            return None
        if self.refuted:
            return "line after the empty clause"
        if not PROOF_LINE.fullmatch(line.strip(" \t\r\n")):
            return f"malformed line starting {parts[0]}"
        ident = int(parts[0])
        if len(parts) > 1 and parts[1] == "d":
            ids = [int(x) for x in parts[2:]]
            if not ids or ids[-1] != 0 or any(k <= 0 for k in ids[:-1]):
                return f"deletion line {ident} must list positive clause ids ended by a single 0"
            for k in ids[:-1]:
                self.db.pop(k, None)
            return None
        numbers = [int(x) for x in parts[1:]]
        if numbers.count(0) != 2 or numbers[-1] != 0:
            return f"lemma {ident} needs a literal list and a hint list, each ended by 0"
        z = numbers.index(0)
        lits, hints = numbers[:z], numbers[z + 1:-1]
        if ident <= self.last:
            return f"lemma id {ident} is not larger than {self.last}"
        true = {-x for x in lits}
        if any(-x in true for x in true):
            return f"lemma {ident} is a tautology"
        for position, h in enumerate(hints):
            if h <= 0:
                return f"lemma {ident} uses a RAT hint, which this checker does not accept"
            clause = self.db.get(h)
            if clause is None:
                return f"lemma {ident} cites clause {h}, which is not present"
            free = set()
            for x in clause:
                if x in true:
                    return f"lemma {ident}: hint {h} is already satisfied"
                if -x not in true:
                    free.add(x)
            if not free:
                if position != len(hints) - 1:
                    return f"lemma {ident}: hints follow the conflict"
                break
            if len(free) > 1:
                return f"lemma {ident}: hint {h} is not unit"
            true.add(free.pop())
        else:
            return f"lemma {ident}: the hints do not reach a conflict"
        self.db[ident] = lits
        self.last = ident
        self.lemmas += 1
        if not lits:
            self.refuted = True
        return None


def read_refutations(path):
    """Yield (triangles, proof lines) for each block of the refutation file."""
    triangles, lines = None, []
    with lzma.open(path, "rt") as f:
        for line in f:
            if line.startswith("t "):
                if triangles is not None:
                    yield triangles, lines
                if not TRIANGULATION_LINE.fullmatch(line.strip(" \t\r\n")):
                    raise ValueError("a triangulation line must list vertex numbers")
                numbers = [int(x) for x in line.split()[1:]]
                if len(numbers) % 3:
                    raise ValueError("a triangulation line must list a positive multiple of 3 vertices")
                triangles = tuple(tuple(numbers[i:i + 3]) for i in range(0, len(numbers), 3))
                lines = []
            elif triangles is None:
                raise ValueError("the refutation file must start with a triangulation line")
            else:
                lines.append(line)
    if triangles is not None:
        yield triangles, lines


# ---------------------------------------------------------------------------------------------------------------
# Exact check of an integer polyhedral immersion.

def det4(rows):
    m = [list(r) for r in rows]
    sign, prev = 1, 1
    for k in range(4):
        if m[k][k] == 0:
            swap = next((i for i in range(k + 1, 4) if m[i][k] != 0), None)
            if swap is None:
                return 0
            m[k], m[swap] = m[swap], m[k]
            sign = -sign
        for i in range(k + 1, 4):
            for j in range(k + 1, 4):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) // prev
        prev = m[k][k]
    return sign * m[3][3]


def immersion_problem(triangles, points):
    """None if the points give a polyhedral immersion in general position of the triangulation, else a reason."""
    n = vertex_count(triangles)
    if len(points) != n or any(len(p) != 3 or any(type(x) is not int for x in p) for p in points):
        return f"need {n} integer points in R^3"
    chi = {}
    for q in itertools.combinations(range(n), 4):
        d = det4([(1,) + tuple(points[x]) for x in q])
        if d == 0:
            return f"points {q} are coplanar"
        chi[q] = 1 if d > 0 else -1
    for v in range(n):
        star = sorted(tuple(x for x in t if x != v) for t in triangles if v in t)
        for (a, b), (c, d) in itertools.combinations(star, 2):
            if {a, b} & {c, d}:
                continue
            five = tuple(sorted((v, a, b, c, d)))
            circuit = [(-1) ** i * chi[five[:i] + five[i + 1:]] for i in range(5)]
            for edge in ((a, b), (c, d)):
                inside = [circuit[i] for i, x in enumerate(five) if x in edge]
                outside = [circuit[i] for i, x in enumerate(five) if x not in edge]
                if len(set(inside)) == 1 and set(outside) == {-inside[0]}:
                    return f"in the star of {v}, segment {edge} crosses the triangle opposite to it"
    return None


# ---------------------------------------------------------------------------------------------------------------

def main(argv):
    skip_refutations = "--skip-refutations" in argv
    failures = []

    def check(ok, message):
        print(("PASS " if ok else "FAIL ") + message)
        if not ok:
            failures.append(message)

    with open(LUTZ, "rb") as f:
        lutz_bytes = f.read()
    check(hashlib.sha256(lutz_bytes).hexdigest() == LUTZ_SHA256, "the SHA-256 of Lutz's list matches")

    classes = ten_vertex_classes()
    check(len(classes) == CLASS_COUNT,
          f"there are {len(classes)} classes of 10-vertex triangulations with Euler characteristic -5")
    check(all(surface_problem(t) is None and euler_characteristic(t) == -5 for t in classes),
          "every class is a connected closed surface with Euler characteristic -5")
    check(not any(is_orientable(t) for t in classes), "every class is non-orientable, so it is a triangulation of N7")

    lutz = [canonical_form(t) for t in parse_lutz(lutz_bytes.decode())]
    check(len(lutz) == CLASS_COUNT and set(lutz) == classes,
          f"the classes are exactly the {CLASS_COUNT} entries of Lutz's list")

    if skip_refutations:
        print("SKIP the LRAT refutations")
    else:
        refuted = set()
        try:
            for triangles, lines in read_refutations(REFUTATIONS):
                if surface_problem(triangles) or canonical_form(triangles) != triangles or triangles not in classes:
                    check(False, f"refutation for {triangles}: not a canonical 10-vertex class")
                    continue
                if triangles in refuted:
                    check(False, f"refutation for {triangles}: repeated")
                    continue
                _, clauses = immersion_cnf(triangles)
                checker = LratChecker(clauses)
                problem = None
                for line in lines:
                    problem = checker.step(line)
                    if problem:
                        break
                if problem is None and not checker.refuted:
                    problem = "the proof does not derive the empty clause"
                if problem is None:
                    refuted.add(triangles)
                    print(f"     refuted {len(refuted)}/{CLASS_COUNT}: {len(clauses)} clauses, {checker.lemmas} lemmas")
                else:
                    check(False, f"refutation for {triangles}: {problem}")
        except (OSError, EOFError, ValueError, lzma.LZMAError) as exc:
            check(False, f"the refutation file cannot be read: {exc}")
        check(refuted == classes, f"all {CLASS_COUNT} classes have a checked refutation ({len(refuted)} found)")

    if failures:
        print(f"{len(failures)} checks failed")
        return 1
    if skip_refutations:
        print("The other checks passed. The LRAT refutations were skipped, so this run does not prove the theorem.")
        return 2
    print("All checks passed: no triangulation of N7 with 10 vertices has a polyhedral realization in R^3.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
