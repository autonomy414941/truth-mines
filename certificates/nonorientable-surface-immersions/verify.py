"""Check that the non-orientable surface of genus 4 (N4) has no polyhedral realization with 9 vertices and has one
with 10 vertices. Python standard library only.

Usage: python3 -E -B -O verify.py [--skip-refutations] [--only-refutations] [--only-ten-vertex]
                                  [--fail-fast] [--refutations PATH] [--ten-vertex PATH]

1. Enumerate, from scratch, every 9-vertex triangulation of a closed surface with Euler characteristic -2, up to
   isomorphism, and check that there are exactly 37 classes, all non-orientable (so all are triangulations of N4).
2. Check that these 37 classes are the 37 entries of Lutz's list in sources/ (pinned by SHA-256; agreement only,
   the proof does not use the list).
3. For each class, rebuild the CNF of `immersion_cnf` and check the LRAT refutation stored in
   certificates/nine-vertex-refutations.lrat.xz. The CNF has a model whenever the triangulation has a polyhedral
   immersion (README.md, "Why the refutations prove the theorem"), so no class has one.
4. Check that the integer points in certificates/ten-vertex-immersion.json give a polyhedral immersion of a
   10-vertex triangulation of N4.

Exit status 0 means every selected check passed. With --skip-refutations step 3 is left out and a run without failures
ends with exit status 2, as it does not prove the theorem.
"""
import argparse
import hashlib
import itertools
import json
import lzma
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REFUTATIONS = os.path.join(HERE, "certificates", "nine-vertex-refutations.lrat.xz")
TEN_VERTEX = os.path.join(HERE, "certificates", "ten-vertex-immersion.json")
LUTZ = os.path.join(HERE, "sources", "manifolds_lex_d2_n9_o0_g4.txt")
LUTZ_SHA256 = "3443554daa1a3cadc8dfb71f23ed5d7709f6c23aa3e2d888089b815f181a296c"

# Up to isomorphism, the graphs with 3 edges are these five; the vertices they leave out are isolated.
MISSING_EDGE_GRAPHS = {
    "three disjoint edges": ((0, 1), (2, 3), (4, 5)),
    "a path with two edges and a disjoint edge": ((0, 1), (1, 2), (3, 4)),
    "a path with three edges": ((0, 1), (1, 2), (2, 3)),
    "a star with three edges": ((0, 1), (0, 2), (0, 3)),
    "a triangle": ((0, 1), (1, 2), (0, 2)),
}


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


def closed_surfaces_on_graph(n, missing):
    """All triangle sets on vertices 0..n-1 in which every edge of K_n minus `missing` lies in exactly two
    triangles, every triangle uses only those edges, and every vertex link is a single cycle."""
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

    yield from search()


def missing_graph_automorphisms(n, missing):
    """All permutations of range(n), as dicts, that map the set of missing edges onto itself."""
    edges = {tuple(sorted(e)) for e in missing}
    touched = sorted({v for e in edges for v in e})
    untouched = [v for v in range(n) if v not in touched]
    out = []
    for image in itertools.permutations(touched):
        m = dict(zip(touched, image))
        if {tuple(sorted((m[a], m[b]))) for a, b in edges} != edges:
            continue
        for rest in itertools.permutations(untouched):
            full = dict(m)
            full.update(zip(untouched, rest))
            out.append(full)
    return out


def relabel(triangles, m):
    return tuple(sorted(tuple(sorted(m[v] for v in t)) for t in triangles))


def nine_vertex_classes():
    """One representative (in canonical form) of each isomorphism class of 9-vertex triangulations of closed surfaces
    with Euler characteristic -2, mapped to the graph of missing edges it comes from.

    Such a triangulation has 3(9 + 2) = 33 edges, so 3 of the 36 pairs are not edges; relabeling makes them one of
    MISSING_EDGE_GRAPHS. Two triangulations with the same missing edges are isomorphic exactly when an automorphism
    of the missing-edge graph maps one onto the other, so the classes are the orbits under those automorphisms."""
    classes = {}
    for name, missing in MISSING_EDGE_GRAPHS.items():
        automorphisms = missing_graph_automorphisms(9, missing)
        seen = set()
        for triangles in closed_surfaces_on_graph(9, missing):
            if triangles in seen:
                continue
            seen.update(relabel(triangles, m) for m in automorphisms)
            classes[canonical_form(triangles)] = name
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
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--skip-refutations", action="store_true", help="skip checking the 37 LRAT refutations")
    parser.add_argument("--only-refutations", action="store_true", help="run only the 9-vertex enumeration and refutations")
    parser.add_argument("--only-ten-vertex", action="store_true", help="run only the 10-vertex immersion check")
    parser.add_argument("--fail-fast", action="store_true", help="stop after the first failed refutation block")
    parser.add_argument("--refutations", default=REFUTATIONS, help="path to the .lrat.xz refutation bundle")
    parser.add_argument("--ten-vertex", default=TEN_VERTEX, help="path to the 10-vertex immersion JSON")
    args = parser.parse_args(argv)
    if args.only_refutations and args.only_ten_vertex:
        parser.error("--only-refutations and --only-ten-vertex cannot be combined")

    failures = []

    def check(ok, message):
        print(("PASS " if ok else "FAIL ") + message)
        if not ok:
            failures.append(message)

    if not args.only_ten_vertex:
        with open(LUTZ, "rb") as f:
            lutz_bytes = f.read()
        check(hashlib.sha256(lutz_bytes).hexdigest() == LUTZ_SHA256, "the SHA-256 of Lutz's list matches")

        classes = nine_vertex_classes()
        by_graph = {}
        for name in classes.values():
            by_graph[name] = by_graph.get(name, 0) + 1
        for name in MISSING_EDGE_GRAPHS:
            count = by_graph.get(name, 0)
            print(f"     missing edges form {name}: {count} class{'' if count == 1 else 'es'}")
        check(len(classes) == 37,
              f"there are {len(classes)} classes of 9-vertex triangulations with Euler characteristic -2")
        check(all(surface_problem(t) is None and euler_characteristic(t) == -2 for t in classes),
              "every class is a connected closed surface with Euler characteristic -2")
        check(not any(is_orientable(t) for t in classes),
              "every class is non-orientable, so it is a triangulation of N4")

        lutz = [canonical_form(t) for t in parse_lutz(lutz_bytes.decode())]
        check(len(lutz) == 37 and set(lutz) == set(classes),
              "the classes are exactly the 37 entries of Lutz's list")

        if args.skip_refutations:
            print("SKIP the LRAT refutations")
        else:
            refuted = set()
            try:
                for triangles, lines in read_refutations(args.refutations):
                    if surface_problem(triangles) or canonical_form(triangles) != triangles or triangles not in classes:
                        check(False, f"refutation for {triangles}: not a canonical 9-vertex class")
                        if args.fail_fast:
                            break
                        continue
                    if triangles in refuted:
                        check(False, f"refutation for {triangles}: repeated")
                        if args.fail_fast:
                            break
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
                        print(f"     refuted {len(refuted)}/37: {len(clauses)} clauses, {checker.lemmas} lemmas")
                    else:
                        check(False, f"refutation for {triangles}: {problem}")
                        if args.fail_fast:
                            break
            except (OSError, EOFError, ValueError, lzma.LZMAError) as exc:
                check(False, f"the refutation file cannot be read: {exc}")
            check(refuted == set(classes), f"all 37 classes have a checked refutation ({len(refuted)} found)")

    if not args.only_refutations:
        with open(args.ten_vertex) as f:
            data = json.load(f)
        triangles = tuple(sorted(tuple(sorted(t)) for t in data["triangles"]))
        points = [tuple(p) for p in data["points"]]
        check(surface_problem(triangles) is None and vertex_count(triangles) == 10
              and euler_characteristic(triangles) == -2 and not is_orientable(triangles),
              "the 10-vertex triangulation is a triangulation of N4")
        problem = immersion_problem(triangles, points)
        check(problem is None,
              "the 10 integer points give a polyhedral immersion" + (f" ({problem})" if problem else ""))

    if failures:
        print(f"{len(failures)} checks failed")
        return 1
    if args.skip_refutations and not args.only_ten_vertex:
        print("The other checks passed. The LRAT refutations were skipped, so this run does not prove the theorem.")
        return 2
    if args.only_ten_vertex:
        print("All checks passed: N4 has a polyhedral realization with 10 vertices.")
    elif args.only_refutations:
        print("All checks passed: N4 has no polyhedral realization with 9 vertices.")
    else:
        print("All checks passed: N4 has no polyhedral realization with 9 vertices and has one with 10.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
