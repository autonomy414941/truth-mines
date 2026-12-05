"""Triangulated surfaces, the sub-surfaces left after removing triangles, and the CNF of an embedding into R^3
(Python standard library only). Vertices are 0, 1, ..., n - 1 and triangles are sorted triples."""
import itertools
import re


def parse_lutz(text):
    """The triangulations of a Lutz list, with labels shifted to start at 0."""
    out = []
    for body in re.findall(r"=\s*\[(.*?)\]\s*\]", text, flags=re.S):
        numbers = [int(x) - 1 for x in re.findall(r"\d+", body)]
        out.append(tuple(sorted(tuple(sorted(numbers[i:i + 3])) for i in range(0, len(numbers), 3))))
    return out


def parse_table(text):
    """Triangles listed as whitespace-separated triples, labels shifted to start at 0."""
    numbers = [int(x) - 1 for x in text.split()]
    return tuple(sorted(tuple(sorted(numbers[i:i + 3])) for i in range(0, len(numbers), 3)))


def edges_of(triangles):
    return sorted({e for t in triangles for e in itertools.combinations(t, 2)})


def vertices_of(triangles):
    return sorted({x for t in triangles for x in t})


def link_cycles(triangles):
    """For a closed surface: the neighbours of each vertex in cyclic order around it."""
    around = {}
    for t in triangles:
        for v in t:
            a, b = (x for x in t if x != v)
            around.setdefault(v, []).append((a, b))
    cycles = {}
    for v, pairs in around.items():
        nxt = {}
        for a, b in pairs:
            nxt.setdefault(a, []).append(b)
            nxt.setdefault(b, []).append(a)
        start = pairs[0][0]
        order, prev, cur = [start], None, start
        while True:
            options = [x for x in nxt[cur] if x != prev]
            step = options[0] if prev is not None or len(options) == 1 else min(options)
            if step == start:
                break
            order.append(step)
            prev, cur = cur, step
        cycles[v] = order
    return cycles


def components(triangles):
    """Groups of triangles connected through shared vertices."""
    parent = {t: t for t in triangles}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    by_vertex = {}
    for t in triangles:
        for v in t:
            by_vertex.setdefault(v, []).append(t)
    for ts in by_vertex.values():
        for t in ts[1:]:
            parent[find(t)] = find(ts[0])
    groups = {}
    for t in triangles:
        groups.setdefault(find(t), []).append(t)
    return [tuple(sorted(g)) for g in groups.values()]


def thickened_genus(surface, part):
    """Genus and number of boundary circles of the regular neighbourhood of `part` (a connected set of triangles)
    inside the closed orientable surface `surface`."""
    inside = set(part)
    cycles = link_cycles(surface)
    edge_count = {}
    for t in part:
        for e in itertools.combinations(t, 2):
            edge_count[e] = edge_count.get(e, 0) + 1
    boundary = [e for e, c in edge_count.items() if c == 1]
    parent = {e: e for e in boundary}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for v in vertices_of(part):
        ring = cycles[v]
        k = len(ring)
        flags = [tuple(sorted((v, ring[i], ring[(i + 1) % k]))) in inside for i in range(k)]
        # Edge (v, ring[i]) lies between the triangles i - 1 and i around v.
        ends = [i for i in range(k) if flags[i - 1] != flags[i]]
        # Pair each boundary edge that starts a gap with the one that ends it.
        for i in ends:
            if flags[i - 1] and not flags[i]:
                j = i
                while not flags[j % k]:
                    j += 1
                a = tuple(sorted((v, ring[i])))
                b = tuple(sorted((v, ring[j % k])))
                parent[find(a)] = find(b)
    b = len({find(e) for e in boundary})
    chi = len(vertices_of(part)) - len(edge_count) + len(part)
    return (2 - chi - b) // 2, b


class Signs:
    def __init__(self, n):
        self.var = {q: k + 1 for k, q in enumerate(itertools.combinations(range(n), 4))}

    def literal(self, q):
        sign = 1
        for i, j in itertools.combinations(range(4), 2):
            if q[i] > q[j]:
                sign = -sign
        return sign * self.var[tuple(sorted(q))]

    def forbid_circuit(self, five, pattern):
        return [-((-1) ** i) * pattern[i] * self.var[five[:i] + five[i + 1:]] for i in range(5)]


def chirotope_clauses(n):
    """Orientation of 0123, three-term Grassmann-Pluecker relations and acyclicity on n points."""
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
    return s, clauses


def crossing_clauses(s, triangles):
    """For every edge and triangle of the complex with no common vertex: the edge does not cross the triangle."""
    out = []
    for edge in edges_of(triangles):
        for t in triangles:
            if set(edge) & set(t):
                continue
            five = tuple(sorted(edge + t))
            for sign in (1, -1):
                out.append(s.forbid_circuit(five, [sign if x in edge else -sign for x in five]))
    return out


def embedding_cnf(triangles):
    """DIMACS text of the embedding CNF of a complex on the vertices 0..n-1."""
    n = max(vertices_of(triangles)) + 1
    s, clauses = chirotope_clauses(n)
    clauses += crossing_clauses(s, triangles)
    return f"p cnf {len(s.var)} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
