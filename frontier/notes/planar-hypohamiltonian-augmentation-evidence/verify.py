"""Replay the planar supergraph obstruction for the five supplied graphs."""

from functools import lru_cache
from itertools import combinations
from pathlib import Path


def require(test, message):
    if not test:
        raise ValueError(message)


def edge(a, b):
    return (min(a, b), max(a, b))


def read_embedding(line):
    data = iter(map(int, line.split()))
    n, m, f = (next(data) for _ in range(3))
    edges = {edge(next(data), next(data)) for _ in range(m)}
    faces = [[next(data) for _ in range(next(data))] for _ in range(f)]
    require(list(data) == [] and len(edges) == m, "graph encoding")
    return n, edges, faces


def check_embedding(n, edges, faces):
    vertices = set(range(n))
    require(all(a < b and {a, b} <= vertices for a, b in edges), "edge")
    require(n - len(edges) + len(faces) == 2, "Euler characteristic")
    neighbors = [{b if a == v else a for a, b in edges if v in (a, b)}
                 for v in range(n)]
    for removed in combinations(vertices, 2):
        allowed = vertices.difference(removed)
        seen = {min(allowed)}
        while True:
            extra = set().union(*(neighbors[v] & allowed for v in seen))
            if extra <= seen:
                break
            seen.update(extra)
        require(seen == allowed, "3-connectivity")
    turning = [{} for _ in vertices]
    chords = set()
    for face in faces:
        require(len(face) >= 3 and len(set(face)) == len(face), "face boundary")
        chords.update(edge(a, b) for a, b in combinations(face, 2))
        for i, v in enumerate(face):
            a, b = face[i - 1], face[(i + 1) % len(face)]
            require(a not in turning[v], "repeated dart")
            turning[v][a] = b
    for v, row in enumerate(turning):
        require(set(row) == set(row.values()) == neighbors[v], "darts")
        a = min(row)
        seen = set()
        while a not in seen:
            seen.add(a)
            a = row[a]
        require(seen == neighbors[v], "vertex link")
    return chords - edges


def cycle(vertices, edges):
    """Exhaust all simple extensions with a fixed initial vertex."""
    adjacency = [0] * (max(vertices) + 1)
    for a, b in edges:
        if a in vertices and b in vertices:
            adjacency[a] |= 1 << b
            adjacency[b] |= 1 << a
    start = min(vertices, key=lambda a: adjacency[a].bit_count())

    @lru_cache(None)
    def search(v, todo):
        if not todo:
            return bool(adjacency[v] & (1 << start))
        if not adjacency[start] & todo:
            return False
        available = todo | (1 << v) | (1 << start)
        pending = todo
        while pending:
            bit = pending & -pending
            pending -= bit
            if (adjacency[bit.bit_length() - 1] & available).bit_count() < 2:
                return False
        choices = adjacency[v] & todo
        while choices:
            bit = choices & -choices
            choices -= bit
            if search(bit.bit_length() - 1, todo ^ bit):
                return True
        return False

    result = search(start, sum(1 << x for x in vertices if x != start))
    search.cache_clear()
    return result


def check_witness(path, vertices, edges, closed):
    require(len(path) == len(vertices) and set(path) == vertices, "vertex set")
    pairs = list(zip(path, path[1:]))
    if closed:
        pairs.append((path[-1], path[0]))
    require(all(edge(a, b) in edges for a, b in pairs), "missing path edge")


def main():
    root = Path(__file__).resolve().parent
    records = (root / "seedcert.txt").read_text().split("GRAPH ")[1:]
    graphs = (root / "almost.dat").read_text().splitlines()
    require(len(records) == len(graphs) == 5, "expected five graphs")
    for record, line in zip(records, graphs):
        n, edges, faces = read_embedding(line)
        vertices = set(range(n))
        chords = check_embedding(n, edges, faces)
        rows = record.splitlines()
        require(int(rows[0]) == n, "order")
        seen_chords, seen_cycles, safe, defects = set(), set(), set(), set()
        for row in rows[1:]:
            tag, *fields = row.split()
            data = list(map(int, fields))
            if tag == "C":
                v, *path = data
                require(v in vertices | {-1} and v not in seen_cycles, "deletion id")
                seen_cycles.add(v)
                live = vertices - {v}
                if path:
                    check_witness(path, live, edges, True)
                else:
                    require(not cycle(live, edges), "false negative cycle")
                    defects.add(v)
            else:
                require(tag == "E", "tag")
                a, b, *path = data
                ab = edge(a, b)
                require(ab not in seen_chords, "duplicate chord")
                seen_chords.add(ab)
                if path:
                    require(path[0] == a and path[-1] == b, "chord witness endpoints")
                    check_witness(path, vertices, edges, False)
                else:
                    require(not cycle(vertices, edges | {ab}), "addable chord")
                    safe.add(ab)
        require(seen_chords == chords and seen_cycles == vertices | {-1}, "coverage")
        require(-1 in defects and len(defects) == 2, "almost-hypohamiltonian")
        exceptional = max(defects)
        union_cured = cycle(vertices - {exceptional}, edges | safe)
        rejected = 0
        choices = 2 ** len(safe)
        if union_cured:
            for size in range(len(safe) + 1):
                for subset in combinations(safe, size):
                    expanded = edges | set(subset)
                    if cycle(vertices, expanded) or not cycle(vertices - {exceptional}, expanded):
                        rejected += 1
            require(rejected == choices, "viable chord subset")
        print(f"n={n} exceptional={exceptional} cofacial={len(chords)} "
              f"safe={len(safe)} union_cures={union_cured} subsets_excluded={choices}")

    n, edges, faces = read_embedding((root / "known34.dat").read_text())
    require(n == 34, "positive control order")
    check_embedding(n, edges, faces)
    vertices = set(range(n))
    require(not cycle(vertices, edges), "intact order-34 positive control")
    require(all(cycle(vertices - {v}, edges) for v in vertices), "positive control deletions")
    print("Tsai order-34 positive control: planar, non-Hamiltonian, 34/34 deletions")

    triangle = {(0, 1), (1, 2), (0, 2)}
    require(cycle({0, 1, 2}, triangle), "triangle control")
    require(not cycle({0, 1, 2}, triangle - {(0, 1)}), "path control")
    try:
        check_witness([0, 2, 1], {0, 1, 2}, triangle - {(0, 2)}, True)
    except ValueError:
        pass
    else:
        raise ValueError("false witness accepted")


if __name__ == "__main__":
    main()
