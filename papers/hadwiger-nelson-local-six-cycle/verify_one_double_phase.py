"""Check the one-double-phase exclusion using monochromatic collars."""

from itertools import product
from verify_distinct_phases import EDGES, FULL, RANGE, bits, build_cell, crossing, indices


def valid_digits(c, tied=()):
    """Two disjoint edge labels cannot have rays within 60 degrees."""
    return all(
        EDGES[i] & EDGES[j] or c[i] != c[j]
        for i in RANGE for j in range(i)
    ) and all(
        EDGES[i] & EDGES[j] or (c[i] - c[j]) % 6 not in (0, 1, 5)
        for i in tied for j in tied if i != j
    )


def strengthened_crossing(u, v):
    """In addition, check every transported radius-one list is nonempty."""
    rows = crossing(u, v)
    for i, w in enumerate(u.words):
        for k in list(indices(rows[i])):
            z = v.words[k]
            if any(
                (w[j][0] | z[j][0]) & edge and
                (w[(j+3) % 6][0] | z[(j+3) % 6][0]) & edge
                for j in RANGE for edge in EDGES
            ):
                rows[i] ^= 1 << k
    return rows


def collars(path, cells, edges, target, start_word):
    """Test a marked angular schedule with a specified initial trace word."""
    n = len(path)
    slots = tuple((t, s, j) for t in range(n) for s in (0, 1) for j in RANGE)
    nbr = lambda v: tuple((v[0], s, (v[2]+d) % 6) for s in (0,1) for d in (-1,1))
    allowed = {}
    boundary = {}
    for t, s, j in slots:
        u, v = cells[path[t]], cells[path[(t+1) % n]]
        k = (j + (t == n-1)) % 6
        ban = shared = 0
        for l, edge in enumerate(EDGES):
            if u.sign[j][l] == bool(s):
                ban |= edge
                if v.sign[k][l] == bool(s):
                    shared |= edge
        allowed[t,s,j] = FULL ^ ban
        boundary[t,s,j] = FULL ^ shared
    mono = {
        v for v in slots if allowed[v].bit_count() == 1
        or any((allowed[v] | allowed[w]).bit_count() <= 2 for w in nbr(v))
    }
    parent = {v:v for v in mono}

    def root(v):
        while v != parent[v]:
            v = parent[v]
        return v

    for t,s,j in mono:
        v = (t,s,j)
        if any((boundary[v] | boundary[w]).bit_count() <= 2 for w in nbr(v)):
            w = ((t+1) % n, s, (j+(t == n-1)) % 6)
            parent[root(v)] = root(w)

    domains, graph = {}, {}
    for v in mono:
        a = root(v)
        domains[a] = allowed[v] & domains.get(a,FULL)
        for w in nbr(v):
            if w in mono:
                b = root(w)
                if a == b:
                    return False
                graph.setdefault(a,set()).add(b)

    def word_path(colours):
        def compatible(t, w):
            return all(
                (t,s,j) not in mono or colours[root((t,s,j))] == w[j][s]
                for s in (0,1) for j in RANGE
            )
        q = {start_word}
        for t, c in enumerate(path):
            u = cells[c]
            matrix = edges[t]
            q = {
                h for j in q for k in indices(u.reach[j])
                if compatible(t,u.words[j]) and compatible(t,u.words[k])
                for h in indices(matrix[k])
            }
            if not q:
                return False
        end = tuple((x-1) % 6 for x in path[0])
        return any(cells[end].reach[j] & (1 << target) for j in q)

    keys = sorted(domains,key=lambda a:(domains[a].bit_count(),-len(graph.get(a,()))))
    colours = {}
    def colour(i):
        if i == len(keys):
            return word_path(colours)
        a = keys[i]
        for b in bits(domains[a]):
            if all(colours.get(u) != b for u in graph.get(a,())):
                colours[a] = b
                if colour(i+1):
                    return True
                del colours[a]
        return False
    return colour(0)


def main():
    cells = {}
    for c in product(RANGE,repeat=6):
        if valid_digits(c) and (cell := build_cell(c)) is not None:
            cells[c] = cell
    choices = [1 << i for i in RANGE]
    choices += [1 << i | 1 << j for i in RANGE for j in range(i)]
    exits = {}
    for c, u in cells.items():
        exits[c] = []
        for m in choices:
            tied = tuple(indices(m))
            if not valid_digits(c,tied):
                continue
            d = tuple((v - (i in tied)) % 6 for i,v in enumerate(c))
            if d in cells:
                rel = strengthened_crossing(u,cells[d])
                if any(rel):
                    exits[c].append((d,m,rel))
    count = 0
    survivors = []
    for c in cells:
        end = tuple((x-1) % 6 for x in c)
        targets = {w:k for k,w in enumerate(cells[end].words)}
        for initial, w in enumerate(cells[c].words):
            target = targets[w[1:] + w[:1]]
            def search(path, matrices, used, pairs, possible):
                nonlocal count
                u = cells[path[-1]]
                if used == FULL:
                    if pairs != 1 or not any(u.reach[j] & (1 << target) for j in possible):
                        return
                    count += 1
                    if collars(path[:-1], cells, matrices, target, initial):
                        survivors.append(path[:-1])
                    return
                for d,m,rel in exits[path[-1]]:
                    p = pairs + (m.bit_count() == 2)
                    if not m & used and p <= 1:
                        nxt = {h for j in possible for k in indices(u.reach[j]) for h in indices(rel[k])}
                        if nxt:
                            search(path+(d,), matrices+(rel,), used|m, p, nxt)
            search((c,), (), 0, 0, {initial})
    if count != 29_520 or survivors:
        raise ValueError(f"Unexpected one-double-phase result: {count=}, {survivors[:5]=}")
    print("One-double-phase marked word schedules checked:", count, "; survivors: 0")


if __name__ == "__main__":
    main()
