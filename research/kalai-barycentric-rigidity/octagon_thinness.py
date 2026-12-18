"""Exact local obstruction; no claim of unrestricted reconstruction."""
from itertools import combinations, product

def labels(a, b, m=4):
    p = q = 0
    out = []
    for i in range(m):
        out.append(3 if q else 1)
        p ^= (a >> i) & 1
        out.append(0 if p else 2)
        q ^= (b >> i) & 1
    if p or q or any(out.count(k) == 1 for k in range(4)):
        return None
    return out

def forces_thick_ridge(colours):
    n = len(colours)
    comps = []
    for k in range(4):
        graph = [set() for _ in range(n)]
        for i, c in enumerate(colours):
            if c != k:
                j = (i + 1) % n
                graph[i].add(j)
                graph[j].add(i)
        row = []
        for i in range(n):
            got = {i}
            for _ in range(n):
                got |= {j for q in got for j in graph[q]}
            row.append(min(got))
        comps.append(row)
    for k in range(4):
        triples = [tuple(comps[j][i] for j in range(4) if j != k)
                   for i in range(n)]
        if any(triples.count(t) > 2 for t in triples):
            return True
    return False

def main():
    allowed = {(a,b): word for a,b in product(range(16), repeat=2)
               if (word := labels(a,b)) is not None}
    assert set(allowed) == set(product((0,5,10,15), repeat=2))
    excluded = {(a,b) for (a,b),word in allowed.items()
                if forces_thick_ridge(word)}
    assert excluded == set(product((0,5,10), repeat=2)) - {(0,0)}
    expected = [(4,4), (25,25), (81,78), (196,182)]
    for m, check in enumerate(expected, start=4):
        masks = [sum(1 << i for i in pair)
                 for pair in combinations(range(m), 2)]
        words = [word for a,b in product(masks, repeat=2)
                 if (word := labels(a,b,m)) is not None]
        assert (len(words), sum(map(forces_thick_ridge,words))) == check
    witness = labels((1<<0)+(1<<3),(1<<1)+(1<<4),6)
    assert witness == list(map(int,'101030323212'))
    assert not forces_thick_ridge(witness)
    print("16 admissible octagons, 8 excluded by ridge thinness; valences 4 to 7 checked")

if __name__ == '__main__':
    main()
