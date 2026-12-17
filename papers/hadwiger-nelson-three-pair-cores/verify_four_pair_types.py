"""Integer-only pair-family, overlap, cone, and angular-jump checks."""

from itertools import combinations, product, permutations

COLORS = range(6)
FULL = (1 << 6) - 1
EDGES = {1 << i | 1 << ((i + 1) % 6) for i in COLORS}
ALL_PAIRS = {1 << i | 1 << j for i, j in combinations(COLORS, 2)}
TYPES = sorted(ALL_PAIRS - EDGES)


def words(family):
    return [
        w for w in product(family, repeat=6)
        if all(not (w[j] & w[(j+1)%6]) for j in COLORS)
    ]


def masks(w):
    two = frozenset(tuple(sorted((w[j], w[(j+2)%6]))) for j in COLORS
                    if not (w[j] & w[(j+2)%6]))
    three = frozenset(tuple(sorted((w[j], w[(j+3)%6]))) for j in COLORS)
    return two, three, frozenset(w)


def union_masks(ws):
    steps = {masks(w) for w in ws}
    empty = (frozenset(),) * 3
    states, seen = [empty], {empty}
    for a,b,c in states:
        for p,q,r in steps:
            nxt = a | p, b | q, c | r
            if not (nxt[0] & nxt[1]) and nxt not in seen:
                seen.add(nxt)
                states.append(nxt)
    return [s for s in states if len(s[2]) == 4]


def residual(f, ws):
    tri, = [t for t in combinations(f,3)
            if all(not (a&b) for a,b in combinations(t,2))]
    d, = set(f)-set(tri)
    b, = [x for x in tri if not (x&d)]
    a,c = sorted(set(tri)-{b})
    configurations = union_masks(ws)
    good = []
    for m2,m3,_ in configurations:
        home = [FULL ^ (u|v) for u,v in m3]
        if all(x&y for x,y in combinations(home,2)):
            good.append((m2,m3))
    if len(configurations) != 24 or len(good) != 1:
        raise ValueError(f"Unexpected number of masks for {f}")
    m2,m3 = good[0]
    keep = [w for w in ws if masks(w)[0] <= m2 and masks(w)[1] <= m3]
    table = {a:"A", b:"B", c:"C", d:"D"}
    return {"".join(table[x] for x in w) for w in keep}


def boundary_checks(res):
    palette = {"A":9, "B":18, "C":36, "D":5}

    def compatible(left,right,block):
        def x(j):
            return right if j in block else left
        return any(all(
            not (palette[y[j]] & palette[x(j)[(j+1)%6]]) and
            not (palette[y[j]] & palette[x((j-1)%6)[(j-1)%6]])
            for j in COLORS
        ) for y in res)

    counts = [0,0]
    for left,right in permutations(res,2):
        if ("D" in left) == ("D" in right):
            continue
        for j in COLORS:
            block = {(j+k)%6 for k in range(3)}
            small = block-{j}
            large = block|{(j+3)%6}
            if compatible(left,right,block):
                raise ValueError("Three-slot jump survives")
            if compatible(left,right,small) and compatible(left,right,large):
                raise ValueError("A tied jump survives both tests")
            counts[0] += 1
            counts[1] += 1
    if counts != [144,144]:
        raise ValueError(f"Wrong jump counts: {counts}")
    print("Generic and tied jump checks:", counts)


def main():
    expected = {"DBDBDB","BDBDBD"} | {
        "".join(w)*2 for w in permutations("ABC")
    }
    counts = [0,0,0,0]
    for f in combinations(TYPES,4):
        if any(all(a&b for b in f) for a in f):
            continue
        counts[0] += 1
        if any(all(a&b for b in f) for a in ALL_PAIRS):
            counts[1] += 1
            continue
        if any(all(a&b or flag[i] != flag[j]
                   for i,a in enumerate(f) for j,b in enumerate(f))
               for flag in product((0,1),repeat=4)):
            counts[2] += 1
            continue
        if residual(f, words(f)) != expected:
            raise ValueError(f"Wrong residual words for {f}")
        counts[3] += 1
    if counts != [96,66,6,24]:
        raise ValueError(f"Unexpected family counts: {counts}")
    print("Pair-only eligible, literal binary, additional bipartite, residual:", counts)
    boundary_checks(expected)


if __name__ == "__main__":
    main()
