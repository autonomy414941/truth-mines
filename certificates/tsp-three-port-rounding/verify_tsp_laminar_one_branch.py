"""Replay the nine-city obstruction, and probe the two-center port lemma."""
from itertools import combinations, product
from random import Random


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_metric():
    edges = [(i, (i + 1) % 3, 1) for i in range(3)]
    edges += [(i + 3, (i + 1) % 3 + 3, 1) for i in range(3)]
    edges += [(j, i + 6, 2) for i in range(3) for j in (i, i + 3)]
    require(min(sum(w for u, v, w in edges if ((s >> u) ^ (s >> v)) & 1)
                for s in range(1, 256)) == 4, "Half-integral mincut")
    for a, b in product((1, 2, 7), repeat=2):
        d = [[0 if u == v else 1000 for v in range(9)] for u in range(9)]
        for u, v, w in edges:
            d[u][v] = d[v][u] = 2 * a if w == 1 else b
        for k, u, v in product(range(9), repeat=3):
            d[u][v] = min(d[u][v], d[u][k] + d[k][v])
        dp = [[1000] * 9 for _ in range(512)]
        dp[1][0] = 0
        for s in range(1, 512, 2):
            for i in range(9):
                if (s >> i) & 1:
                    for j in range(9):
                        if not (s >> j) & 1:
                            t = s | (1 << j)
                            dp[t][j] = min(dp[t][j], dp[s][i] + d[i][j])
        require(min(v + d[i][0] for i, v in enumerate(dp[-1]))
                == 6 * (a + b) + 2 * min(a, b), "Nine-city metric ratio")
    print("PASS one-branch nine-city obstruction 9")


EDGES = list(combinations(range(5), 2))[:-1]
CUTS = [[i for i, (u, v) in enumerate(EDGES) if ((s >> u) ^ (s >> v)) & 1]
        for s in range(1, 16)]


def templates():
    for m in product(range(3), repeat=9):
        degree = [sum(m[i] for i, e in enumerate(EDGES) if u in e)
                  for u in range(5)]
        if degree[:3] != [2] * 3 or any(v < 2 or v % 2 for v in degree[3:]):
            continue
        if any(not any(m[i] for i in cut) for cut in CUTS):
            continue
        yield [i for i, k in enumerate(m) for _ in range(k)]


def compatible(walk, labels, repair):
    for choices in product(*(labels[i] for i in walk)):
        seen = [set(), set(), set()]
        for i, pair in zip(walk, choices):
            for v, lab in zip(EDGES[i], pair):
                if v < 3:
                    seen[v].add(lab)
        if all(v == repair or len(labels_v) == 2
               for v, labels_v in enumerate(seen)):
            return True
    return False


def verify_coarse():
    walks = list(templates())
    require(len(walks) == 12, "Coarse tour enumeration")
    rng = Random(7517421)
    q, tested = 12, 0
    for _ in range(30000):
        ab = rng.randrange(q)
        ac = rng.randrange(q - ab + 1)
        bc = rng.randrange(q - ab - ac + 1)
        if not (0 < ab + ac + bc <= q and max(ab, ac, bc) < q):
            continue
        u, v, w = 2*q-ab-ac, 2*q-ab-bc, 2*q-ac-bc
        ad, bd, cd = [rng.randrange(k + 1) for k in (u, v, w)]
        m = [ab, ac, ad, u-ad, bc, bd, v-bd, cd, w-cd]
        if any(sum(m[i] for i in cut) < 2*q for cut in CUTS):
            continue
        labels, loads = [set() for _ in m], [[0] * 3 for _ in range(3)]
        for i, count in enumerate(m):
            for _ in range(count):
                pair = (rng.randrange(3), rng.randrange(3))
                labels[i].add(pair)
                for vertex, label in zip(EDGES[i], pair):
                    if vertex < 3:
                        loads[vertex][label] += 1
        if any(load > q for row in loads for load in row):
            continue
        for arm in range(3):
            require(any(compatible(walk, labels, arm) for walk in walks),
                    f"Coarse repair failure for {m}, labels {labels}, arm {arm}")
        tested += 1
        if tested == 500:
            break
    require(tested == 500, "Coarse sample population was not replayed")
    print("PASS one-branch coarse two-center repair 12 500 1500")


if __name__ == "__main__":
    verify_metric()
    verify_coarse()
