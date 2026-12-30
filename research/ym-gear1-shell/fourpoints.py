"""Exact lattice Green reduction with a diagonal subtraction.
All exterior points follow from the maximum principle.
"""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, product, permutations
from quadgreen import base, upper, check, M

G = {
    (0, 0, 0, 0): 154935,
    (0, 0, 0, 1): 29935,
    (0, 0, 0, 2): 8247,
    (0, 0, 0, 3): 3288,
    (0, 0, 0, 4): 1723,
    (0, 0, 0, 5): 1066,
    (0, 0, 0, 6): 728,
    (0, 0, 0, 7): 531,
    (0, 0, 1, 1): 12716,
    (0, 0, 1, 2): 5459,
    (0, 0, 1, 3): 2723,
    (0, 0, 1, 4): 1572,
    (0, 0, 1, 5): 1013,
    (0, 0, 1, 6): 705,
    (0, 0, 2, 2): 3250,
    (0, 0, 2, 3): 1993,
    (0, 0, 2, 4): 1295,
    (0, 0, 2, 5): 893,
    (0, 0, 3, 3): 1420,
    (0, 0, 3, 4): 1022,
    (0, 1, 1, 1): 7736,
    (0, 1, 1, 2): 4184,
    (0, 1, 1, 3): 2368,
    (0, 1, 1, 4): 1455,
    (0, 1, 1, 5): 966,
    (0, 1, 2, 2): 2775,
    (0, 1, 2, 3): 1813,
    (0, 1, 2, 4): 1221,
    (0, 1, 3, 3): 1332,
    (0, 2, 2, 2): 2065,
    (0, 2, 2, 3): 1475,
    (1, 1, 1, 1): 5592,
    (1, 1, 1, 2): 3449,
    (1, 1, 1, 3): 2116,
    (1, 1, 1, 4): 1360,
    (1, 1, 2, 2): 2445,
    (1, 1, 2, 3): 1671,
    (1, 2, 2, 2): 1886,
}

from functools import lru_cache


@lru_cache(None)
def table():
    base()
    for k in combinations_with_replacement(range(8), 4):
        if sum(k) > 7:
            continue
        v = upper(k) * 1000000
        check(G[k] - 1 < v <= G[k], "table")
    check(
        len(G) == len([k for k in combinations_with_replacement(range(8), 4) if sum(k) <= 7]),
        "table size",
    )
    check(Q(52, 1000 * (M - 1)) * 1000000 + 1 < 35, "rounding")
    caps = [max(G[k] for k in G if sum(k) == d) for d in range(8)]
    check(caps == [154935, 29935, 12716, 7736, 5592, 3449, 2445, 1886], "spheres")
    check(caps[6] + 3 * caps[7] <= 8200, "tail")
    print("Green pairs through radius 7 and 35-unit error PASS", flush=True)
    return True


def corners(cube):
    table()
    R = Q(63103, 2000000) * Q("10.76685")
    D = Q(227521 - 63103, 1000000)
    check(29935 + 2 * 12716 + 7736 == 63103 and 154935 + 2 * 29935 + 12716 == 227521, "kernel")
    if cube:
        K, P, T, a, lam = map(Q, [".70", "2.12952", "5.739326", ".070", ".649"])
        check(R + D * P < K, "inactive truncation")
    else:
        K, P, T, a, lam = map(Q, [".669114", "2.073371", "5.183342", ".066", ".625"])
    check(Q("0") < a < D and K > lam > a * P and a < Q(".124"), "positive weight")
    cap = min((K - R) / D, P)
    check(0 < cap <= P and T < 4 * P, "peak")
    endpoints = [Q(0), cap, P]

    def slope(h):
        return (min(R + D * h, K) - a * h) / (lam - a * h) - 1

    configs = [
        [154935 - 1000000 * a, 29935, 29935, 12716],
        [29935, 8247, 12716, 5459],
        [29935, 12716, 12716, 7736],
    ]
    worst = None
    n = 0
    # A convex function on each of the split polytopes has a maximizer at
    # a vertex. Force the sum constraint tight by monotonicity.
    for triple in product(endpoints, repeat=3):
        t = T - sum(triple)
        if not 0 <= t <= P:
            continue
        for h in permutations((*triple, t)):
            d = list(map(slope, h))
            for w in configs:
                cost = sum((x if y >= 0 else x - 35) * y for x, y in zip(w, d))
                worst = cost if worst is None else max(cost, worst)
                n += 1
    check(227521 - 4 * 35 > 227000, "incident mass")
    r = Q(".227")
    t = Q(3, 2)
    c = lam * r / (r - a)
    z = (K - a * P) / (lam - a * P)
    check(
        t * lam < 1 and t * P < 8 and 1 + t * c * z / (1 - t * lam) < (60 if cube else 25),
        "Khasminskii",
    )
    check(n > 0 and worst < 0, ("sign", worst))
    print(
        "cube" if cube else "vertex",
        n,
        "max scaled signed cost",
        worst,
        "form cap",
        lam,
        flush=True,
    )


if __name__ == "__main__":
    corners(False)
    corners(True)
