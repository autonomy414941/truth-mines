"""Replay the exceptional affine-node and type C signed-weight computations."""

from collections import deque
from itertools import product


def simply_laced(n, edges):
    g = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
    for u, v in edges:
        g[u - 1][v - 1] = -1
        g[v - 1][u - 1] = -1
    return g


SYSTEMS = [
    ("G2", [[2, -3], [-3, 6]], (1, 2), 12),
    ("F4", [[4, -2, 0, 0], [-2, 4, -2, 0], [0, -2, 2, -1], [0, 0, -1, 2]], (1, 4), 48),
    ("E6", simply_laced(6, [(1, 3), (3, 4), (4, 5), (5, 6), (2, 4)]), (1, 2), 72),
    ("E7", simply_laced(7, [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (2, 4)]), (1, 7), 126),
    ("E8", simply_laced(8, [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]), (8,), 240),
]


def root_dot(gram, a, b):
    return sum(ai * sum(gij * bj for gij, bj in zip(row, b)) for ai, row in zip(a, gram))


def reflect_root(gram, alpha, beta):
    num = 2 * root_dot(gram, alpha, beta)
    den = root_dot(gram, beta, beta)
    if den <= 0 or num % den != 0:
        raise ValueError(f"non-integral root reflection: {alpha} by {beta}")
    k = num // den
    return tuple(a - k * b for a, b in zip(alpha, beta))


def bfs_roots(gram, gens):
    seen = set(gens)
    q = deque(gens)
    while q:
        cur = q.popleft()
        for g in gens:
            nxt = reflect_root(gram, cur, g)
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    return seen


def root_to_dynkin(gram, half_diag, beta):
    out = []
    for j, dj in enumerate(half_diag):
        ip = sum(bi * gram[i][j] for i, bi in enumerate(beta))
        if ip % dj != 0:
            raise ValueError(f"non-integral Dynkin label for root {beta}")
        out.append(ip // dj)
    return tuple(out)


def make_weight_reflector(gram, half_diag, beta):
    den = root_dot(gram, beta, beta)
    beta_dyn = root_to_dynkin(gram, half_diag, beta)
    scaled_beta = tuple(bi * di for bi, di in zip(beta, half_diag))

    def reflect(wt):
        num = 2 * sum(sb * wi for sb, wi in zip(scaled_beta, wt))
        if den <= 0 or num % den != 0:
            raise ValueError(f"non-integral weight reflection: {wt} by {beta}")
        k = num // den
        return tuple(wi - k * bd for wi, bd in zip(wt, beta_dyn))

    return reflect


def bfs_orbit(start, reflectors):
    seen = {start}
    q = deque([start])
    while q:
        cur = q.popleft()
        for refl in reflectors:
            nxt = refl(cur)
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    return seen


def partition_orbit(orbit, reflectors):
    remaining = set(orbit)
    comps = []
    while remaining:
        comp = bfs_orbit(min(remaining), reflectors)
        if not comp.issubset(remaining):
            raise ValueError("subsystem component escaped remaining orbit")
        remaining -= comp
        comps.append(comp)
    return comps


def nonorth_count(half_diag, sub_roots, wt):
    scaled_wt = tuple(di * wi for di, wi in zip(half_diag, wt))
    cnt = sum(1 for beta in sub_roots if sum(bi * sw for bi, sw in zip(beta, scaled_wt)) != 0)
    if cnt % 2 != 0:
        raise ValueError(f"odd nonorthogonal root count {cnt} for {wt}")
    return cnt


REPORTED_SCORES = {
    ('G2', 1): (6, 6, 5),
    ('G2', 2): (6, 4, 5),
    ('F4', 1): (16, 16, 14, 12, 12),
    ('F4', 4): (16, 15, 14, 17, 19),
    ('E6', 1): (17, 17, 16, 16, 15, 16, 17),
    ('E6', 2): (22, 22, 23, 23, 26, 23, 22),
    ('E7', 1): (34, 37, 31, 36, 39, 36, 37, 34),
    ('E7', 7): (28, 28, 26, 26, 26, 26, 28, 28),
    ('E8', 8): (58, 55, 54, 61, 67, 60, 61, 64, 65),
}


def check_exceptional():
    for name, gram, weights, expected_roots in SYSTEMS:
        r = len(gram)
        half_diag = []
        for i in range(r):
            if gram[i][i] <= 0 or gram[i][i] % 2 != 0:
                raise ValueError(f"invalid diagonal in {name}")
            half_diag.append(gram[i][i] // 2)

        simples = [tuple(1 if j == i else 0 for j in range(r)) for i in range(r)]
        all_roots = bfs_roots(gram, simples)
        if len(all_roots) != expected_roots:
            raise ValueError(f"{name}: got {len(all_roots)} roots, expected {expected_roots}")

        max_ht = max(sum(a) for a in all_roots)
        highest = [a for a in all_roots if sum(a) == max_ht]
        if len(highest) != 1 or any(root_dot(gram, highest[0], s) < 0 for s in simples):
            raise ValueError(f"{name}: invalid highest root {highest}")
        theta = highest[0]

        simple_refls = [make_weight_reflector(gram, half_diag, s) for s in simples]
        vertex_data = []
        for i in range(r + 1):
            gens = simples if i == 0 else [s for j, s in enumerate(simples) if j != i - 1] + [theta]
            sub_roots = bfs_roots(gram, gens)
            if name == "G2" and i == 1:
                finite_only = bfs_roots(gram, simples[1:])
                if len(finite_only) != 2 or len(sub_roots) != 6:
                    raise ValueError("G2 finite deletion control failed")
            refls = [make_weight_reflector(gram, half_diag, g) for g in gens]
            vertex_data.append((i, sub_roots, refls))

        for w_idx in weights:
            fund = tuple(1 if j == w_idx - 1 else 0 for j in range(r))
            orbit = bfs_orbit(fund, simple_refls)
            print(f"{name} w{w_idx}: |W.w|={len(orbit)} theta={theta}")
            scores = []
            for i, sub_roots, refls in vertex_data:
                comps = partition_orbit(orbit, refls)
                comp_info = []
                for comp in comps:
                    counts = {nonorth_count(half_diag, sub_roots, w) for w in comp}
                    if len(counts) != 1:
                        raise ValueError(f"{name} w{w_idx} v={i}: non-constant count {counts}")
                    comp_info.append((len(comp), 1 + next(iter(counts)) // 2))
                total = sum(c for _, c in comp_info)
                scores.append(total)
            if tuple(scores) != REPORTED_SCORES[(name, w_idx)]:
                raise ValueError((name, w_idx, scores))
            print("  vertex scores:", scores)


def twice_ig_dimension(k, n):
    """Twice the complex dimension of IG(k, 2n)."""
    return k * (4 * n - 3 * k + 1)

def score_components(n, k, a):
    """Method 1: fixed set = union over i of IG(i,2a) x IG(k-i,2b)."""
    b = n - a
    return sum((twice_ig_dimension(i, a) + twice_ig_dimension(k - i, b)) // 2 + 1
               for i in range(max(0, k - b), min(a, k) + 1))

def score_weyl(n, k, a):
    """Method 2: Weyl/GKM enumeration without the product decomposition.
    Fixed points: y in {0,+-1}^n with k nonzeros (W(C_n)-orbit of e_1+..+e_k).
    Tangent weights at y: roots r with <r,y> < 0. The vertex acts by -1 on
    coordinates < a, so it fixes r iff sum(r[:a]) is even. Components are
    joined along g-trivial T-curves y -> s_r(y)."""
    roots = []
    for i in range(n):
        roots += [tuple(s * (t == i) for t in range(n)) for s in (2, -2)]
        for j in range(i + 1, n):
            for si, sj in product((1, -1), repeat=2):
                roots.append(tuple(si * (t == i) + sj * (t == j) for t in range(n)))
    pts = [y for y in product((-1, 0, 1), repeat=n) if sum(map(abs, y)) == k]
    parent, dim = {y: y for y in pts}, {}
    def find(y):
        while parent[y] != y:
            y = parent[y]
        return y
    for y in pts:
        dim[y] = 0
        for r in roots:
            ip = sum(p * q for p, q in zip(r, y))
            if ip < 0 and sum(r[:a]) % 2 == 0:
                dim[y] += 1
                rr = sum(p * p for p in r)
                z = tuple(q - 2 * ip * p // rr for p, q in zip(r, y))
                parent[find(y)] = find(z)
    comps = {}
    for y in pts:
        comps.setdefault(find(y), set()).add(dim[y])
    return (sum(min(d) + 1 for d in comps.values()),
            all(len(d) == 1 for d in comps.values()))


def check_grassmannians():
    vertices = 0
    for n in range(1, 7):
        for k in range(1, n + 1):
            values = []
            for a in range(n + 1):
                score, consistent = score_weyl(n, k, a)
                if not consistent or score != score_components(n, k, a):
                    raise ValueError(("type C fixed component enumeration", n, k, a))
                values.append(score)
                vertices += 1
            minimizers = {a for a, score in enumerate(values) if score == min(values)}
            if k == 1:
                expected = set(range(n + 1))
            elif k == n:
                expected = {n // 2, (n + 1) // 2}
            else:
                expected = {0, n}
            if minimizers != expected:
                raise ValueError(("type C equality positions", n, k, minimizers, expected))
    print("Type C signed-weight components and minimizers:", vertices, "vertex scores")


if __name__ == "__main__":
    check_exceptional()
    check_grassmannians()
