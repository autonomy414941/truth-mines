"""Open charged second and fourth moment prices by parity for fixed ends."""

from bellprice import P, step, bit, sym, faces, Counter, check
from belllayer import full, Q, sqrt, up, real, enclose, I, q
from functools import lru_cache


@lru_cache(None)
def words(n=12):
    z = (0, 0)
    y = (1, 1)
    edge = {(x, step(x, i)): bit(x, i) for x in P for i in (0, 1)}
    edge.update({(t, s): p for (s, t), p in edge.items()})
    fan = {x: [(a, edge[x, a]) for a in P if (x, a) in edge] for x in P}
    walks = [Counter() for _ in range(n + 1)]
    cycles = [Counter() for _ in range(n + 1)]

    def visit(a, b, k, lead, mask):
        if b == y:
            walks[k][mask] += 1
        if b == z and a != lead and lead == (1, 0):
            cycles[k][mask] += 1
        if k < n:
            for c, p in fan[b]:
                if c != a:
                    visit(b, c, k + 1, lead, mask ^ p)

    for a, e in fan[z]:
        visit(z, a, 1, a, e)
    log = {}
    closed = {0: Counter({0: 1})}
    opened = {}
    for k in range(2, n + 1, 2):
        log[k] = Counter()
        for m, c in cycles[k].items():
            for r in sym(m):
                log[k][r] += c
        # 128 images, two per starting directed edge
        U = Counter()
        for d in range(4, k + 1, 2):
            for r, c in log[d].items():
                for l, b in closed[k - d].items():
                    U[r ^ l] += c * b
        check(all(a % k == 0 for a in U.values()), "loop weights")
        closed[k] = Counter({m: c // k for m, c in U.items()})
        if k <= 10:
            W = Counter()
            for d in range(2, k + 1, 2):
                for r, c in walks[d].items():
                    for l, b in closed[k - d].items():
                        W[r ^ l] += c * b
            opened[k] = W
    check(
        [sum(closed[j].values()) for j in range(4, 13, 2)]
        == [96, 512, 8208, 71424, 803616],
        "cycle totals",
    )
    check([sum(opened[j].values()) for j in (2, 4)] == [2, 12], "path totals")
    return closed, opened


@lru_cache(None)
def paircounts(k):
    a = words()[1][k]
    b = Counter()
    for i, c in a.items():
        for j, e in a.items():
            if j > i:
                continue
            r = faces.get(i ^ j)
            if r is not None:
                b[r, min(c, e), c * e] += 1 if i == j else 2
    print("open", k, len(a), sum(a.values()), flush=True)
    return b


def envelope(j):
    h = Q(j, 100)
    H = real(h)
    z = 2 * I(H, 1) / H
    y = I(2 * H, 1) / H
    a, b = [enclose((y + s) / (2 * z * z)) for s in (1, -1)]
    v = enclose(q(2 * H))
    d = [
        up(
            a**i * b ** (16 - i)
            + b**i * a ** (16 - i)
            + 2 * ((a + b) * v / 2) ** 16 / (1 - v**16)
        )
        for i in range(17)
    ]
    x = enclose(q(H))
    lam = max(
        [enclose(i * (I(H, i + 1) / I(H, i)) ** 2) for i in (1, 2, 3)]
        + [4 * (h / 10) ** 2]
    )
    D = up((a + b) ** 16 / (1 - v**16))
    return d, x, lam, D


def source(j):
    d, x, v, D = envelope(j)
    # Nonbacktracking Green function at fixed corner endpoints, in Fourier space.
    W = (
        (1 - v * v)
        * sum(
            (u * w) / (1 - 2 * v * (u + w) + 3 * v * v)
            for r, u in enumerate([1, 0, -1, 0])
            for s, w in enumerate([1, 0, -1, 0])
        )
        / 16
    )
    path = words()[1]
    B = up(4 * (full(v) * W - 2 * v**2 - 12 * v**4))
    tail = B
    hs = 0
    op = 0
    const = 0
    m = next(iter(path[2]))
    for k in [6, 8, 10]:
        V = v**k
        U = (x * j / 400) ** k

        @lru_cache(None)
        def one(i, c, p):
            return 4 * d[i] * min(U * c, V * sqrt(Q(p)))

        h = sqrt(sum(one(i, c, p) * n for (i, c, p), n in paircounts(k).items()))
        hs += h
        if k <= 8:
            A = tuple(path[k].items())

            @lru_cache(None)
            def ent(i, c, p):
                return int(10**16 * sqrt(one(i, c, p)))

            matrix = [
                [
                    (l, ent(faces[i ^ t], min(c, b), c * b))
                    for l, (t, b) in enumerate(A)
                    if i ^ t in faces
                ]
                for i, c in A
            ]
            w = [10**16] * len(A)
            for it in range(7):
                z = [sum(w[l] * a for l, a in row) for row in matrix]
                h = min(h, up(max(Q(r, 10**16 * b) for r, b in zip(z, w))))
                ymax = max(z)
                w = [1 + 10**16 * r // ymax for r in z]
        op += h
        const += sum(
            2 * sqrt(c * V * d[faces[t ^ m]])
            for t, c in path[k].items()
            if t ^ m in faces
        )
        tail -= 4 * v**k * sum(path[k].values())
    check(tail > 0, "tail")
    hs += sqrt(tail * D)
    op += sqrt(tail * D)
    const += sqrt(tail * D)
    Y = up(
        sum(
            x ** max(6, l) * sum(d[i] * n for (k, i), n in sums(m).items() if k == l)
            for l in range(33)
        )
    )
    g = sum(n * sqrt(d[faces[m ^ t]]) / 2 for t, n in path[4].items() if m ^ t in faces)
    print(
        "source",
        j,
        *[round(float(p), 8) for p in [B, Y, g, sqrt(B * D), hs, op, const, tail]],
        flush=True,
    )
    return x, d[0], sqrt(B * D), hs, op, const, Y, g


@lru_cache(None)
def sums(m):
    return Counter(((w ^ m).bit_count(), i) for w, i in faces.items())


def openprice(j):
    x, d0, row, hs, op, const, Y, g = source(j)
    R, r, K, n, N, u, z = map(
        Q,
        (
            "1.262905 .017279 5.551 142.60 211576 .006535 6.984"
            if j == 119
            else "1.288291 .018462 6.242 147.30 229896 .007219 7.148"
        ).split(),
    )
    L = 1 + 64 * Q(".281366") ** 6
    M = 2 * x + 2 * x**15 / (1 - x**15)
    m = 2 * x * x + 2 * x**14 / (1 - x**14)
    G = Q("1.000006")
    P = G + M * M
    V = 1 + sqrt(d0 - 1)
    e = (
        sqrt(2)
        * (x**4 * M * sqrt(16 * G) + x**6 * m * sqrt(32 * z) + u)
        / (L * (1 - r))
    )

    def combine(a, b):
        return up(64 * (a * a + b * b / 3))

    h = 6 * x**4 * V + 2 * hs
    a = (x * x * sqrt(16 + 8 * M * M + P * P) / 2 + h) / L
    b = (x * x * sqrt(8 * P + 8 * M * M) / 2 + h) / L
    H = combine(a, b)
    cost = x**4 * g * sqrt(V) + 2 * sqrt(Y * op)
    p = (x * x * sqrt(4 + 2 * M * M + M * M * P / 4) + cost) / L + e * a
    s = (x * x * sqrt(P + 3 * M * M) + cost) / L + e * b
    alpha = combine(p, s)
    beta = up(
        Q(256, 3)
        * ((x * x * (2 + M) + 2 * x**4 * g + 2 * min(row, const)) / L + 2 * e * sqrt(R))
        ** 2
    )
    rho = up(
        Q(256, 3)
        * ((2 * x * x * (1 + sqrt(P) / 2) + 12 * x**4 * sqrt(V) + 2 * row) / L) ** 2
    )
    F = R**2 * N / L**2
    h2 = K * sqrt(N) / L**2
    lead = sqrt(R**3 * N) / L
    G = min(F, (R**2 * n / L**2) ** 2 + 2 * r * lead**2 + r**2 * h2**2)
    c = sqrt(F * G)
    a = min(
        F,
        sqrt(sqrt(N / L**2)) ** 3
        * (R * sqrt(sqrt(R)) * sqrt(alpha * beta) + r * R * sqrt(rho * K * H)),
    )
    b = min(
        c,
        sqrt(sqrt(N / L**2)) ** 3
        * (
            R**2 * sqrt(sqrt(R)) * alpha
            + sqrt(K * R**2 * (H + alpha) * (2 * r * alpha + r * r * H))
        ),
    )
    adj = min(c, alpha * H * lead + r * h2 * H * H)
    opp = min(c, h2 * (alpha**2 + r * H * H))
    y = min(G, H**4)
    T = sqrt(sqrt(28 * F + 32 * a + 16 * b + 12 * G + 96 * adj + 48 * opp + 24 * y))
    print(
        "closing",
        j,
        *[
            round(float(i), 5)
            for i in [H, alpha, beta, rho, F, G, a, b, adj, opp, y, T]
        ],
        flush=True,
    )
    return T


if __name__ == "__main__":
    for j in [119, 120]:
        openprice(j)
