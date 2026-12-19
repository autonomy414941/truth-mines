"""Modular rank witnesses for K4 with four auxiliaries in a single w class."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

ar = run_path(str(Path(__file__).with_name("verify-interior-sourced-k4.py")))
P, inv, trim, add, mul, scale, divrem, resultant, interpolate, evaluate = (
    ar[key] for key in (
        "P", "inv", "trim", "add", "mul", "scale", "divrem",
        "cubic_resultant", "interpolate", "evaluate",
    )
)


def check(groups, i):
    # 0 origin; 1=A, 2=B, 3=C ordinary far; 4=E auxiliary only, at A's row.
    m = [2, 3, 5, 7, 11]
    c = [sum(m[j] for j in g) % P for g in groups]
    pos = {0, i}
    opp = sorted(set(range(4)) - pos)
    needed = c[opp[0]] * c[opp[1]] * inv(c[i]) % P
    j = groups[0][0]
    m[j] = (m[j] + needed - c[0]) % P
    c[0] = needed
    assert all(m) and all(c)
    normal = [0] * 5
    for k, group in enumerate(groups):
        for j in group:
            normal[j] = (1 if k in pos else -1) * m[j] * inv(c[k]) % P
    a = 2 * normal[4] * inv(m[4]) % P
    mass_rows = [sum(m[1:]), m[1] + m[4], m[2], m[3]]
    assert a

    def at(t):
        z = [0, a, t, -((m[1] + m[4]) * a + m[2] * t) * inv(m[3]) % P]
        d = [(normal[j] - m[j] * z[j] * inv(2)) % P for j in range(4)]
        conic = sum(d[j] * z[j] - mass_rows[j] * z[j] ** 2 for j in range(4)) % P
        h = a * (t - z[3]) % P
        x = [0, h]
        y = trim([
            d[0] * a * t - mass_rows[0] * a * t * z[3],
            -t * (a - z[3]),
        ])
        g = [v * h % P for v in d]
        xy = add(x, y)
        edges = [
            (0, 1, x), (0, 2, y), (0, 3, add([g[0]], xy, -1)),
            (1, 2, add([-g[3]], xy, -1)), (1, 3, add([g[1] + g[3]], y)),
            (2, 3, add([g[2] + g[3]], x)),
        ]
        rows = [[] for _ in z]
        for j, k, u in edges:
            v = scale(mul(mul(u, u), u), (z[j] - z[k]) * inv((m[j] * m[k]) ** 2))
            rows[j] = add(rows[j], v)
            rows[k] = add(rows[k], v, -1)
        return conic, [resultant(rows[0], f) for f in rows[1:]]

    # Three products of two cubic coefficient rows; each coefficient degree <= 7.
    output = [at(t) for t in range(43)]
    conic = interpolate(v[0] for v in output)
    assert len(conic) == 3
    res = [interpolate(v[1][k] for v in output) for k in range(3)]
    for t in [43, 67, 213]:
        p, q = at(t)
        assert evaluate(conic, t) == p
        assert [evaluate(r, t) for r in res] == q
    vectors = []
    for r in res:
        for k in range(2):
            _, remainder = divrem(mul(r, [0] * k + [1]), conic)
            vectors.append((remainder + [0, 0])[:2])
    assert any(
        (v[0] * w[1] - v[1] * w[0]) % P for v, w in combinations(vectors, 2)
    ), (groups, i, m)


def main():
    partitions = [
        [(j,) for j in range(5) if j != i] for i in range(4)
    ] + [
        [pair] + [(j,) for j in range(5) if j not in pair]
        for pair in combinations(range(5), 2)
    ]
    n = 0
    for groups in partitions:
        for i in range(1, 4):
            check(groups, i)
            n += 1
    assert n == 42
    print("F_1009: conic quotient rank two in all 42 cell/sign patterns")


if __name__ == "__main__":
    main()
