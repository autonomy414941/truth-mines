"""Exact mask arithmetic for n=20 and the multiplicity-ten pipeline."""
from math import comb

P = 19
N = 20


def initial_mask(mask):
    """Recover a_k/19 mod 19 for k=2,...,18 by descending Hasse."""
    g = [0] * (N + 1)
    for k in range(18, 1, -1):
        if k < 10 or mask & (1 << (k - 10)):
            q, r = divmod(comb(N, k), P)
            assert r == 0
            g[k] = (-q - sum(comb(j, k) * g[j]
                             for j in range(k + 1, 19))) % P
    return g


def h_residue(g, k):
    q, r = divmod(comb(N, k), P)
    assert r == 0
    return (q + sum(comb(j, k) * g[j] for j in range(k, 19))) % P


def exact_centered(mask):
    a = [0] * (N + 1)
    a[N] = 1
    for k in range(18, 1, -1):
        if k < 10 or mask & (1 << (k - 10)):
            a[k] = -sum(comb(j, k) * a[j] for j in range(k + 1, 21))
    a[1] = -1 - sum(a[2:19])
    return a


def main():
    deep, shallow = {}, {}
    for mask in range(512):
        g = initial_mask(mask)
        if (1 + sum((j - 1) * g[j] for j in range(2, 19))) % P:
            continue
        H = [h_residue(g, k) for k in range(10, 19)]
        m = next((i for i, x in enumerate(H) if x), 9)
        (deep if m else shallow)[mask] = m
    assert sorted(shallow) == [74,114,116,130,146,164,184,260,304,306,
                               320,324,390,398,506,508]
    assert deep == {45:1,71:3,99:2,111:4,181:1,275:2,281:1,397:1}
    for mask in sorted(shallow | deep):
        A = exact_centered(mask)
        h1 = sum(k * q for k, q in enumerate(A))
        assert h1 != 0
        print(f"mask={mask:3d} m={(deep | shallow)[mask]} center_defect={h1}")
    print("PASS: all 512 residues, 24 surviving masks, no center-only witness pattern")


if __name__ == "__main__":
    main()
