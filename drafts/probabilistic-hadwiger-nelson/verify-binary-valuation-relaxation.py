"""Exact independence upper bound for the five-level binary relaxation."""
from itertools import product

def tile(weights, bit, choices):
    out = [0] * 8
    for x, mode in zip((i for i in range(8) if not (i & bit)), choices):
        y = x | bit
        a, b = weights[x], weights[y]
        out[x], out[y] = ((a, a), (b, b), (a + b, 0), (0, a + b))[mode]
    return out

def middle_table():
    bounds = [[0] * 9 for _ in range(9)]
    initial = ((0, 0, 0), (1, 1, 1), (2, 0, 2), (0, 2, 2))
    modes = list(product(range(4), repeat=4))
    for gates in product(initial, repeat=4):
        n_left = sum(s for _, _, s in gates)
        v = [z for a, b, _ in gates for z in (a, b)]
        for pattern in modes:
            w = tile(v, 2, pattern)
            row = [0] + [-100] * 8
            for x in range(4):
                a, b = w[x], w[x + 4]
                for j in range(8, 0, -1):
                    row[j] = max(row[j], row[j - 1] + a + b,
                                 row[j - 2] + 2 * max(a, b) if j >= 2 else -100)
            bounds[n_left] = [max(a, b) for a, b in zip(bounds[n_left], row)]
    return bounds

def main():
    t = middle_table()
    assert all(t[i][j] == t[j][i] for i, j in product(range(9), repeat=2))
    assert t[8][8] == 20
    bound = 4 * max(t[a][c] + t[b][8 - c] + t[8 - a][d] + t[8 - b][8 - d]
                    for a, b, c, d in product(range(9), repeat=4))
    assert bound == 168 and 6 * bound < 1024
    print("Five-level binary relaxation: independence number at most", bound)

if __name__ == "__main__":
    main()
