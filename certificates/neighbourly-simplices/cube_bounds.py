"""Counting bounds for the largest-column cubes of a triangle-free neighbourly k-code.

Fix R words and a cube (a, b): the largest mixed column has sides a >= b, so
every mixed column has at most t = a + b bits and sides of at most
min(side, t - 1) bits, where side bounds the size of a triangle-free
(k-1)-code.  The mixed columns cover every pair of words exactly once, a
column with sides a', b' covers a'b' pairs, and the column sizes add up to at
most kR.  The script finds the largest number of mixed columns that can cover
the C(R, 2) pairs under these limits.  A cube is excluded when no number of
columns works, or when the largest number is below R - 1, the least number of
complete bipartite graphs that partition the edges of K_R (Graham-Pollak).

    python3 cube_bounds.py k R side
"""
import sys


def max_columns(R, k, a, b, side):
    t = a + b
    side = min(side, t - 1)
    gain = {}
    for s in range(2, t + 1):
        splits = [x * (s - x) for x in range(max(1, s - side), min(side, s - 1) + 1)]
        if splits:
            gain[s] = max(splits)
    need, budget = R * (R - 1) // 2 - a * b, k * R - t
    # cover[n][e]: the most pairs that n further columns with e bits in total can cover
    cover = [[-1] * (budget + 1) for _ in range(budget // 2 + 2)]
    cover[0][0] = 0
    best = None
    for n in range(budget // 2 + 1):
        for e in range(budget + 1):
            if cover[n][e] < 0:
                continue
            if cover[n][e] >= need:
                best = n
            for s, g in gain.items():
                if e + s <= budget:
                    cover[n + 1][e + s] = max(cover[n + 1][e + s], cover[n][e] + g)
    return None if best is None else best + 1


def cubes(k, R, side):
    """Yield (a, b, N, reason): N is the column bound, or None with the reason for exclusion."""
    for a in range(1, side + 1):
        for b in range(1, a + 1):
            N = max_columns(R, k, a, b, side)
            if N is None:
                yield a, b, None, "pairs"
            elif N < R - 1:
                yield a, b, None, "graham-pollak"
            else:
                yield a, b, N, ""


def main():
    k, R, side = map(int, sys.argv[1:4])
    for a, b, N, reason in cubes(k, R, side):
        print(a, b, N if N is not None else "excluded", reason)


if __name__ == "__main__":
    main()
