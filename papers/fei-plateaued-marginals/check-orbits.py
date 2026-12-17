"""Finite integer checks of the identities in all-orbits.md."""
from itertools import combinations, product


def correlations(seq):
    return tuple(
        sum(seq[x] * seq[x ^ t] for x in range(len(seq)) if x < (x ^ t))
        for t in range(1, len(seq))
    )


def flip(seq, *positions):
    return tuple(-v if i in positions else v for i, v in enumerate(seq))


def main():
    identities = 0
    for n in (4, 8):
        for seq in product((-1, 1), repeat=n):
            base = correlations(seq)
            if any((x - base[0]) % 4 for x in base):
                raise ValueError("residue mismatch")
            for i, j in combinations(range(n), 2):
                first = correlations(flip(seq, i))
                second = correlations(flip(seq, j))
                both = correlations(flip(seq, i, j))
                for t, (a, b, c, d) in enumerate(
                    zip(base, first, second, both), 1
                ):
                    expected = 4 * seq[i] * seq[j] if t == (i ^ j) else 0
                    if d - b - c + a != expected:
                        raise ValueError("incorrect localized change")
                    identities += 1
    bounds = 0
    for seq in product((-1, 1), repeat=4):
        a = sum(seq)
        for t in range(1, 4):
            b = sum(v * (-1) ** ((x & t).bit_count() % 2)
                    for x, v in enumerate(seq))
            if b**4 > 16 + 60 * (a - 2)**2 or b**6 > 4**6:
                raise ValueError("orbit moment bound failed")
            bounds += 1
    print(f"{identities:,} correlation identities and {bounds} orbit bounds verified")


if __name__ == "__main__":
    main()
