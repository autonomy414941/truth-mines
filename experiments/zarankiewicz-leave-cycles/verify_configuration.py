"""Exclude a rectangle-free 33 by 33 matrix with all line sums six.

Enumerate leave cycle partitions, quotient matrices, and all their lifts.
See README.md for the completeness argument. No external solver or data.
"""

from functools import cache
from itertools import combinations, product
from math import gcd, lcm


def partitions(n, least=3):
    """Cycle lengths in nondecreasing order."""
    if n == 0:
        yield ()
    for a in range(least, n + 1):
        for rest in partitions(n - a, a):
            yield (a,) + rest


def quotient_rows(lengths, a, remaining, moment, prefix=()):
    """Block row sums u with column sums v = au/b and prescribed sum of uv."""
    if remaining == 0:
        if moment == 0:
            yield prefix + (0,) * (len(lengths) - len(prefix))
        return
    if moment < 0 or len(prefix) == len(lengths):
        return
    b = lengths[len(prefix)]
    for u in range(remaining + 1):
        v, remainder = divmod(a * u, b)
        if remainder:
            continue
        # The block repeats after b rows. Repetition in two blocks
        # would give a rectangle as well.
        if u > 1 and b % a:
            continue
        if u and any(w and lcm(b, c) % a for c, w in zip(lengths, prefix)):
            continue
        yield from quotient_rows(lengths, a, remaining - u, moment - u * v, prefix + (u,))


def quotients(lengths, choices, previous=()):
    """Sort both rows and columns lexicographically within equal lengths."""
    i = len(previous)
    if i == len(lengths):
        yield previous
        return
    a = lengths[i]
    for row in choices[a]:
        if i and lengths[i - 1] == a and row > previous[-1]:
            continue
        if any(lengths[j - 1] == lengths[j] and row[j - 1] < row[j]
               and all(old[j - 1] == old[j] for old in previous)
               for j in range(1, len(row))):
            continue
        col = tuple(a * u // b for u, b in zip(row, lengths))
        if any(sum(w * v for w, v in zip(old, col)) != a for old in previous):
            continue
        yield from quotients(lengths, choices, previous + (row,))


def candidates(k):
    for lengths in partitions(k * (k - 1) + 3):
        choices = {a: list(quotient_rows(lengths, a, k, a + k - 3)) for a in set(lengths)}
        if all(choices.values()):
            for quotient in quotients(lengths, choices):
                yield lengths, quotient


@cache
def blocks(a, b, u, normalize):
    """Each block is stored as a tuple of a row masks of width b."""
    if not u:
        return ((0,) * a,)
    g = gcd(a, b)
    size, remainder = divmod(u * g, b)
    if g % 2 == 0 or remainder:
        raise ValueError(f"Unsupported nonzero block {(a, b, u)}")
    out = []
    for support in combinations(range(g), size):
        if normalize and 0 not in support:
            continue
        # Adjacent columns are unjoined. Repeated ordered differences
        # would give two intersections with a nontrivial row translate.
        diffs = {(x - y) % g for x in support for y in support if x != y}
        if 1 in diffs or len(diffs) != size * (size - 1):
            continue
        if normalize and any(tuple(sorted((x - y) % g for x in support)) < support
                             for y in support):
            continue
        for sign in ((1,) if normalize else (1, -1)):
            out.append(tuple(sum(1 << c for c in range(b) if (c - sign * r) % g in support)
                             for r in range(a)))
    return tuple(out)


def lift(lengths, quotient, i=0, rows=(), seen=frozenset()):
    """Return one completion, or None after exhausting the entire subtree."""
    if i == len(lengths):
        return rows
    row = quotient[i]
    touched = {j for j, u in enumerate(row) if u}
    # Orient this row cycle at one already used column cycle. Then
    # independently orient every column cycle encountered for the first time.
    pivot = min(seen & touched, default=None)
    choices = [blocks(lengths[i], b, u, j == pivot or j not in seen)
               for j, (b, u) in enumerate(zip(lengths, row))]
    offsets = [sum(lengths[:j]) for j in range(len(lengths))]
    for strip in product(*choices):
        new = tuple(sum(mask << d for mask, d in zip(line, offsets)) for line in zip(*strip))
        if any((x & y).bit_count() > 1 for x, y in combinations(new, 2)):
            continue
        if any((x & y).bit_count() != 1 for x in new for y in rows):
            continue
        witness = lift(lengths, quotient, i + 1, rows + new, seen | touched)
        if witness is not None:
            return witness
    return None


def check_positive(k, lengths):
    """Recover a smaller configuration and test the original incidence conditions."""
    n = k * (k - 1) + 3
    for shape, quotient in candidates(k):
        if shape != lengths:
            continue
        rows = lift(shape, quotient)
        if rows is None:
            continue
        if (len(rows) != n or any(x.bit_length() > n or x.bit_count() != k for x in rows)
                or any(sum((x >> j) & 1 for x in rows) != k for j in range(n))
                or any((x & y).bit_count() > 1 for x, y in combinations(rows, 2))):
            raise ValueError(f"Invalid positive control {rows}")
        return
    raise ValueError(f"Missing positive control for k={k}, lengths={lengths}")


def main():
    check_positive(3, (9,))
    check_positive(4, (3,) * 5)
    shapes = []
    for lengths, quotient in candidates(6):
        shapes.append(lengths)
        witness = lift(lengths, quotient)
        if witness is not None:
            raise ValueError(f"Surviving matrix at {lengths}: {witness}")
        print(f"Excluded {lengths} with quotient {quotient}")
    if shapes != [(3,) * 11, (3, 15, 15), (11, 11, 11), (33,)]:
        raise ValueError(f"Unexpected quotient list {shapes}")
    print("No rectangle-free matrix of order 33 has all row and column sums six.")


if __name__ == "__main__":
    main()
