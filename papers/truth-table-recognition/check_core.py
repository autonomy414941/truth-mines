"""Exhaustive small tests of coordinate compression for free-XOR minimization.

Truth table bit x is the value at the point with little-endian bits x.
The reference classes use exhaustive multiplication modulo affine functions,
independently of the restriction criterion and the degree test.
"""
from functools import cache
from itertools import combinations
from math import comb
from random import Random


def require(ok, diagnostic=None):
    if not ok:
        raise ArithmeticError(diagnostic)


def span(rows):
    values = [0]
    for x in rows:
        values += [a ^ x for a in values]
    return values


@cache
def affine(n):
    columns = [sum(1 << x for x in range(1 << n) if x >> j & 1) for j in range(n)]
    return tuple(span([(1 << (1 << n)) - 1] + columns))


@cache
def normalize(n, table):
    # Zero at the origin and each coordinate vector.
    c = table & 1
    mask = c + sum((((table >> (1 << i)) & 1) ^ c) << (i + 1) for i in range(n))
    return table ^ affine(n)[mask]


@cache
def reference(n, s):
    rows = affine(n)
    if s == 0:
        return {0}
    first = {normalize(n, x & y) for x in rows for y in rows}
    if s == 1:
        return first
    require(s == 2)
    # One operand or both may use the earlier product, with any output mask.
    out = set(first)
    for g in first:
        if not g:
            continue
        for x in rows:
            h = x ^ g
            for y in rows:
                for xy in (x & y, h & y, h & (y ^ g)):
                    z = normalize(n, xy)
                    out.update((z, z ^ g))
    return out


def information(n, d):
    return [x for x in range(1 << n) if x.bit_count() <= d]


def degree_test(n, d, table):
    """Return membership and counts of high coefficients, butterfly XORs."""
    if d < 0:
        return table == 0, 1 << n, 0
    if d >= n:
        return True, 0, 0
    half = 1 << (n - 1)
    lo, hi = table & ((1 << half) - 1), table >> half
    a, u, v = degree_test(n - 1, d, lo)
    b, w, z = degree_test(n - 1, d - 1, lo ^ hi)
    return a and b, u + w, v + z + half


def low_part(n, d, table):
    """Interpolate using only coordinates of weight at most d."""
    points = information(n, d)
    coeff = {x: (table >> x) & 1 for x in points}
    for i in range(n):
        for x in points:
            if x >> i & 1:
                coeff[x] ^= coeff[x ^ (1 << i)]
    return sum((sum(coeff[t] for t in points if x & t == t) % 2) << x
               for x in range(1 << n))


@cache
def shifts(n, delta):
    return tuple((x, x ^ delta) for x in range(1 << n))


@cache
def low_shifts(n, d, delta):
    return tuple((x, y) for x, y in shifts(n, delta) if x.bit_count() <= d)


def is_constant_shift(n, f, d, delta):
    c = (f ^ (f >> delta)) & 1
    return all((((f >> x) ^ (f >> y)) & 1) == c for x, y in low_shifts(n, d, delta))


def solve(n, s, table):
    d = s + 1
    valid, checks, xor = degree_test(n, d, table)
    require(checks == (1 << n) - sum(comb(n, i) for i in range(min(n, d) + 1)))
    require(xor <= (d + 1) * (1 << n))
    if not valid:
        return False, 0
    t = low_part(n, d, table)
    require(t == table)
    r = min(n, 2 * s)
    for coords in combinations(range(n), r):
        pts = span([1 << i for i in coords])
        offsets = {}
        for i in set(range(n)) - set(coords):
            v = next((p for p in pts if is_constant_shift(n, t, d, p ^ (1 << i))), None)
            if v is None:
                break
            offsets[i] = v
        else:
            for x in range(1 << n):
                z, b = x, 0
                for i, v in offsets.items():
                    if x >> i & 1:
                        delta = v ^ (1 << i)
                        z ^= delta
                        b ^= (t ^ (t >> delta)) & 1
                require(z in pts and (((t >> z) ^ (t >> x)) & 1) == b)
            restriction = sum(((t >> x) & 1) << j for j, x in enumerate(pts))
            return normalize(r, restriction) in reference(r, s), len(offsets)
    return False, 0


def dictionary(n, keys):
    # Exhaustive greedy binary linear hash for tiny dictionaries. Codewords are
    # stored as (valid flag, exact key). No promises on lookups outside keys.
    left = set(keys)
    rounds = []
    while left:
        size = len(left)
        pairs = list(combinations(left, 2))
        masks = []
        for _ in range(1 + (size - 1).bit_length()):
            def collide(m):
                return [(x, y) for x, y in pairs if ((x ^ y) & m).bit_count() % 2 == 0]
            mask = min(range(1 << n), key=lambda m: len(collide(m)))
            masks.append(mask)
            pairs = collide(mask)
        bad = {x for pair in pairs for x in pair}
        require(len(bad) * 2 <= size)
        good = left - bad
        store = {hash_word(masks, x): x for x in good}
        require(len(store) == len(good))
        rounds.append((masks, store))
        left = bad
    for x in range(1 << n):
        found = any(store.get(hash_word(masks, x)) == x for masks, store in rounds)
        require(found == (x in keys))


def hash_word(masks, x):
    return sum(((x & m).bit_count() % 2) << j for j, m in enumerate(masks))


def main():
    for n in range(5):
        for s in range(3):
            ref = reference(n, s)
            ok = 0
            for t in range(1 << (1 << n)):
                got, _ = solve(n, s, t)
                require(got == (normalize(n, t) in ref), (n, s, t))
                ok += got
            print(f"n={n} s={s} yes={ok}/{1 << (1 << n)}")
    rng = Random(902)
    ref = reference(5, 2)
    require(len(ref) == 28304)
    # Include many low-degree NO instances and YES instances whose nonlinear
    # coordinates need not be consecutive.
    cols = [affine(5)[1 << (1 + i)] for i in range(5)]
    mono = [a & b for a, b in combinations(cols, 2)]
    mono += [a & b & c for a, b, c in combinations(cols, 3)]
    trials = rng.sample(sorted(ref), 1000)
    for _ in range(1000):
        x = 0
        for a in mono:
            if rng.randrange(2):
                x ^= a
        trials.append(x)
    yes = 0
    for q in trials:
        got, _ = solve(5, 2, q ^ rng.choice(affine(5)))
        require(got == (q in ref))
        yes += got
    print(f"n=5 s=2 classes={len(ref)} sampled_yes={yes}/{len(trials)}")
    for keys in range(256):
        dictionary(3, {x for x in range(8) if keys >> x & 1})
    for _ in range(40):
        dictionary(7, set(rng.sample(range(128), rng.randrange(50))))
    print("296 dictionaries checked with every query")


if __name__ == "__main__":
    main()
