"""Tests for exact recognition from one approximate description.

The small recompression oracle uses a finite candidate dictionary (all needed
subtrees), or admits every circuit. No unproved complexity-class assumption
is used to compute the answers here. A table is an integer in little-endian
truth-table order. Execute in the directory containing check_core.py.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from check_core import affine, reference, require


def shuffle(table, a, shifts):
    answer = 0
    while table:
        bit = table & -table
        i = bit.bit_length() - 1
        answer |= 1 << (i ^ (shifts[i % (1 << a)] << a))
        table ^= bit
    return answer


def exact_weight(table, length):
    # Carry into the next column is x + (x+y)(x+z), at one AND per step.
    count = used = pos = 0
    bits = [(table >> j) & 1 for j in range(length)]
    while bits:
        carry = []
        while len(bits) >= 2:
            x, y = bits.pop(), bits.pop()
            z = bits.pop() if bits else 0
            carry.append(x ^ ((x ^ y) & (x ^ z)))
            bits.append(x ^ y ^ z)
            used += 1
        count |= bits[0] << pos
        pos += 1
        bits = carry
    require(used == length - length.bit_count() and count == table.bit_count())
    return count


def pack(table, a, t):
    # Store only relative positions. 'None' signals an overflowing child.
    if a == 0:
        return [0] if table else []
    half = 1 << (a - 1)
    lo = pack(table % (1 << half), a - 1, t)
    hi = pack(table >> half, a - 1, t)
    if lo is None or hi is None or len(lo) + len(hi) > t:
        return None
    return lo + [x + half for x in hi]


def linear_maps(a, t, rng):
    # Greedily build a small family for these finite test parameters.
    todo = set(combinations(range(1 << a), min(1 << a, 2*t)))
    width = min(a, (2*t-1).bit_length() + 1)
    cells = 1 << width
    hashes = []
    for _ in range(1000):
        if not todo:
            return cells, hashes
        rows = [rng.randrange(1 << a) for _ in range(width)]
        h = [sum((((x & r).bit_count() % 2) << i) for i, r in enumerate(rows))
             for x in range(1 << a)]
        hashes.append(h)
        todo = {s for s in todo if len({h[x] for x in s}) < len(s)}
    raise ArithmeticError("greedy hash search")


def syndromes(a, t, rng):
    cells, hashes = linear_maps(a, t, rng)
    cols = [sum(1 << (j*cells + h[i]) for j, h in enumerate(hashes))
            for i in range(1 << a)]
    # A shorter exact variant for the single-error case.
    if t == 1:
        cols = [1 + 2*i for i in range(1 << a)]
    words = [0]
    for col in cols:
        words.extend([x ^ col for x in words])
    return words


def decoder(a, t, words):
    B = 1 << a
    low = {}
    for x, y in enumerate(words):
        if x.bit_count() <= t:
            require(y not in low)
            low[y] = x
    out, aliases = [], 0
    for x, y in enumerate(words):
        weight = exact_weight(x, B)
        p = pack(x, a, t)
        require((p is None) == (weight > t))
        if p is not None:
            require(sum(1 << z for z in p) == x == low[y])
        elif y in low:
            aliases += 1
        out.append(low[y] if weight <= t else None)
    return out, [low.get(y) for y in words], aliases


def nodes(e, B, L):
    while B <= L:
        mask = (1 << B) - 1
        yield B, [(e >> i) & mask for i in range(0, L, B)]
        B *= 2


def experiment(name, cls, n, a, excluded, shifts, t, rng):
    B, L = 1 << a, 1 << n
    sample = ((1 << L) - 1) ^ excluded
    good, weak, _ = decoder(a, t, syndromes(a, t, rng))
    # For the approximate learner we take the first consistent description.
    choices = defaultdict(list)
    for f in sorted(cls):
        choices[f & sample].append(f)
    allowed = defaultdict(set)
    max_error = max_load = 0
    for group in choices.values():
        for f in group:
            for g in group:
                e = shuffle(f ^ g, a, shifts)
                require(shuffle(e, a, shifts) == f ^ g)
                max_error = max(max_error, e.bit_count())
                for w, sub in nodes(e, B, L):
                    if w == B:
                        max_load = max(max_load, max(x.bit_count() for x in sub))
                    else:
                        allowed[w].update(sub)
    require(max_load <= t)

    def decide(x, dec, restrict=True):
        if x & sample not in choices:
            return "sample"
        h = choices[x & sample][0]
        e = shuffle(x ^ h, a, shifts)
        leaves = next(nodes(e, B, L))[1]
        recovered = [dec[p] for p in leaves]
        if None in recovered:
            return "leaf"
        u = sum(v << (B*j) for j, v in enumerate(recovered))
        for w, sub in nodes(u, B, L):
            if w > B and restrict and any(p not in allowed[w] for p in sub):
                return "merge"
        result = h ^ shuffle(u, a, shifts)
        return "yes" if result in cls else "root"

    counts = Counter()
    unsound = 0
    for x in range(1 << L):
        status = decide(x, good)
        counts[status] += 1
        require((status == "yes") == (x in cls))
        require((decide(x, good, False) == "yes") == (x in cls))
        unsound += decide(x, weak) == "yes" and x not in cls
    print(name, "max_error", max_error, "max_load", max_load,
          "checked", dict(counts), "false_positives_without_weight", unsound)
    return unsound


def shear_union():
    # Inspect every shear for a family of 15 sparse subsets of 16 points.
    sets = [{0, i} for i in range(1, 16)]
    count = 0
    for shifts in product(range(4), repeat=4):
        if all(len({(x >> 2) ^ shifts[x & 3] for x in S}) == 2 for S in sets):
            count += 1
    # This family is deliberately too large for capacity one.
    require(count == 0)
    row = 15
    ok = sum(all(v.bit_count() <= 1 for v in next(nodes(shuffle(row, 2, sh), 4, 16))[1])
             for sh in product(range(4), repeat=4))
    require(ok == 24)
    print("all 256 shears: row successes", ok, "overloaded family successes", count)


def main():
    rng = Random(1729)
    for a, t in [(2, 1), (3, 1), (3, 2), (4, 2), (4, 4)]:
        _, _, alias = decoder(a, t, syndromes(a, t, rng))
        print("block", 1 << a, "capacity", t, "dense aliases", alias)
    shear_union()
    cls = {x ^ y for x in reference(4, 1) for y in affine(4)}
    row, diagonal = 15, sum(1 << (5*i) for i in range(4))
    experiment("MC-MCSP[1]", cls, 4, 2, row | 32 | 1024, range(4), 1, rng)
    tiny = {0, row, 65535, row ^ 65535}
    require(experiment("four functions", tiny, 4, 2, row | diagonal, range(4), 1, rng) > 0)
    # A failed exact sampler even with the advertised description overcount.
    n, s = 10, 9
    bound = 2*(s*s + (2*n+3)*s + n+1) + 1
    require(bound < 1 << n)
    for x in range(1 << n):
        value = (1 << (1 << n)) - 1
        for j in range(n):
            col = affine(n)[1 << (j + 1)]
            if not (x >> j & 1):
                col ^= affine(n)[1]
            value &= col
        require(value == 1 << x)
    print("raw sampler at n=10, s=9: advertised", bound, "necessary", 1 << n)


if __name__ == "__main__":
    main()
