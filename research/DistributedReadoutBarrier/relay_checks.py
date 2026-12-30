"""Finite stabilizers and adversarial relay accounting, using only integers.

A candidate order seeded by the block length accelerates the deterministic
conditional-expectation search. The final certificates are verified without
depending on that order. No phase convention is needed for symplectic labels.
"""

from collections import Counter
from itertools import combinations, product
from math import comb, gcd
from random import Random


def bad_words(m, D):
    """All nonzero Pauli labels of weight below D, low half X, high half Z."""
    for k in range(1, D):
        for places in combinations(range(m), k):
            for letters in product((1, 1 << m, 1 + (1 << m)), repeat=k):
                yield sum(a << j for j, a in zip(places, letters))


def rows(vectors):
    result = {}
    for v in vectors:
        while v:
            p = v.bit_length() - 1
            if p not in result:
                result[p] = v
                break
            v ^= result[p]
    return sorted(result.items())


def residue(v, echelon):
    for p, w in reversed(echelon):
        if v >> p & 1:
            v ^= w
    return v


def dual(m, v):
    return (v >> m) | ((v & ((1 << m) - 1)) << m)


def comm(a, b):
    """Dot product modulo two, after applying dual to one operand."""
    return (a & b).bit_count() & 1


def kernel(m, T):
    piv = rows(dual(m, v) for v in T)
    for j in sorted(set(range(2*m)) - {i for i, _ in piv}):
        v = 1 << j
        for p, w in piv:
            if comm(v, w):
                v ^= 1 << p
        assert all(not comm(v, dual(m, w)) for w in T)
        yield v


def candidates(B, rng):
    masks = (rng.getrandbits(len(B)) for _ in range(64))
    for order in (masks, range(1, 1 << len(B))):
        for mask in order:
            v = 0
            for j, w in enumerate(B):
                if mask >> j & 1:
                    v ^= w
            yield v


def construct(m, D):
    # As the expectation stays below one, no active word belongs to T.
    # Each has the same conditional probability of remaining in S^perp.
    def rate(t):
        return (1 << (m+1-t))-1, (1 << (2*(m-t)))-1

    rng = Random(104729*m + D)
    active = list(bad_words(m, D))
    total = sum(comb(m, k)*3**k for k in range(1, D))
    assert len(active) == total
    p, q = rate(0)
    assert total*p < q
    T = []
    for t in range(m-1):
        p1, q1 = rate(t+1)
        B, echelon = list(kernel(m, T)), rows(T)
        assert len(B) == 2*m-t and len(echelon) == t
        for v in candidates(B, rng):
            rv = residue(v, echelon)
            if not rv:
                continue
            a = dual(m, v)
            kept = [w for w in active if not comm(a, w)]
            if len(kept)*p1*q > len(active)*p*q1:
                continue
            if any(residue(w, echelon) == rv for w in kept):
                continue
            assert len(kept)*p1 < q1
            active = kept
            T.append(v)
            p, q = p1, q1
            break
        else:
            raise AssertionError("No non-increasing extension")
    assert not active
    return T


def certify(m, D, T):
    assert len(rows(T)) == len(T) == m-1
    assert all(u < 1 << (2*m) for u in T)
    # Use a coordinate-by-coordinate syndrome table, independent of dual().
    table = [[sum(((g >> (m+j)) & 1) << i for i, g in enumerate(T)),
              sum(((g >> j) & 1) << i for i, g in enumerate(T))]
             for j in range(m)]

    def syndrome(v):
        s = 0
        while v:
            k = (v & -v).bit_length()-1
            s ^= table[k % m][k // m]
            v ^= 1 << k
        return s

    assert all(not syndrome(g) for g in T)
    for w in bad_words(m, D):
        assert syndrome(w) != 0
    syndromes = {0}
    for w in bad_words(m, (D-1)//2 + 1):
        s = syndrome(w)
        assert s not in syndromes
        syndromes.add(s)
    assert len(syndromes) == sum(comb(m, i)*3**i for i in range((D-1)//2+1))
    print("m", m, "distance at least", D, "corrected syndromes", len(syndromes))
    print("  independent generators", " ".join(f"{v:x}" for v in T))


def relay_layout(n, m, D, exhaustive=False):
    l = n//2
    assert n == 2*l+1 and m % 2 and m < l and gcd(l, n) == 1
    assert m//16 < D <= m
    # Integers 0..n-1 are hosts. Row r uses player n+r.
    # Each copy link and each three-trip relay link gets a separate name.
    endpoints = [(i, (i+l) % n) for i in range(n)]
    seats = [[(r//2+j) % n for j in range(1, m+1)] for r in range(2*n)]
    assert all(len(set(s) | set(endpoints[r//2])) == m+2 for r, s in enumerate(seats))
    copies = [(r, b) for r in range(2*n) for b in (0, 1) for _ in range(m)]
    relays = [(r, h) for r in range(2*n) for h in seats[r]]
    assert len(copies) + len(relays) == 6*m*n
    assert len(set(relays)) == len(relays)
    assert Counter(h for _, h in relays) == {i: 2*m for i in range(n)}
    assert Counter(endpoints[r//2][b] for r, b in copies) == {i: 4*m for i in range(n)}
    used = [[] for _ in range(n)]
    for r, h in relays:
        used[h].append(r)
    count = 0
    def check(attack):
        nonlocal count
        count += 1
        hosts, bad_rows, cp, rs = set(), set(), Counter(), Counter()
        for u in attack:
            if u < n:
                hosts.add(u)
            elif u < 3*n:
                bad_rows.add(u-n)
            elif u < 3*n+len(copies):
                cp[copies[u-3*n]] += 1
            else:
                r, h = relays[u-3*n-len(copies)]
                rs[r] += 1
        a, c, fp, fr = len(hosts), len(bad_rows), sum(cp.values()), sum(rs.values())
        for h in hosts:
            rs.update(used[h])  # Double counting a seat is allowed here.
        damaged = set(hosts) | {(h-l) % n for h in hosts} | {r//2 for r in bad_rows}
        damaged.update(r//2 for (r, _), k in cp.items() if 2*k >= m)
        damaged.update(r//2 for r, k in rs.items() if 2*k >= D)
        # For each undamaged pair, at least one report must reject.
        assert m*D*len(damaged) <= m*D*(2*a+c) + 2*D*fp + 2*m*(2*m*a+fr)
        assert m*len(damaged) <= 66*m*(a+c) + 32*(fp+fr)
    N = (3+6*m)*n
    for k in range(3 if exhaustive else 2):
        for attack in combinations(range(N), k):
            check(attack)
    rng = Random(n + m)
    for _ in range(300):
        # Deliberately concentrate faults on single rows, including threshold ties.
        r = rng.randrange(2*n)
        b = rng.randrange(2)
        base = 3*n+(2*r+b)*m
        relay = 3*n+4*m*n+r*m
        check([*range(base, base+rng.randrange(m+1)),
               *range(relay, relay+rng.randrange(m+1)),
               *rng.sample(range(n), rng.randrange(4))])
        check(rng.sample(range(N), rng.randrange(1, N//20+1)))
    print("cycle", n, "block", m, "players", 3*n, "links", 6*n*m, "fault sets", count)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert 48 * 17**16 < 24**16
    for m, D in [(5, 2), (11, 3), (15, 4), (17, 4), (21, 5)]:
        certify(m, D, construct(m, D))
    relay_layout(13, 5, 3, True)  # Five-qubit code in decoder_checks.py
    relay_layout(29, 11, 3)
    relay_layout(47, 21, 5)
    relay_layout(259, 127, 8)  # Guaranteed by the counting bound.


if __name__ == "__main__":
    main()
