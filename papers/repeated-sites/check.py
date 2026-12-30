"""Finite checks for repeated-sites. Run with ordinary Python 3, no dependencies.

The two paths for a polynomial coefficient are independent. One uses a sparse
commutative polynomial. The other first expands into ordered multiplication
trees over the ring of repeated positions and then sums assignments by packets.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product, permutations
from math import comb, factorial, prod


def partitions(n, lo=1):
    if n == 0:
        yield ()
    for first in range(lo, n+1):
        for tail in partitions(n-first, first):
            yield (first,) + tail


def cut_checks():
    """Maximize AFTER observing the cut. Work throughout in half-units."""
    cases = 0
    naive = None
    for d in range(2, 11):
        for shape in partitions(d):
            m = len(shape)
            for a in (1, 2, 3, 5):
                scores = Counter()
                for weights in product(*(range(t+1) for t in shape)):
                    k = sum(weights)
                    count = prod(comb(t, z) for t, z in zip(shape, weights))
                    # For centre flag c take the best supplier flag separately.
                    best = min(d, 2*k) - min(
                        sum(min(2*z + a*c, t + a*(1-c)) for t, z in zip(shape, weights))
                        for c in (0, 1))
                    scores[k] += count * best
                    if d <= 6:
                        slow = min(d, 2*k) - min(
                            sum((t if b else 2*z) + a*(b != c)
                                for t, z, b in zip(shape, weights, flags))
                            for c in (0, 1) for flags in product(range(2), repeat=m))
                        assert best == slow
                for k, total in scores.items():
                    gain = F(total, 2*comb(d, k))
                    assert 0 <= gain <= F(d, 8*a)
                    assert 4*gain**2 <= d*m
                    if gain and naive is None:
                        naive = d, shape, k, a, gain
                    cases += 1
    assert naive is not None
    print("adaptive cut means", cases, "first positive mean", naive)


def palette_checks():
    cases = 0
    for b in range(1, 22):
        for k in range(1, b+1):
            for counts in partitions(k):
                l = len(counts)
                # Presence rule, exact squared distances.
                sq = F(l, b*b)
                assert sq <= F(1, b)
                assert 0 <= 1-F(2, b)+sq <= (1-F(1, 2*b))**2
                # Normalized histogram. Test the tangent inequality without roots.
                V = sum(t*t for t in counts)
                assert V >= k and k*V >= k*k
                assert 4*V >= 4*k  # <S,y> = sqrt(V/k) >= 1
                cases += 1
    # At two identical colours the unscaled centroid has length 1.
    assert F(2**2, 2**2) > F(1, 2)
    print("colour histograms", cases)


@cache
def chops(t, m):
    """Return the component of each slot and the number of cuts.
    The shape is () for a slot, (l,r) for a split. -1 denotes the open root.
    """
    if not t:
        tags, cuts = (-1,), 0
    else:
        l, u = chops(t[0], m)
        r, v = chops(t[1], m)
        tags = l + tuple(j+u if j >= 0 else -1 for j in r)
        cuts = u+v
    n = tags.count(-1)
    if n >= m:
        tags = tuple(cuts if j < 0 else j for j in tags)
        cuts += 1
    assert max(Counter(tags).values()) <= 2*m
    assert tags.count(-1) < m
    assert tags.count(-1) + cuts*m <= len(tags)
    return tags, cuts


@cache
def shapes(n):
    if n == 1:
        return ((),)
    return tuple((a, b) for k in range(1, n) for a in shapes(k) for b in shapes(n-k))


def shape_checks():
    total = 0
    for n in range(1, 11):
        assert len(shapes(n)) == comb(2*n-2, n-1)//n
        for tree in shapes(n):
            for m in range(1, n+1):
                chops(tree, m)
                total += 1
    print("ordered tree cuts", total)


def subwords(counts):
    if not sum(counts):
        yield ()
        return
    for i, t in enumerate(counts):
        if t:
            left = list(counts)
            left[i] -= 1
            for rest in subwords(tuple(left)):
                yield (i,) + rest


def packet_sum(leaf_weights, tree, colours, m, audit):
    """Use simultaneous subset packets, permitting all inconsistent choices
    before checking each colour. No enumeration of global bijections here.
    """
    tags, _ = chops(tree, m)
    n = len(colours)
    assert len(tags) == n
    groups = tuple(tuple(i for i, c in enumerate(colours) if c == j)
                   for j in range(max(colours)+1))
    total = 0
    for profile in subwords(tuple(map(len, groups))):
        sites = defaultdict(set)
        for i, j in enumerate(tags):
            sites[j].add(profile[i])
        # Multiple connected components can coincide. Keep only the site.
        address = tuple(tuple(sorted(sites[j])) for j in tags)
        used = tuple(sorted(set(address)))
        value = 1
        for c, positions in enumerate(groups):
            slots = [tuple(i for i, tag in enumerate(address) if tag == u and profile[i] == c)
                     for u in used]
            widths = [comb(len(positions), len(row)) for row in slots]
            assert prod(widths) <= (3*len(used))**len(positions)
            packets = []
            for row in slots:
                if not row:
                    continue
                packets.append([
                    (sum(1 << p for p in U),
                     sum(prod(leaf_weights[i][p] for i, p in zip(row, perm))
                         for perm in permutations(U)))
                    for U in combinations(positions, len(row))])
            subtotal = 0
            for choice in product(*packets):
                union = 0
                for mask, _ in choice:
                    union |= mask
                # Total sizes add to |positions|. Coverage implies disjointness.
                if union.bit_count() == len(positions):
                    subtotal += prod(v for _, v in choice)
                else:
                    audit["inconsistent"] += 1
            value *= subtotal
        total += value
        audit["profiles"] += 1
    return total

def circuit(add, mul, aff):
    """One shared product feeds both sides of a square and a later sum."""
    A, B, C = aff
    P = mul(A, B)
    Q = mul(P, P)
    S = add(P, C, -1)
    T = mul(add(Q, A, 1), add(S, B, 1))
    return add(mul(T, add(P, C, 1)), mul(Q, S), -1)


def add(u, v, sign):
    a = Counter(u)
    for term, val in v.items():
        a[term] += sign * val
    return {t: a[t] for t in a if a[t]}


def unit(n, i):
    return tuple(int(j == i) for j in range(n))


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def direct(rows, h):
    """Ordinary polynomial with the d selected variables, all others zero."""
    d = len(rows[0])-1
    aff = [{unit(d, i): a for i, a in enumerate(row) if a} for row in rows]

    def mul(u, v):
        ans = Counter()
        for t, x in u.items():
            for r, y in v.items():
                if sum(t) + sum(r) <= d+h:
                    ans[plus(t, r)] += x*y
        return ans

    return {k: v for k, v in circuit(add, mul, aff).items()
            if min(k) >= 1 and v and sum(k) <= d+h}


def grouped(rows, h, audit):
    """Preserve exactly the powers at the repeated positions.
    The coefficient ring may have nonzero constant terms.
    """
    d = len(rows[0])-1
    answers = {}
    for count in range(h+1):
        for D in combinations(range(d), count):
            P = tuple(i for i in range(d) if i not in D)
            n = len(P)
            colours = tuple(i % min(3, n) for i in range(n))
            empty = (0,)*count
            aff = []
            for j, row in enumerate(rows):
                a = {((), (j,), empty): 1, (None, (), empty): row[-1]}
                for i, p in enumerate(D):
                    a[None, (), unit(count, i)] = row[p]
                aff.append(a)

            def mul(u, v):
                ans = Counter()
                for (t, e, r), x in u.items():
                    for (s, f, a), y in v.items():
                        if len(e)+len(f) > n or sum(a)+sum(r) > count+h:
                            continue
                        tree = s if t is None else t if s is None else (t, s)
                        ans[tree, e+f, plus(r, a)] += x*y
                return ans

            @cache
            def weight(tree, leaf):
                W = tuple(tuple(rows[j][p] for p in P) for j in leaf)
                val = packet_sum(W, tree, colours, 2, audit)
                if n <= 5:
                    assert val == sum(prod(W[i][p] for i, p in enumerate(perm))
                                      for perm in permutations(range(n)))
                return val

            parts = Counter()
            for (tree, e, r), x in circuit(add, mul, aff).items():
                if x and len(e) == n and all(a >= 2 for a in r):
                    target = [1]*d
                    for i, p in enumerate(D):
                        target[p] = r[i]
                    parts[tuple(target)] += x * weight(tree, e)
            answers.update({k: val for k, val in parts.items() if val})
    return answers


def circuit_checks():
    audit = Counter()
    for n in range(2, 9):
        # A longer independent test with signed entries, including placement
        # choices that depend jointly on many slots.
        W = tuple(tuple((i*i+3*j+2*i*j+2) % 7-3 for j in range(n)) for i in range(n))
        t = shapes(n)[len(shapes(n))//2]
        value = sum(prod(W[i][p] for i, p in enumerate(perm))
                    for perm in permutations(range(n)))
        for m in (1, 2, 3):
            assert value == packet_sum(W, t, tuple(i % 3 for i in range(n)), m, audit)
    for d in (4, 5, 6):
        for seed in range(3):
            rows = tuple(tuple(((i+1)*(j+3)+i*i+seed*j+seed+1) % 5-2
                               for j in range(d+1)) for i in range(3))
            reference = direct(rows, 2)
            actual = grouped(rows, 2, audit)
            assert reference == actual
            audit["coefficients"] += 1 + d + comb(d+1, 2)
            audit["nonzero"] += len(actual)
            for h in (0, 1, 2):
                v = sum(x for k, x in actual.items() if sum(k) <= d+h)
                for p in (2, 3, 5, 17):
                    audit["residue sums"] += 1
                    if v and not v % p:
                        audit["vanishing residues"] += 1
    assert audit["vanishing residues"] > 0 and audit["inconsistent"] > 0
    # The all-ones two-slot coefficient is 2, zero in characteristic two.
    # Forgetting the permutation sum or dividing by 2 loses the identity.
    assert packet_sum(((1, 1), (1, 1)), ((), ()), (0, 0), 2, audit) == 2
    print("circuit and subset packets", dict(sorted(audit.items())))


def pruning_checks():
    for w in range(9, 16):
        a = 16
        d = 2**w
        u = (d+w-1)//w+a
        assert 0 < u < d//4
        total = comb(d, d//2)//2
        kept = comb(d//2, d//4+u)**2
        assert 0 < kept < total < 2**(w*(2*u-a))
        # Check the coefficient for unordered groups against every hypergeometric class.
        if w <= 11:
            pairs = sum(comb(d//2, d//4+v)**2 for v in range(1, d//4+1))
            assert 2*total == 2*pairs + comb(d//2, d//4)**2
        # A small, explicit lower estimate of the retained fraction on this range.
        assert kept << ((30*d+w*w-1)//(w*w)) >= total
    print("biased half partitions at powers of two", 7)


if __name__ == "__main__":
    cut_checks()
    pruning_checks()
    palette_checks()
    shape_checks()
    circuit_checks()
