"""Exact checks for the return-packet change of basis.

Only the standard library is used.  The large physical matrices enter
through exact disjoint row supports or through all-column Gram matrices.
The final test uses a small subspace at a larger width.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from functools import lru_cache


def unpack(k, a):
    u = a & 1
    return u, (a >> 1) ^ (u * ((1 << (k-1))-1))


def pack(k, u, z=0):
    return (z << 1) ^ (u * ((1 << k)-1))


def gate(k, a0, a1, init):
    """Two incoming encoded words and initialized sign plus fresh work."""
    u, x = unpack(k, a0)
    v, y = unpack(k, a1)
    mask = (1 << (k-1))-1
    r = init & 1
    f, g = ((init >> 1) & mask), init >> k
    return pack(k, u, f), pack(k, v, g), (x, y, r ^ u ^ v)


def valid(k, a):
    return a == 0 or a == (1 << k)-1


def change(k, z, omit=None):
    # The chosen packet must be in its return code and untested.
    w = list(z)
    for p in range(2):
        if p != omit and valid(k, z[2+p]):
            w[p] ^= (1 << k)-1
            w[2+p] ^= (1 << k)-1
            break
    return tuple(w)


@lru_cache(maxsize=50000)
def clean(k, s, z):
    b0, b1, t = gate(k, z[0], z[1], s)
    return t if z[2:] == (b0, b1) else None


def raw_columns(k, s, z):
    # Fully expanded Choi column, common amplitude 2^(-(4k-1)/2).
    q = 1 << k
    for a, b, f in product(range(q), range(q), range(1 << (2*k-1))):
        c, d, t = gate(k, a, b, f)
        yield z, s, (a, b, f), (c, d, t)


def bell_bra(col):
    # Contract every row-local Bell pair, omitting one common factor.
    (a0, a1, b0, b1), s, g, (c, d, t) = col
    return t if g == (a0, a1, s) and (c, d) == (b0, b1) else None


def reflection(k):
    q = 1 << k
    n = 1 << (4*k-1)
    factor = F(2, n)
    # Each difference column has disjoint support. Splitting it by report
    # gives the reflection U = I - (2/n) sum_j,y D_j,y D_j,y^*.
    all_seen = set()
    total = 0
    for z in product(range(q), repeat=4):
        hz = clean(k, 0, z)
        for skip in (None, 0, 1):
            y = change(k, z, skip)
            assert change(k, y, skip) == z
            assert clean(k, 1, y) == hz
            if skip is not None and not valid(k, z[2+skip]):
                assert y == change(k, z)
        y = change(k, z)
        rows = [[], []]
        for s, j in ((0, z), (1, y)):
            for entry in raw_columns(k, s, j):
                assert entry not in all_seen
                all_seen.add(entry)
                rows[entry[-1][-1][-1]].append(entry)
        for block in rows:
            assert len(block) == n
            sign = [1 - 2*e[1] for e in block]
            # Rank-one reflection, self-adjoint and involutive.
            assert factor * sum(a*a for a in sign) == 2
            # Test U W0 = W1 T at every coordinate of this support.
            d = factor * sum(a*(e[1] == 0) for a, e in zip(sign, block, strict=True))
            assert all((e[1] == 0)-d*a == (e[1] == 1)
                       for a, e in zip(sign, block, strict=True))
            # P D = 0, including the syndrome outputs.
            residual = Counter()
            for a, e in zip(sign, block, strict=True):
                t = bell_bra(e)
                if t is not None:
                    residual[t] += a
                    assert t == hz
            assert not any(residual.values())
            total += 1
    assert len(all_seen) == q**4 * 2*n
    print(f"k={k} row on {14*k-3} qubits, {total} reflection blocks, "
          f"{len(all_seen)} nonzero raw entries")


def host_bell(k):
    """A literal host with a free input, encoder and terminal decoder.

    Check both transmission Choi pairs and all three host Bell bundles.
    Compute the partial trace by keeping a,b and grouping the remaining
    indices. This verifies the clean and raw contractions independently.
    """
    q = 1 << k
    for clean_only in (False, True):
        by_rest = defaultdict(list)
        for u, g, a, b, t in product((0, 1), range(q), range(q), range(q), range(q)):
            y = unpack(k, t)
            enc = pack(k, g & 1, g >> 1)
            if clean_only:
                if g != u or a != enc or t != b:
                    continue
                # Normalized Bell kets on projected links factor out.
                key = y
            else:
                key = (u, g, enc, a, b, t, y)
            by_rest[key].append((u, a, b))
        gram = Counter((x, y) for items in by_rest.values() for x, y in product(items, repeat=2))
        if clean_only:
            expected = Counter({((u, pack(k, u), b), (v, pack(k, v), b)): 1
                                for u, v, b in product((0, 1), (0, 1), range(q))})
            # Raw normalization q^-4, clean Bell bra squared q^-3.
            assert F(q, q**4 * q**3) == F(1, q**6)
        else:
            expected = Counter({(x, x): q*q for x in product((0, 1), range(q), range(q))})
        assert gram == expected
    print(f"k={k} host reduced Gram tensor verified for all inputs and both links")


def psd(A, strict=False):
    """Exact symmetric LDL elimination, including zero pivots."""
    n = len(A)
    assert all(A[i][j] == A[j][i] for i in range(n) for j in range(i))
    B = [r.copy() for r in A]
    for i in range(n):
        p = B[i][i]
        assert p >= 0
        if not p:
            assert not strict and all(not B[i][j] for j in range(i+1, n))
            continue
        for j in range(i+1, n):
            if B[i][j]:
                factor = B[i][j]/p
                for l in range(j, n):
                    B[j][l] -= factor*B[i][l]


def counts(k, x, y, contracted, port):
    """Six integer Gram sums before inserting rational scale factors."""
    q = 1 << k
    u, a, b = x
    v, c, d = y
    if contracted:
        inputs = [(pack(k, u), pack(k, v))]
    elif u == v:
        inputs = [(i, i) for i in range(q)]
    else:
        return [0]*6
    result = [0]*6
    for (l, r), s in product(inputs, range(q)):
        z = (l, a, s, b) if port == 0 else (a, l, b, s)
        w = (r, c, s, d) if port == 0 else (c, r, d, s)
        z1, z2 = change(k, z), change(k, z, port)
        w1, w2 = change(k, w), change(k, w, port)
        t = clean(k, 0, z)
        h = clean(k, 0, w)
        assert t == clean(k, 1, z1) == clean(k, 1, z2)
        assert h == clean(k, 1, w1) == clean(k, 1, w2)
        assert (z == w) == (z1 == w1) == (z2 == w2)
        assert valid(k, s) or (z1 == z2 and w1 == w2)
        result[0] += z == w
        result[1] += (z == w) and valid(k, s)
        result[2] += (z1 == w1) + (z2 == w2) - (z1 == w2) - (z2 == w1)
        if t is not None and t == h:
            result[3+t[2]] += 1
        result[5] += (z2 == w2) - (z == w)
    return result


def edge(k, port, full):
    q = 1 << k
    states = list(product((0, 1), range(q), range(q)))
    if not full:
        states = [(0, 0, 0), (1, q-1, q-1), (1, 1, 0), (0, q-2, q-1),
                  (0, q//2, 1), (1, 0, 1), (0, 0, q-1), (1, q-1, 0)]
    raw, bell = ({(x, y): counts(k, x, y, c, port)
                  for x, y in product(states, repeat=2)} for c in (False, True))
    scales = [(F(1), F(1), F(1)), (F(1, 7), F(27), F(5, 2)),
              (F(11), F(1, 32), F(1, 27)), (F(1, 2**(5*k-1)), F(1, q**3), F(9))]
    for r, h, a in scales:
        norms, errors, slack = [], [], []
        tau = F(2, q)
        for x in states:
            row_n, row_e, row_s = [], [], []
            for y in states:
                meters = [h*h*u/q**2 + (1-h*h)*v/q**7
                          for u, v in zip(raw[x, y], bell[x, y], strict=True)]
                mass, rare, diff, ok, bad, zero = meters
                assert zero == 0 and rare == tau*mass
                assert mass == (x == y)*(h*h + (1-h*h)/q**6)
                # Each successful clean amplitude has squared factor
                # 2^(-(4k-1)) times 2^(-(6k-1)) from local Bell bras.
                base = r*r*(1+a*a)/2
                norm = base*mass + (1-r*r)*(ok+a*a*bad)/(2**(10*k-2))
                error = base*diff
                row_n.append(norm)
                row_e.append(error)
                row_s.append(8*tau*norm-error)
            norms.append(row_n)
            errors.append(row_e)
            slack.append(row_s)
        psd(norms, strict=True)
        psd(errors)
        psd(slack)
    print(f"k={k} checked port {port}, {len(states)} boundary columns, "
          f"{len(scales)} scale triples, {'complete' if full else 'restricted'} Gram check")


def complete_diagonal(k, port):
    """Check all columns via disjoint supports, without a dense Gram.

    The trace keeps the checked return symbol s as a spectator. In the
    raw host sector its input label l and witness u also survive in the
    trace. Varying l within that sector applies the same XOR on the
    checked incoming coordinate of every discrepancy vector. Thus for
    discrepancies one raw representative l suffices. For the clean
    contraction, l is the encoded witness. All nonzero clean supports
    are explicitly enumerated in both sectors.
    """
    q = 1 << k
    states = list(product((0, 1), range(q), range(q)))
    tau = F(2, q)
    gram = {}
    for projected in (False, True):
        projected_seen = set()
        changed_seen = set()
        for state in states:
            u, a, b = state
            clean_counts = [0, 0]
            if b == pack(k, a & 1):
                for l in ([pack(k, u)] if projected else range(q)):
                    s = pack(k, l & 1)
                    z = (l, a, s, b) if port == 0 else (a, l, b, s)
                    t = clean(k, 0, z)
                    assert t is not None
                    for skip in (None, port):
                        assert t == clean(k, 1, change(k, z, skip))
                    key = (s, t) if projected else (u, l, s, t)
                    assert key not in projected_seen
                    projected_seen.add(key)
                    clean_counts[t[-1]] += 1
            # All other s give equal routes, hence zero difference.
            diff = 0
            l = pack(k, u) if projected else 0
            for s in (0, q-1):
                z = (l, a, s, b) if port == 0 else (a, l, b, s)
                z1, z2 = change(k, z), change(k, z, port)
                if z1 == z2:
                    continue
                assert z1[2+port] != z2[2+port]
                for f in (z1, z2):
                    key = (s, f) if projected else (u, s, f)
                    assert key not in changed_seen
                    changed_seen.add(key)
                    diff += 1 if projected else q
            gram[projected, state] = tuple(clean_counts) + (diff,)
    scales = [(F(1), F(1), F(1)), (F(1, 7), F(27), F(5, 2)),
              (F(11), F(1, 32), F(1, 27)), (F(1, 2**(5*k-1)), F(1, q**3), F(9))]
    types = Counter((gram[False, x], gram[True, x]) for x in states)
    assert sum(types.values()) == 2*q*q
    for r, h, a in scales:
        for g, f in types:
            ok, bad, diff = [h*h*e/q**2 + (1-h*h)*c/q**7
                             for e, c in zip(g, f, strict=True)]
            base = r*r*(1+a*a)/2
            norm = (base*(h*h+(1-h*h)/q**6)
                    + (1-r*r)*(ok+a*a*bad)/2**(10*k-2))
            assert norm > 0 and 0 <= base*diff <= 8*tau*norm
    print(f"k={k} port {port}, all {len(states)} columns, {len(types)} Gram types, "
          f"all {len(scales)} scale triples")


def paths():
    """Independently form the two paths, including all placements of signs."""
    from itertools import combinations
    for n in (3, 5, 7, 9):
        d = n//2
        short = [{(i+j) % n for j in range(d)} for i in range(n)]
        long = [set(range(n))-s for s in short]
        assert len({i*d % n for i in range(n)}) == n
        for i in range(n):
            for walk in (short[i], long[i]):
                odd = set()
                for e in walk:
                    odd.symmetric_difference_update((e, (e+1) % n))
                assert odd == {i, (i+d) % n}
        for mask in range(1 << n):
            rhs = [(mask >> i) & 1 for i in range(n)]
            signs = [tuple(sum(rhs[j] for j in walk) % 2
                           for walk in (short[i], long[i])) for i in range(n)]
            assert all(a ^ b == (sum(rhs) & 1) for a, b in signs)
        # Test every input against the single nonzero sign.
        for x in product(range(2), repeat=n):
            residuals = [x[i] ^ x[(i+1) % n] ^ int(i == 0) for i in range(n)]
            reports = []
            for i in range(n):
                for walk in (short[i], long[i]):
                    r = x[i] ^ x[(i+d) % n] ^ int(0 in walk)
                    assert r == sum(residuals[j] for j in walk) % 2
                    reports.append(r)
            assert sum(reports) == n and sum(residuals) >= 1
            if not any(x):
                assert sum(residuals) == 1
        # Every single obstruction footprint and all sets up to size three.
        supports = [{i, (i-d) % n} for i in range(n)]
        supports += [{i} for i in range(n) for _ in range(6)]
        for m in range(4):
            for s in combinations(range(7*n), m):
                hit = set().union(*(supports[j] for j in s))
                assert len(hit) <= m + sum(j < n for j in s)
    print("Both complementary paths, odd sizes 3 to 9, all signs and single-sign inputs")


def source():
    for n in range(3, 11):
        for y in product(range(2), repeat=n):
            data = [y[i] ^ y[(i+1) % n] for i in range(n)]
            assert sum(z + (1-z) for z in data) == n
            if not any(y):
                assert not sum(data)
    for t in range(17):
        k = 2*t+4
        assert 8*F(2, 2**k) == F(1, 2**t)**2
    print("Every assignment on cycles of sizes 3 through 10, exact width formula through k=36")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    source()
    paths()
    for k in (1, 2):
        reflection(k)
    for k in (1, 2, 3):
        host_bell(k)
    for p in (0, 1):
        edge(2, p, True)
        edge(6, p, False)
        complete_diagonal(2, p)
        complete_diagonal(6, p)


if __name__ == "__main__":
    main()
