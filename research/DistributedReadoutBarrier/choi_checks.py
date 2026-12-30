"""Raw-kernel Gram matrices for two communicating players, exactly.

A has a witness and a unitary Choi gate. The gate copies the computational
bit to a terminal report, an outgoing repetition packet, and an internal
transmission to B. B uses its incoming bit similarly, with two idle local
auxiliaries to equalize widths. The internal transmission Choi state is
tested. The two external transmission inputs are untested and completely
free, even when entangled with each other and with the witness.

For each raw basis column and each computational summand, the script
counts every interior Bell shift and retains every open coordinate. The
injectivity check proves that phases on the projected Bell pairs cannot
cause interference. This treats all phase masks without iterating over
an exponentially larger second copy of the shift range.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product


def bits(word, k):
    return tuple((word >> j) & 1 for j in range(k))


def copy_gate(word, k):
    # The last two wires at B are spectators, handled separately.
    x = word[0]
    return tuple(x ^ u for u in (0,) + word[1:k]) + (x ^ word[k],)


def data(k):
    """One term of each unnormalized raw column per A input, B input, EPR bit."""
    zero = (0,) * k
    packets = tuple(bits(a, k) for a in range(1 << k))
    ab = tuple(bits(a, k + 2) for a in range(1 << (k + 2)))
    bb = tuple(bits(b, k + 3) for b in range(1 << (k + 3)))
    for column in product((0, 1), packets, packets):
        x, left, right = column
        for sa, sb, z in product(ab, bb, (0, 1)):
            ga = copy_gate(sa, k)
            internal = sa[0] ^ sa[k + 1]
            gb = copy_gate(sb, k)
            # First half-strings and second half-strings of all interior pairs.
            ai = ((x,) + zero + (0, internal), sa + (z,))
            bi = ((z,) + zero + (0, 0), sb)
            assert len(ai[0]) == len(ai[1]) == len(bi[0]) == len(bi[1]) == k + 3
            ae = (ga[:k], left)
            be = (gb[:k], right)
            outputs = (ga[k], gb[k], sb[-2], sb[-1])
            yield column, (ai, bi), (ae, be), outputs


def shift(pair):
    return tuple(x ^ y for x, y in zip(*pair, strict=True))


def grams(k, mask):
    """Diagonal of the Gram matrix after the specified clean contractions."""
    num = mask.bit_count()
    d = 4 ** (2*k + 3)
    raw_count = 1 << (2*k + 6)
    interior = num * (k + 3)
    exterior = num * k
    columns = set()
    hits = Counter()
    terminal = Counter()
    flat = Counter()
    opened_keys = set()
    closed_keys = set()
    for col, internal, exposed, out in data(k):
        columns.add(col)
        indices = [j for j in range(2) if (mask >> j) & 1]
        label = tuple(shift(internal[j]) for j in indices)
        spectators = tuple((internal[j], exposed[j]) for j in range(2) if j not in indices)
        free = tuple(exposed[j] for j in indices)
        key = (label, free, spectators, out)
        # Distinctness across columns as well as within a column proves all
        # off-diagonal Gram entries vanish for the open map.
        assert key not in opened_keys
        opened_keys.add(key)
        flat[col, label] += 1
        if any(any(part) for part in label):
            continue
        assert all(len(set(a)) == 1 for a, _ in free)
        if not all(a == b for a, b in free):
            continue
        key2 = (spectators, out)
        assert key2 not in closed_keys
        closed_keys.add(key2)
        hits[col] += 1
        terminal[col] += out[0]
    assert len(columns) == 2 * 4**k
    assert len(flat) == len(columns) * 2**interior
    assert all(n * 2**interior == raw_count for n in flat.values())
    norm_den = raw_count * 2**(interior + exterior)
    cap = F(2**(k + 1), d)
    entries = {}
    for col in columns:
        clean = F(hits[col], norm_den)
        reject = F(terminal[col], norm_den)
        assert 0 <= reject <= clean <= cap**num
        if not num:
            assert clean == 1 and reject == F(1, 2)
        entries[col] = clean, reject
    return entries


def dressed_norm(c, t):
    """Expectation of (Z_1+t(I-Z_1))(Z_2+t(I-Z_2))."""
    return t*t*c[0] + t*(1-t)*(c[1]+c[2]) + (1-t)**2*c[3]


def verify(k):
    d = 4 ** (2*k + 3)
    mu = F(2**(k + 1), d)
    assert mu <= F(1, 8)
    matrices = [grams(k, j) for j in range(4)]
    count = 0
    for col in matrices[0]:
        raw = [a[col][0] for a in matrices]
        out = [a[col][1] for a in matrices]
        for rho in (F(1, d), F(1, 64), F(1, 4), F(1), F(2), F(16)):
            t = rho**2
            den = dressed_norm(raw, t)
            num = dressed_norm(out, t)
            assert 0 < den <= (t+mu)**2
            assert 4 * num >= (t / (t+mu))**2 * den
            dist_sq = den / (t*t) - 2 * dressed_norm(raw, rho) / t + 1
            z = (1 - 1/rho)**2 * mu
            assert 0 <= dist_sq <= 3 * (2*z + z*z)
            count += 1
    print(f"k={k}, dimension of raw kernel {len(matrices[0])}, "
          f"{count} dressed-column checks, D={d}, mu={mu}")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for k in (1, 2):
        verify(k)


if __name__ == "__main__":
    main()
