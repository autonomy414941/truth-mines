"""Count scalar norm images and verify the finite-field parts by exhaustive enumeration."""

from functools import lru_cache
from itertools import product

from affine import Cubic


def strata_count(p, d, h):
    """Number of observed (trace,e_2) pairs after hidden unit digits."""
    if p % 3 == 1:
        return p**(2*d)
    total = 0
    for k in range(d+1):
        n = (p-1)*p**(d-k-1) if k < d else 1
        if p == 3:
            choices = p**(d-k) * (1+sum(p**(k-i-1) for i in range(0, k, 2)))
        else:
            choices = p**d - sum((p-1)*p**(d-i-1) for i in range(1, min(d, h+2*k), 2))
        total += n*choices
    return total


def invisible_count(p, length):
    D = (length+2)//3
    total = p**(length-D+max(0, length-2*D))
    if p % 3 == 2 and 2*D+1 < length:
        total -= (p-1)**2*p**(2*length-3*D-4)
    return total


def counts(p, length):
    return [(p-1) * p**(3*length-8*d-1) * strata_count(p, d, length-3*d)
            for d in range((length+2)//3)] + [invisible_count(p, length)]


@lru_cache(maxsize=None)
def field_image(p, d):
    """Enumerate every element of F_(p^3)[T]/T^d, including in characteristic 3."""
    R = Cubic(p)
    values = list(product(range(p), repeat=3))
    tr = [R.trace(z) % p for z in values]
    pair = [[R.trace(R.mul(x, R.frob(y))) % p for y in values] for x in values]
    out = set()
    for b in product(range(len(values)), repeat=d):
        e = tuple(sum(pair[b[i]][b[j-i]] for i in range(j+1)) % p for j in range(d))
        out.add((tuple(tr[x] for x in b), e))
    return out


def conv(p, v, x, length):
    return tuple(sum(v[i]*x[j-i] for i in range(j+1)) % p for j in range(length))


def check_visible(p, d):
    pairs = field_image(p, d)
    for h in range(1, d+1):
        observed = set()
        for tail in product(range(p), repeat=d-h):
            v = (1,) + (0,)*(h-1) + tail
            observed.update((conv(p, v, x, d), conv(p, v, y, d)) for x, y in pairs)
        assert len(observed) == strata_count(p, d, h)
    return len(pairs)


def encode(p, coeff):
    return sum(x*p**i for i, x in enumerate(coeff))


def check_invisible(p, length):
    """Union over actual leading orders; retain overlapping strata only once."""
    cutoff = (length+1)//2
    found = {(0, j*p**cutoff) for j in range(p**(length-cutoff))}
    for t in range((length+2)//3, cutoff):
        pairs = field_image(p, t)
        r = length-2*t
        projected = {(x[:r], y) for x, y in pairs}
        for v in product(range(p), repeat=t):
            if not v[0]:
                continue
            for x, y in projected:
                first = encode(p, conv(p, v, x, r))*p**(2*t)
                low = encode(p, conv(p, v, y, t))*p**t
                for j in range(p**r):
                    found.add((first, low+j*p**(2*t)))
    assert len(found) == invisible_count(p, length), (p, length, len(found))


if __name__ == "__main__":
    for p, maxd in [(2, 5), (3, 4), (5, 2), (7, 2)]:
        print(f"p={p}, raw image cardinalities:",
              [check_visible(p, d) for d in range(1, maxd+1)])
    assert set(product(product(range(3), repeat=1), repeat=2)) - field_image(3, 1) == {
        ((0,), (1,))}
    for p, maxlen in [(2, 11), (3, 9), (5, 6), (7, 6)]:
        for length in range(1, maxlen+1):
            check_invisible(p, length)
        print(f"p={p}, all zero-reduction strata through lambda={maxlen} verified")
    assert counts(2, 8) == [8388608, 131072, 1536, 120]
    assert counts(3, 8) == [2*3**23, 16*3**15, 140*3**7, 3**7]
    for p, length in [(2, 8), (3, 8), (2, 9), (3, 9), (3, 10), (2, 13)]:
        c = counts(p, length)
        print(f"p={p}, lambda={length}, scalar counts={c}, sum={sum(c)}")
