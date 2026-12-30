"""Self-contained inertia, trace and signed orbit checks for smooth hypersurfaces.

An order h is retained when every character of that exact order occurs,
with multiplicity one. Fixed-locus traces independently verify the list.
The bit at j in an output set stands for an EVEN dimension 2*j.
"""
from collections import Counter
from functools import lru_cache
from math import gcd


def check(condition, *data):
    if not condition:
        raise ValueError(data)


@lru_cache(None)
def factors(n):
    check(n > 0)
    i, result = 2, []
    while n > 1:
        if i*i > n:
            i = n
        k = 0
        while n % i == 0:
            n //= i
            k += 1
        if k:
            result.append((i, k))
        i += 1 if i == 2 else 2
    return tuple(result)


def divisors(n):
    out = [1]
    for p, k in factors(n):
        out = [x*p**j for x in out for j in range(k+1)]
    return sorted(out)


@lru_cache(None)
def phi(n):
    v = n
    for p, _ in factors(n):
        v = v//p*(p-1)
    return v


def ramanujan(h, j):
    e = h//gcd(h, j)
    f = factors(e)
    if any(k > 1 for _, k in f):
        return 0
    return (-1)**len(f)*(phi(h)//phi(e))


def order(a, h):
    check(gcd(a, h) == 1)
    k = phi(h)
    for p, _ in factors(k):
        while k % p == 0 and pow(a, k//p, h) == 1:
            k //= p
    check(pow(a, k, h) == 1)
    return k


def residue(N, squared=()):
    """Primitive units in odd prime powers and 5 at powers of two.
    In specified odd prime powers replace the unit by its square.
    """
    x = 0
    primes = [p for p, _ in factors(N)]
    check(all(p in primes and p != 2 for p in squared))
    for p, k in factors(N):
        h = p**k
        if p == 2:
            g = 5
        else:
            g = next(i for i in range(2, h) if gcd(i, h) == 1 and order(i, h) == phi(h))
            if p in squared:
                g = g*g % h
        x += g*(N//h)*pow(N//h, -1, h)
    check(gcd(x, N) == 1)
    return x % N


def chain_support(a, u, h):
    # Character of order h in the full diagonal chain group of order d*a^(u-1).
    k = (-1)**u * int(h == 1)
    for j in range(u):
        if (a+1)*a**j % h == 0:
            k += (-1)**(u-1-j)
    check(k in (0, 1))
    return k


def character_model(a, m, kind, u):
    d = a+1
    if kind == "C":
        # On the single chain use weights (-a)^i modulo a^(m-1).
        check(u == m)
        N = a**(m-1)
        weights = [pow(-a, i, N) for i in range(m)]
        keep = [h for h in divisors(N) if chain_support(a, m, h)]
    else:
        check(0 < u < m and u % 2 == 1 and kind in ("LL", "CL"))
        v = m-u
        R = (a**u+1)//d if kind == "LL" else a**(u-1)
        P = (a**v+1)//d
        check(gcd(R, P) == 1)
        N = d*R*P
        # A*P - B*R = 1. The joint character (1,-1) is primitive on this element.
        A = pow(P, -1, R) if R > 1 else 0
        B = (A*P-1)//R
        check(A*P-B*R == 1)
        weights = [A*P*(-a)**i % N for i in range(u)]
        weights += [B*R*(-a)**i % N for i in range(v)]
        keep = []
        for h in divisors(N):
            e = N//h
            left = d*R//gcd(e, d*R)
            right = d*P//gcd(e, d*P)
            if right == 1:
                continue
            if (left != 1 if kind == "LL" else chain_support(a, u, left)):
                keep.append(h)

    # Independent Lefschetz fixed-locus calculation. Test every divisor type.
    check(len(weights) == m and gcd(N, *(w-weights[0] for w in weights)) == 1)
    D = (a**m+a)//d
    check(sum(phi(h) for h in keep) == D)
    for j in divisors(N):
        mult = Counter(j*w % N for w in weights)
        total = d+sum((-a)**e-1 for w, e in mult.items() if d*w % N == 0)
        check(total == d*sum(ramanujan(h, j) for h in keep), a, m, kind, u, j)
    return N, keep


def profile(N, keep, p):
    result = []
    for h in keep:
        if h <= 2:
            continue
        j = order(p, h)
        flip = j % 2 == 0 and pow(p, j//2, h) == h-1
        k = j//2 if flip else j
        check(phi(h) % (2*k) == 0)
        result.append((k, int(flip), phi(h)//(2*k)))
    return sorted(result)


def possible(blocks):
    even, odd = 1, 0
    for k, z, number in blocks:
        # Group indistinguishable choices into binary chunks.
        # Each new chunk is <= 1 plus the sum of earlier chunks.
        size = 1
        while number:
            r = min(size, number)
            number -= r
            size *= 2
            left, right = (odd, even) if z*r % 2 else (even, odd)
            even, odd = even | (left << (r*k)), odd | (right << (r*k))
    return even


def brute_profile(N, keep, p):
    # Literal permutation on individual characters, for the small controls.
    rest = {i for i in range(1, N) if N//gcd(i, N) in keep and (2*i) % N}
    result = Counter()
    while rest:
        i = next(iter(rest))
        x, k = i, 0
        while True:
            rest.remove(x)
            rest.remove(N-x)
            x, k = (x*p) % N, k+1
            if x in (i, N-i):
                break
        result[k, int(x != i)] += 1
    return sorted(result.items())


def inspect(d, m, models, expected=(0,)):
    a = d-1
    D = (a**m+a)//d
    check(m % 2 == 0 and m >= 6 and a >= 2)
    common = (1 << ((D+1)//2))-1
    info = []
    for spec in models:
        if spec == "C":
            kind, u, squared = "C", m, ()
        else:
            kind, u, *squared = spec
        N, keep = character_model(a, m, kind, u)
        p = residue(N, squared)
        blocks = profile(N, keep, p)
        if N < 100000:
            totals = Counter()
            for k, z, n in blocks:
                totals[k, z] += n
            check(sorted(totals.items()) == brute_profile(N, keep, p))
        common &= possible(blocks)
        info.append(f"{kind}{u}@{p}/{N}:{common.bit_count()}")
    check(common == sum(1 << (i//2) for i in expected), d, m, common.bit_count())
    print("d", d, "dim", m-2, "primitive", D, *info, "survive", expected)


def main():
    L = lambda u: ("LL", u)
    C = lambda u: ("CL", u)
    # One chain and one loop with a Fermat coordinate are always used first.
    rows = {
        3: {8: [L(3)], 10: [L(3)], 12: [C(3)], 14: [L(3)], 16: [L(3), L(5)],
            18: [C(3)], 20: [L(3)], 22: [L(3), L(5)], 24: [C(3)],
            26: [L(3)], 28: [L(3), L(5)]},
        4: {6: [], 8: [], 10: [L(3)], 12: [C(5)], 14: [],
            16: [L(3), L(5)], 18: [L(5)]},
        6: {6: [], 8: [L(3)], 10: [C(5)]},
        8: {6: [("LL", 1, 191)], 8: [L(3)], 10: [L(3)]},
        9: {8: [L(3), C(7), ("LL", 1, 5419), ("LL", 1, 43)]},
        10: {6: [C(3)], 8: [L(3), C(5)]},
        12: {6: [], 8: []},
        14: {6: [("LL", 1, 2411)]},
        18: {6: [C(5)]},
        20: {6: [("LL", 1, 2251)]},
        24: {6: [C(5)]},
    }
    for d, choices in rows.items():
        for m, extra in choices.items():
            inspect(d, m, ["C", L(1)]+extra)
    # A negative control. The dimension test alone does not close this case.
    inspect(5, 6, ["C", L(1), C(3), C(5)], expected=(0, 560, 800))


if __name__ == "__main__":
    main()
