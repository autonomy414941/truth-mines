"""Reduced binary quadratic forms of a given discriminant (exact integer part)."""
import math

_PRIMES = [2, 3]
_PRIME_LIMIT = 3


def primes_upto(n):
    """Return an increasing list of primes that contains all primes <= n.

    The list is cached and grows on demand, so it may also contain larger primes.
    """
    global _PRIMES, _PRIME_LIMIT
    if n > _PRIME_LIMIT:
        limit = max(n, 2 * _PRIME_LIMIT)
        sieve = bytearray([1]) * (limit + 1)
        sieve[0:2] = b"\x00\x00"
        for i in range(2, math.isqrt(limit) + 1):
            if sieve[i]:
                sieve[i * i::i] = bytearray(len(range(i * i, limit + 1, i)))
        _PRIMES = [i for i in range(2, limit + 1) if sieve[i]]
        _PRIME_LIMIT = limit
    return _PRIMES


def sqrt_mod_prime(d, p):
    """A square root of d modulo the odd prime p, or None (d not 0 mod p)."""
    d %= p
    if pow(d, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(d, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(d, q, p), pow(d, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c = i, b * b % p
        t, r = t * c % p, r * b % p
    return r


def kronecker(disc, p):
    """Kronecker symbol (disc/p) for a discriminant disc and a prime p."""
    if p == 2:
        if disc % 2 == 0:
            return 0
        return 1 if disc % 8 == 1 else -1
    r = disc % p
    if r == 0:
        return 0
    return 1 if pow(r, (p - 1) // 2, p) == 1 else -1


def _emit(disc, root, out, a, mod, sols):
    """Append the reduced forms (a, b, |c|) with a <= |c| and b in the residue classes sols mod `mod`."""
    lo = root - mod + 1
    for x in sols:
        b = x + ((lo - x + mod - 1) // mod) * mod
        rest = disc - b * b
        if rest >= 4 * a * a:
            out.append((a, b, rest // (4 * a)))


def _odd_local(disc, p, e, pe, prev):
    """Solutions x mod p^e of p^e | disc - x^2 for an odd prime p, from those mod p^(e-1)."""
    if disc % p:
        if e == 1:
            root = sqrt_mod_prime(disc, p)
            return [] if root is None else [root, p - root]
        return [(x - (x * x - disc) * pow(2 * x, -1, pe)) % pe for x in prev]
    if e == 1:
        return [0]
    step = pe // p
    return [x + j * step for x in prev for j in range(p)
            if (disc - (x + j * step) ** 2) % pe == 0]


def _extend(disc, root, amax, primes, out, a, mod, sols, start):
    """Emit the forms with first coefficient a, then those with a times larger odd primes."""
    _emit(disc, root, out, a, mod, sols)
    for i in range(start, len(primes)):
        p = primes[i]
        if a * p > amax:
            break
        pe, e, loc = p, 1, None
        while a * pe <= amax:
            loc = _odd_local(disc, p, e, pe, loc)
            if not loc:
                break
            inv = pow(mod, -1, pe)
            new = [x + mod * (((s - x) * inv) % pe) for x in sols for s in loc]
            _extend(disc, root, amax, primes, out, a * pe, mod * pe, new, i + 1)
            pe *= p
            e += 1


def indefinite_reduced_forms(disc):
    """All reduced forms (a, b, c) with a > 0 and a <= |c| of discriminant disc.

    disc > 0, not a square, disc = 0 or 1 mod 4.  A form is reduced when
    |sqrt(disc) - 2|a|| < b < sqrt(disc).  Returns a list of (a, b, |c|); the form is
    (a, b, -|c|).  Every reduced form with a > 0 is either in the list or is
    (|c|, b, -a) for a listed (a, b, |c|) with |c| > a.

    The first coefficients a <= sqrt(disc)/2 are built from their prime factorisation;
    for each a the residues b mod 2a with b^2 = disc mod 4a come from square roots modulo
    prime powers and the Chinese remainder theorem.
    """
    root = math.isqrt(disc)
    if root * root == disc or disc % 4 not in (0, 1):
        raise ValueError("bad discriminant")
    amax = math.isqrt(disc // 4)
    primes = primes_upto(max(amax, 3))
    out = []
    # 2-part: a = 2^e * odd; solutions x mod 2^(e+1) with 2^(e+2) | disc - x^2
    two = [disc % 2]
    e = 0
    while (1 << e) <= amax:
        _extend(disc, root, amax, primes, out, 1 << e, 1 << (e + 1), two, 1)
        e += 1
        half = 1 << e
        full = 1 << (e + 2)
        two = [y for x in two for y in (x, x + half) if (disc - y * y) % full == 0]
        if not two:
            break
    return out


def indefinite_reduced_forms_bruteforce(disc):
    """Same output as indefinite_reduced_forms, by direct search (slow)."""
    r = math.isqrt(disc)
    out = []
    for b in range(1, r + 1):
        if (disc - b * b) % 4:
            continue
        m = (disc - b * b) // 4
        a = 1
        while a * a <= m:
            if m % a == 0 and (b + 2 * a) ** 2 > disc:
                out.append((a, b, m // a))
            a += 1
    return out


def content_classes(disc):
    """Group the reduced forms with a > 0 by content.

    Returns {g: [(b, multiplicity), ...]} where the multiplicity counts the
    reduced forms with a > 0, middle coefficient b and content g.
    """
    res = {}
    for a, b, c in indefinite_reduced_forms(disc):
        g = math.gcd(a, math.gcd(b, c))
        res.setdefault(g, []).append((b, 2 if c > a else 1))
    return res


def definite_class_counts(disc):
    """{g: number of reduced positive definite forms of discriminant disc with content g}."""
    if disc >= 0 or disc % 4 not in (0, 1):
        raise ValueError("bad discriminant")
    res = {}
    a = 1
    while 3 * a * a <= -disc:
        for b in range(-a + 1, a + 1):
            if (b * b - disc) % (4 * a):
                continue
            c = (b * b - disc) // (4 * a)
            if c < a or (c == a and b < 0):
                continue
            g = math.gcd(a, math.gcd(b, c))
            res[g] = res.get(g, 0) + 1
        a += 1
    return res
