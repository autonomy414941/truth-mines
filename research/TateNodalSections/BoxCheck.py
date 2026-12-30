#!/usr/bin/env python3
"""Exact checks for the odd-dimensional congruences, including the node over F5."""
from decimal import Decimal, MAX_EMAX, MAX_PREC, MIN_EMIN, localcontext
from math import comb, gcd, lcm


def check(v):
    if not v:
        raise ArithmeticError("verification failed")


# Polynomials over F5. Coefficients are bytes, constant term first.
ZERO, ONE, X = b"", b"\1", b"\0\1"
DIGIT = bytes((48 + i) % 256 for i in range(256))
RESIDUE = bytes((i - 48) % 5 for i in range(256))
REDUCE = bytes(i % 5 for i in range(256))
TIMES = [bytes((i * c) % 5 for i in range(256)) for c in range(5)]


def trim(a):
    return a.rstrip(b"\0")


def scale(a, k):
    return a.translate(TIMES[k % 5]) if k % 5 else ZERO


def pack(a):
    return int.from_bytes(a, "little")


def unpack(z):
    return trim(z.to_bytes((z.bit_length()+7)//8, "little").translate(REDUCE))


def add(a, b):
    return unpack(pack(a)+pack(b))


def decimal_polynomial(a):
    r = bytearray(b"0" * (8 * len(a)))
    r[7::8] = a[::-1].translate(DIGIT)
    return Decimal(r.decode("ascii"))


def prod(a, b):
    if len(b) > len(a):
        a, b = b, a
    if not b:
        return ZERO
    # No inter-coefficient carries. In the last branch each 8-digit
    # chunk is reduced modulo five from its units digit alone.
    if len(b) <= 15:
        return unpack(pack(a)*pack(b))
    if len(a) <= 256:
        u = bytearray(2 * len(a))
        v = bytearray(2 * len(b))
        u[::2], v[::2] = a, b
        w = (pack(u)*pack(v)).to_bytes(2*(len(a)+len(b)-1), "little")
        # 256 = 1 mod 5. The high byte of a coefficient is at most 16.
        return unpack(pack(w[::2].translate(REDUCE)) + pack(w[1::2]))
    check(16*len(b) < 10**8)
    with localcontext() as ctx:
        ctx.prec, ctx.Emax, ctx.Emin = MAX_PREC, MAX_EMAX, MIN_EMIN
        z = decimal_polynomial(a)*decimal_polynomial(b)
        return str(z)[::-8].encode("ascii").translate(RESIDUE)


def fifth(a):
    if not a:
        return ZERO
    r = bytearray(5*(len(a)-1)+1)
    r[::5] = a
    return bytes(r)


# Build a Bezout identity in blocks. The fast elimination uses leading
# windows only to choose the next polynomial row operations. The final
# identity is checked on the original full, untruncated polynomials.
I = (ONE, ZERO, ZERO, ONE)


def apply(M, a, b):
    x, y, z, w = M
    return add(prod(x, a), prod(y, b)), add(prod(z, a), prod(w, b))


def compose(M, N):
    a, b, c, d = N
    x, z = apply(M, a, c)
    y, w = apply(M, b, d)
    return x, y, z, w


def base_case(a, b, cutoff):
    def reduce5(u):
        return pack(unpack(u))

    x, y, z, w = 1, 0, 0, 1
    A, B = pack(a), pack(b)
    while True:
        p, q = (A.bit_length()-1)//8, (B.bit_length()-1)//8
        if q > p:
            A, B, p, q = B, A, q, p
            x, y, z, w = z, w, x, y
        if p < cutoff or not B:
            break
        t = (-(A >> (8*p))*pow(B >> (8*q), -1, 5)) % 5
        h = 8*(p-q)
        A = reduce5(A + ((B*t) << h))
        x = reduce5(x + ((z*t) << h))
        y = reduce5(y + ((w*t) << h))
    return tuple(map(unpack, (x, y, z, w)))


def reciprocal(x, n):
    if n == 1:
        return bytes([pow(x[0], -1, 5)])
    y = reciprocal(x[:(n+1)//2], (n+1)//2)
    t = add(b"\2", scale(prod(y, x)[:n], -1))
    return trim(prod(y, t)[:n])


def quotient(a, b):
    d = len(a)-len(b)+1
    x, y = trim(a[::-1][:d]), trim(b[::-1][:d])
    return prod(x, reciprocal(y, d))[:d].ljust(d, b"\0")[::-1]


def block(a, b, cutoff):
    n = max(len(a), len(b))
    if n <= cutoff or not a or not b:
        return I
    t = max(0, 2*cutoff-n-2)
    if t:
        a, b = a[t:], b[t:]
        cutoff, n = cutoff-t, n-t
        if not a or not b:
            return I
    if n-cutoff <= 64:
        return base_case(a, b, cutoff)
    M = block(a, b, (n+cutoff)//2)
    if M == I:
        if len(a) >= len(b):
            M = (ZERO, ONE, ONE, scale(quotient(a, b), -1))
        else:
            M = (ONE, ZERO, scale(quotient(b, a), -1), ONE)
    u, v = apply(M, a, b)
    return compose(block(u, v, cutoff), M)


def verify_coprime(a, b):
    M = block(a, b, 0)
    u, v = apply(M, a, b)
    check((len(u) == 1 and not v) or (len(v) == 1 and not u))
    x, y = M[:2] if u else M[2:]
    scale_by = pow((u or v)[0], -1, 5)
    x, y = scale(x, scale_by), scale(y, scale_by)
    check(add(prod(x, a), prod(y, b)) == ONE)
    return len(x)-1, len(y)-1


def nodes():
    expected = [(1, 1), (2, 5), (16, 18), (44, 80), (256, 300),
                (824, 1280), (4096, 4920), (14384, 20480),
                (65536, 79920), (242144, 327680)]
    a, b, u, S = ZERO, ONE, X, ZERO
    print("tail length, degrees of gradient, equation, two Bezout coefficients")
    for k, pair in enumerate(expected, 1):
        a2, b2 = prod(a, a), prod(b, b)
        a4, b4, b5 = prod(a2, a2), prod(b2, b2), fifth(b)
        T = add(S, add(prod(u, b2), prod(a4, b)))
        N, H = add(scale(prod(u, b), 2), a4), add(T, b5)
        check((len(N)-1, len(H)-1) == pair)
        print(k, *pair, *verify_coprime(N, H), flush=True)
        if k < len(expected):
            u, S = prod(u, prod(b4, b5)), prod(T, fifth(prod(b, b2)))
            a, b = b4, N
    # If the terminal fifth power is omitted, length one already permits
    # N=H=0 at T=0, the singular point at infinity on the terminal axis.
    check(fifth(X) == b"\0"*5+ONE)
    check(add(scale(X, 2), scale(X, -2)) == ZERO)


def factor(n):
    f = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            n //= d
            f[d] = f.get(d, 0)+1
        d = 3 if d == 2 else d+2
    if n > 1:
        f[n] = 1
    return f


def divisors(n):
    a = [1]
    for p, h in factor(n).items():
        a = [x*p**i for x in a for i in range(h+1)]
    return sorted(a)


def phi(n):
    for p in factor(n):
        n = n//p*(p-1)
    return n


def orbit_size(n):
    f = [p**(u-1)*(p-1) for p, u in factor(n).items()]
    e = lcm(*f)
    return e if all(e//v % 2 for v in f) else 2*e


def orbit_sums(P, upper):
    bits = 1
    mask = (1 << (upper+1))-1
    for d in divisors(P)[1:]:
        L = orbit_size(d)
        count, take = divmod(phi(d), L)
        check(not take)
        take = 1
        while count:
            z = min(count, take)
            if z*L <= upper:
                bits |= (bits << (z*L)) & mask
            count -= z
            take *= 2
    return bits


def candidates(q, s, verbose=False):
    h = (q**(2*s)-1)//(q+1)
    D, P = q*h, q*h+1
    fac = factor(P)
    k = max(fac)
    if k*k > P:
        check(P//k < k)
        if verbose:
            print("q,s,D,P,large prime,cofactor", q, s, D, P, k, P//k)
        return []
    left = []
    for b in divisors(h)[1:]:
        e = D//b
        if e % 2 or any(k*(e//(k-1)) <= e for k in fac):
            continue
        left.append(b)
    bits = orbit_sums(P, D//min(left)) if left else 1
    ans = [b for b in left if (bits >> (D//b)) & 1]
    if verbose:
        print("q,s,D,P,factors,after trace,after orbit", q, s, D, P, fac, left, ans)
    return ans


def check_weights(q, s):
    m = 2*s+1
    Q = q**(m-1)
    P = (q**m+1)//(q+1)
    w = [(Q-(-q)**i)//(q+1) for i in range(m)]
    check(w[-1] == 0 and min(w) == 0 and w[0]+P == Q < 2*P)
    for x, y in zip(w, w[1:]):
        check(q*x+y == Q and gcd(y-x, P) == 1)
    check(gcd(w[0], P) == 1)
    for t in divisors(Q):
        b = sum(t*((-q)**i) % Q == 0 for i in range(m))
        fixed_trace = -1-((-q)**b-1)//(q+1)
        regular_trace = sum((-1)**j * q**j for j in range(1, m) if t % q**j == 0)
        check(fixed_trace == regular_trace)
    return w


def crt_and_planes(r):
    # Monomials are tuples of coordinate indices, including repetitions.
    def c(a, b):
        return (a,)*4+(b,)
    edges = {c(i, i+1): 1 for i in range(r-1)}
    F = {k: 2*v for k, v in edges.items()}
    F.update({c(r-1, 0): 1, c(r, r): 2, c(0, r): 2})
    G = {**edges, c(r-1, r): 1, c(r, 0): 3}
    H = {**edges, c(r-1, r-1): 1}
    H.update({(i, i, r, r, r): 1 for i in range(r)})
    for m in set(F) | set(G) | set(H):
        check(any(i % 2 == 1 or i == r for i in m))
        coeff = 45*F.get(m, 0)+100*G.get(m, 0)+36*H.get(m, 0)
        for form, mod in [(F, 4), (G, 9), (H, 5)]:
            check((coeff-form.get(m, 0)) % mod == 0)
    check(gcd(180, 7**5) == 1 and r % 2 == 0)
    print("n,coefficients,terms in union", r-1, comb(5+r, 5), len(set(F) | set(G) | set(H)))


def main():
    for s in range(2, 6):
        crt_and_planes(2*s)
        check(not candidates(4, s, True))
        check((4**(2*s+1)+1) % 3 != 0)
        print("weights", check_weights(4, s))
    print("positive rows using only wild, loop and node")
    count, total = 0, 0
    for q in [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32]:
        row = []
        for s in range(2, 12):
            D = q*((q**(2*s)-1)//(q+1))
            if D > 20000000:
                break
            check_weights(q, s)
            total += 1
            if not candidates(q, s):
                row.append(s)
                count += 1
        if row:
            print("q,s", q, row)
    print("successful tests", count, "of", total)
    residual = candidates(4, 6, True)
    check(3 in residual)
    # Negative control for dropping the strict inequality in the large
    # prime lemma. The regular representation of order k^2 minus 1 has
    # one stable block and one k-cycle of blocks of dimension k-1.
    for k in (3, 5, 7, 11, 13, 17, 19):
        e = k-1
        check(k*(e//(k-1)) > e and (k+1)*e == k*k-1)
        check(sorted(i+j*k for i in range(1, k) for j in range(k)) ==
              [n for n in range(1, k*k) if n % k])
    nodes()


if __name__ == "__main__":
    main()
