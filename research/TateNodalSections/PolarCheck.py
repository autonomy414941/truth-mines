#!/usr/bin/env python3
"""Independent finite arithmetic checks for the orthogonal local criteria."""
from math import gcd, isqrt


def check(x):
    if not x:
        raise ArithmeticError("check failed")


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n)+1))


def val(x, p):
    n = 0
    check(x)
    while not x % p:
        x //= p
        n += 1
    return n


def pell():
    c, special = 0, 0
    for p in [k for k in range(3, 100) if prime(k)]:
        for a in range(1, 6):
            q = p**a
            y = x = 1
            for b in range(1, 252, 2):
                check((q+1)*y*y-q*x*x == 1)
                check(val(x, p) == val(b, p))
                if b > 1:
                    check(x > b and x > y)
                yn, xn = (2*q+1)*y+2*q*x, 2*(q+1)*y+(2*q+1)*x
                check((2*q+1)*yn-2*q*xn == y)
                check((2*q+1)*xn-2*(q+1)*yn == x)
                y, x = yn, xn
                c += 1
                special += int(q == 3 and b % 3 == 0)
            for s in range(2, 51):
                R = (q**(2*s-1)+1)//(q+1)
                check(R % p == 1 and R % 2 == 1 and isqrt(R)**2 != R)
    print("Pell valuations", c, "including q=3, 3|b", special)


def local_models():
    count, cases = 0, 0
    for q in (2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 25, 27, 32, 49):
        for m in range(4, 28, 2):
            d, N, T = q+1, q**(m-1)+1, q**(m-2)
            R = N//d
            w = [T-(-q)**i for i in range(m-1)]
            D = q*R
            check(d*R == N and d*D == q**m+q)
            check(min(w) == 0 and max(w) < 2*T and d*T < 2*N)
            check(q*w[-1]+w[0]+N == d*T)
            check(all(q*x+y == d*T for x, y in zip(w, w[1:])))
            check(R % 2)
            # Jacobian degree of the off-center Hodge piece.
            k = (m//2-1)*d-m
            check((0 <= k <= m*(d-2)) == ((q, m) != (2, 4)))
            cases += 1
            if N > 100000:
                continue
            for j in range(N):
                # Count the coordinate eigenblocks and check fixed Euler.
                lab = [j*pow(-q, i, N) % N for i in range(m-1)]
                if j == 0:
                    trace = D
                else:
                    check(0 not in lab)
                    if len(set(lab)) == 1:
                        trace = ((-q)**(m-1)-1)//d
                    else:
                        check(all(x != y for x, y in zip(lab, lab[1:]+lab[:1])))
                        trace = 0
                check(trace == N*(j % N == 0)-R*(j % R == 0))
                count += 1
    print("weight tests", cases, "power traces", count)


def nonsquare_witness(p, a, s):
    q = p**a
    N = q**(2*s-1)+1
    d = q+1
    R = N//d
    l = next(t for t in range(1+4*p, 1000000, 4*p)
             if prime(t) and d % t and pow(R, (t-1)//2, t) == t-1)
    check(l % 4 == 1 and l % p == 1)
    # Divide the tame characteristic polynomial by x+1 at x=-1
    # by evaluating its derivative there independently of N/2.
    minus = sum(j*R*(-1)**(j-1) for j in range(1, d))
    plus = d//2
    check(minus == N//2 and plus*minus == R*plus**2)
    check(pow(plus*minus, (l-1)//2, l) == l-1)
    return q, 2*s-2, R, l


# F7 polynomial arithmetic. Base 2^32 keeps all convolutions carry-free.
def trim(v):
    return v.rstrip(b"\0")


def scale(v, c):
    return v.translate(bytes((c*i) % 7 for i in range(256))) if c % 7 else b""


def add(a, b):
    n = max(len(a), len(b))
    x, y = int.from_bytes(a, "little"), int.from_bytes(b, "little")
    return trim((x+y).to_bytes(n, "little").translate(MOD))


def mul(a, b):
    if not a or not b:
        return b""
    def packed(z):
        r = bytearray(4*len(z))
        r[::4] = z
        return int.from_bytes(r, "little")
    check(min(len(a), len(b))*36 < 2**32)
    z = (packed(a)*packed(b)).to_bytes((len(a)+len(b)-1)*4, "little")
    return bytes(int.from_bytes(z[i:i+4], "little") % 7 for i in range(0, len(z), 4))


MOD = bytes(i % 7 for i in range(256))


def test7():
    # The largest prescribed tail has length five. Test two more as controls.
    a, b, u, S = b"", b"\1", b"\0\1", b""
    for k in range(1, 8):
        b2, a2 = mul(b, b), mul(a, a)
        b4, a4 = mul(b2, b2), mul(a2, a2)
        H = add(S, add(mul(u, b2), mul(a4, b)))
        N = add(scale(mul(u, b), 2), a4)
        x, y = add(N, scale(b4, 5)), add(H, mul(b4, b))
        degs = len(x)-1, len(y)-1
        while x and y:
            if len(x) < len(y):
                x, y = y, x
            c = -x[-1]*pow(y[-1], -1, 7)
            x = add(x, b"\0"*(len(x)-len(y))+scale(y, c))
        check(len(x or y) == 1)
        print("F7 tail, degrees, gcd degree", k, *degs, 0)
        if k < 7:
            b5 = mul(b, b4)
            u, S = mul(u, mul(b4, b5)), mul(H, mul(b5, mul(b5, b5)))
            a, b = b4, scale(N, -pow(4, -1, 7))


def sign(elt, n, omit=0):
    # Actual sign on residues, extracting the indicated labels.
    check(gcd(elt, n) == 1 and (not omit or not n % omit))
    seen = bytearray(n)
    parity = 0
    for i in range(n):
        if seen[i] or (omit and not i % omit):
            continue
        x = i
        parity ^= 1
        while not seen[x]:
            seen[x] = 1
            parity ^= 1
            x = x*elt % n
        check(x == i)
    return -1 if parity else 1


def signs():
    a, b = [], []
    for m in (4, 6, 8, 10):
        N = 4**(m-1)+1
        h = (4**m-1)//5
        x = sign(3, N, 5)
        check(x == -1)
        a.append(x)
        if m >= 8:
            y = sign(7, h)
            check((4**m-1) % 7 and ((4**(m//2))**2-1) % 5 == 0)
            b.append(y)
        print("m,rank,three sign,seven sign", m, h+1, x, b[-1] if m >= 8 else "?")
    check(b == [1, -1])
    # Check the signs for every ambiguity at seven. Bit 1 denotes -1.
    for j in range(4):
        basis = (0b0111, 0b1100, 0b1111, (j << 2)+1)
        span = {0}
        for v in basis:
            span |= {w ^ v for w in span}
        check(len(span) == 16)
    print("sign rank 4 for all four choices at seven")
    check(4*9*25 == 900 and 900*49 == 44100)


def main():
    pell()
    local_models()
    for p, a, s in [(3, 1, 2), (3, 1, 3), (5, 1, 3), (3, 2, 4),
                    (7, 2, 3), (3, 3, 7), (11, 3, 5)]:
        print("q,n,R,coefficient prime", *nonsquare_witness(p, a, s))
    test7()
    signs()


if __name__ == "__main__":
    main()
