"""Marking stress test for the full Dwork sextic at 13.

Recomputes the two relevant Frobenius spectra and the adjoint copies.
The matrices below test transport on the plane at split coefficient primes.
They are constructed from the actual degree-two polynomials. Availability
of the prescribed simultaneous Galois conjugators is a separate theorem.
"""
from fractions import Fraction as F
from itertools import permutations
from math import isqrt

from PowerCheck import (LABELS, Sums, charpoly_data, check, discr, finite_certificate,
                        is_prime, mul, conj, show)
from SexticCheck import shift, hodge


def data():
    char = tuple(map(int, LABELS["A"]))
    labels = {shift(b, -b[0]) for b in permutations(char)}
    check(len(labels) == 30 and all(hodge(b) == (1, 2, 3) for b in labels))
    print("translated adjoint labels", len(labels), "1171 plus copies", 1171+len(labels))
    lo, hi = [charpoly_data(Sums(p, 1), Sums(p, 2), 13) for p in (31, 97)]
    finite_certificate(97, 13, hi, 19)
    print("31 at 13", show(tuple(lo[v] for v in LABELS)))
    for name in "VBC":
        check(lo[name][1].denominator > 1)
    T, det = lo["U"]
    check(any(t.denominator > 1 for t in T) and det == (-1, 0))
    T, det = lo["W"]
    check(mul(T, conj(T))[0]-2 == lo["A"][1] == F(-35, 31))
    _, P = discr(lo["D"])
    s = F(isqrt(P.numerator), isqrt(P.denominator))
    check(s*s == P and lo["D"][0] == 1)
    adj = [(lo["D"][2]+i*s)/2 for i in (1, -1)]
    check(adj == [F(13, 31), F(-50, 31)])
    check(lo["H"] == (-1, F(-46, 31)))
    yy = lo["H"][1]**2-2
    check(yy.denominator > 1)
    print("adjoint ratios plus inverses, D and H after squaring H", show((*adj, yy, yy)))
    return [lo["W"], hi["W"]]


def mm(a, b, q):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in (0, 1)) % q
                       for j in (0, 1)) for i in (0, 1))


def shear(t):
    return ((1, t), (0, 1))


def rank(A, p):
    rows, h = [list(v) for v in A], 0
    for j in range(len(rows[0])):
        i = next((k for k in range(h, len(rows)) if rows[k][j] % p), None)
        if i is None:
            continue
        rows[h], rows[i] = rows[i], rows[h]
        u = pow(rows[h][j], -1, p)
        for k in range(h+1, len(rows)):
            z = rows[k][j]*u % p
            rows[k] = [(x-z*y) % p for x, y in zip(rows[k], rows[h])]
        h += 1
    return h


def commutator(M, p):
    sl = [((1, 0), (0, -1)), ((0, 1), (0, 0)), ((0, 0), (1, 0))]
    pairs = [(mm(B, M, p), mm(M, B, p)) for B in sl]
    return [[(l[i][j]-r[i][j]) % p for l, r in pairs] for i in (0, 1) for j in (0, 1)]


def reduce(x, q):
    return x.numerator*pow(x.denominator, -1, q) % q


def hensel(a, b, sol, p, n):
    # Root of X^2-aX+b, with a,b specified modulo p^n.
    q, x = p, sol
    for _ in range(n-1):
        v = (x*x-a*x+b)
        check(v % q == 0)
        x += q*(-(v//q)*pow(2*x-a, -1, p) % p)
        q *= p
    check((x*x-a*x+b) % q == 0)
    return x


def sample(data, p, k=4):
    z = next(x for x in range(p) if (x*x-x+1) % p == 0)
    q = p**(k+1)
    zz = hensel(1, 1, z, p, k+1)

    def red(pair):
        return (reduce(pair[0], q)+zz*reduce(pair[1], q)) % q

    matrices = []
    for poly in data:
        a, b = map(red, poly)
        roots = [x for x in range(p) if (x*x-a*x+b) % p == 0]
        if len(roots) != 2:
            return False
        x, y = [hensel(a, b, t, p, k+1) for t in roots]
        check((x+y-a) % q == (x*y-b) % q == 0 and (x*y) % p != 0)
        matrices.append(((x, 0), (0, y)))
    B, C = matrices
    A = commutator(B, p)
    check(rank(A, p) == rank(commutator(C, p), p) == rank(A+commutator(C, p), p) == 2)
    H = ((1, 0), (0, -1))
    for t in [1, p**k]:
        N = mm(mm(shear(t), C, q), shear(-t), q)
        check(N[0][0] == C[0][0] and N[1][1] == C[1][1] and N[1][0] == 0)
        check(N[0][1] % t == 0 and (N[0][1]//t) % p != 0)
        check(mm(N, H, q) != mm(H, N, q))
        if t == 1:
            check(rank(A+commutator(N, p), p) == 3)
        else:
            check(rank(A+commutator(N, p), p) == 2)
            check(all((N[i][j]-C[i][j]) % p**k == 0 for i in (0, 1) for j in (0, 1)))
    return True


def main():
    plane = data()
    split = [p for p in range(7, 1100, 6) if is_prime(p) and p not in (31, 97)
             and sample(plane, p)]
    check(len(split) >= 10)
    print("two split and simple plane polynomials", len(split), split)
    print("aligned versus sheared common fixed rank mod l", 1, 0)
    print("depth four shear invisible mod l^4, diagonal stops commuting mod l^5")


if __name__ == "__main__":
    main()
