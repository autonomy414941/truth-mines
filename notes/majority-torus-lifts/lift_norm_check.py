"""Brute-force checks for the lift-size lemma.

(1) Discrete derivative of a character: D_T chi_S = (-2)^|T| chi_S if T is a subset of S, else 0.
(2) Parity of the derivative of a threshold function: for |T| = j and y outside T,
    sum_{S subset T} THR_r(y u S) = C(j-1, r-|y|-1) (mod 2).
(3) The lemma itself on exact lifts: for G = e_h (n = 2^m - 1, h = 2^(m-1)), every
    T with |T| = j <= h has E_y[(D_T G)^2] >= (1/4) Pr_y[D_T MAJ(y) odd].
(4) Parity pattern for MOD_p: D_T [|x| = 0 mod p] is odd on a positive fraction of y.
"""
from itertools import combinations
from math import comb


def D(T, g, y_bits, n):
    """Alternating sum of g over the subcube y + span(T)."""
    j = len(T)
    tot = 0
    for mask in range(1 << j):
        x = y_bits
        for a, i in enumerate(T):
            if mask >> a & 1:
                x |= 1 << i
        tot += (-1) ** (j - bin(mask).count("1")) * g(x)
    return tot


def check_char(n=6):
    for S in range(1 << n):
        chi = lambda x, S=S: (-1) ** bin(x & S).count("1")
        for j in range(1, 4):
            for T in combinations(range(n), j):
                tmask = sum(1 << i for i in T)
                for y in range(1 << n):
                    if y & tmask:
                        continue
                    want = (-2) ** j * chi(y) if (S & tmask) == tmask else 0
                    assert D(T, chi, y, n) == want
    print("character derivative identity: ok (n=6, |T|<=3)")


def check_thr(nmax=9):
    for n in range(2, nmax + 1):
        for r in range(1, n + 1):
            thr = lambda x, r=r: 1 if bin(x).count("1") >= r else 0
            for j in range(1, n):
                T = tuple(range(j))
                for y in range(1 << n):
                    if y & ((1 << j) - 1):
                        continue
                    w = bin(y).count("1")
                    k = r - w - 1
                    want = comb(j - 1, k) % 2 if 0 <= k <= j - 1 else 0
                    assert D(T, thr, y, n) % 2 == want, (n, r, j, w)
    print("threshold derivative parity = C(j-1, r-|y|-1) mod 2: ok (n<=%d)" % nmax)


def check_exact_lift(m=3):
    n = 2 ** m - 1
    h = 2 ** (m - 1)
    G = lambda x: comb(bin(x).count("1"), h)
    maj = lambda x: 1 if bin(x).count("1") >= h else 0
    for x in range(1 << n):
        assert (G(x) - maj(x)) % 2 == 0
    for j in range(1, h + 1):
        T = tuple(range(j))
        ys = [y for y in range(1 << n) if not y & ((1 << j) - 1)]
        lhs = sum(D(T, G, y, n) ** 2 for y in ys) / len(ys)
        odd = sum(D(T, maj, y, n) % 2 for y in ys) / len(ys)
        assert lhs >= odd / 4 - 1e-12
        print("  n=%d j=%d  E[(D_T G)^2]=%.4f  Pr[odd]=%.4f" % (n, j, lhs, odd))
    print("lemma on the exact lift e_h: ok")


def check_modp(n=12):
    for p in (3, 5, 7):
        f = lambda x, p=p: 1 if bin(x).count("1") % p == 0 else 0
        for j in (1, 2, 4):
            T = tuple(range(j))
            ys = [y for y in range(1 << n) if not y & ((1 << j) - 1)]
            odd = sum(D(T, f, y, n) % 2 for y in ys) / len(ys)
            print("  MOD_%d n=%d j=%d  Pr[D_T f odd]=%.4f  (2/p=%.4f)" % (p, n, j, odd, 2 / p))


if __name__ == "__main__":
    check_char()
    check_thr()
    check_exact_lift(3)
    check_modp()
