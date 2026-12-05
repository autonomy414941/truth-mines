"""Independent check of the binary window lengths through continued fractions (no Berlekamp-Massey).

Rational Theta satisfies the t-adic Littlewood conjecture (multiply by its denominator).  An irrational
Theta = sum_n s_n t^{-n-1} in F_2((1/t)) fails it iff the partial quotients of index >= 1 of t^a Theta have
bounded degree over all a >= 0 (Adiceam-Nesharim-Lunnon, Theorem 2.2).  For a finite word, the shifted
series s_a, s_{a+1}, ... truncated to M = len - a terms is g(t)/t^M with g = sum_i s_{a+i} t^{M-1-i}.  Its convergent denominators have degrees
D_0 = 0 < D_1 < ...; the step D_j -> D_{j+1} is fixed by the M terms when D_j + D_{j+1} <= M, and a partial
quotient of degree d gives a window of side d - 1.  After the last fixed D_j the next partial quotient has degree
at least M - 2 D_j + 1 for every extension (when the series terminates, that last gap is the run M - 2 D_j).
A word "keeps windows <= l" when all these sides are <= l.

Checks:
  1. exhaustive search: the longest binary words keeping windows <= 1 have length 13 (112 search nodes) and
     those keeping windows <= 2 have length 56 (164269 nodes, four words of length 56);
  2. the 207-term word in the README keeps windows <= 3, with a window of side exactly 3;
  3. reversing a word does not change its largest window (300 random words).
Run: python3 -E -B -O independent.py
"""

import random

L3_WITNESS = (
    "0111011001110111001001110011001001100111011001100011011000100110001101110011011101100010011000100111"
    "0011011100100011001000110111011001110110001100100011011000110011011100110010011001110010011101110011"
    "0111001"
)
WORDS56 = {
    "01010110010101101001101001011001010110011010100101011001",
    "01100101011010100110010101100101101001101001010110010101",
    "10011010100101011001101010011010010110010110101001101010",
    "10101001101010010110010110100110101001100101011010100110",
}


def fail(message):
    raise RuntimeError(message)


def largest_side(g, M):
    """largest window side forced by the M-term series g(t)/t^M, via the Euclidean algorithm"""
    a, b = 1 << M, g
    D = 0
    best = 0
    while b:
        dq = a.bit_length() - b.bit_length()
        if D + (D + dq) > M:
            break
        best = max(best, dq - 1)
        while a and a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
        D += dq
    return max(best, M - 2 * D)


def word_largest_side(word):
    n = len(word)
    best = 0
    for a in range(n):
        g = 0
        for bit in word[a:]:
            g = (g << 1) | bit
        best = max(best, largest_side(g, n - a))
    return best


def shift_within(g, M, l):
    a, b = 1 << M, g
    D = 0
    while b:
        dq = a.bit_length() - b.bit_length()
        if D + (D + dq) > M:
            break
        if dq - 1 > l:
            return False
        while a and a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
        D += dq
    return M - 2 * D <= l


def search(l, limit=400):
    """all binary words keeping windows <= l; g[a] holds the polynomial of the suffix starting at a"""
    nodes = 0
    by_length = {}
    stack = [([], "")]
    while stack:
        g, word = stack.pop()
        n = len(g)
        nodes += 1
        by_length.setdefault(n, []).append(word)
        if n >= limit:
            fail("search reached the length limit")
        for bit in (0, 1):
            h = [(x << 1) | bit for x in g]
            h.append(bit)
            m = n + 1
            if all(shift_within(h[a], m - a, l) for a in range(m - 1, -1, -1)):
                stack.append((h, word + str(bit)))
    longest = max(by_length)
    return longest, nodes, sorted(by_length[longest])


def main():
    longest, nodes, words = search(1)
    if (longest, nodes) != (13, 112):
        fail("windows <= 1: longest %d, nodes %d" % (longest, nodes))
    print("windows <= 1: longest words have length 13 (%d of them), 112 nodes" % len(words))

    longest, nodes, words = search(2)
    if (longest, nodes) != (56, 164269) or set(words) != WORDS56:
        fail("windows <= 2: longest %d, nodes %d, words %s" % (longest, nodes, words))
    print("windows <= 2: longest words have length 56 (the four listed words), 164269 nodes")

    s = [int(c) for c in L3_WITNESS]
    side = word_largest_side(s)
    if len(s) != 207 or side != 3:
        fail("207-term word: largest window %d" % side)
    print("the 207-term word keeps windows <= 3 (largest side 3)")

    rng = random.Random(7)
    for trial in range(300):
        u = [rng.randint(0, 1) for _ in range(rng.randint(1, 48))]
        if word_largest_side(u) != word_largest_side(u[::-1]):
            fail("reversal changes the largest window of %s" % u)
    print("reversal keeps the largest window on 300 random words")
    print("all checks passed")


if __name__ == "__main__":
    main()
