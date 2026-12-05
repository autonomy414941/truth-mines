"""Verifier for the binary number-wall window lengths behind the t-adic Littlewood conjecture over F_2.

For a word s over F_2 and a shift a, the Hankel determinants H_k(a) = det(s_{a+i+j})_{0<=i,j<k} lie on one
diagonal of the number wall of s, and a run of r consecutive vanishing H_k(a) lies in a window (square of
zeros) of side >= r; conversely the main diagonal of a window of side g carries g consecutive zeros.
Berlekamp-Massey on s_a, s_{a+1}, ... gives these zeros: for an infinite sequence H_k(a) != 0 iff k is a
value of the linear complexity profile, and after N+1 terms with complexity L the determinants H_k(a),
L < k <= N+1-L, vanish for every extension of the word.

A word is l-admissible when every run of consecutive H_k(a) that vanish for every extension has length
<= l, and L(l) is the supremum of the lengths of l-admissible binary words.  The t-adic Littlewood
conjecture over F_2 holds iff L(l) is finite for every l.

Checks:
  1. exhaustive search: L(1) = 13 and L(2) = 56, with the node counts and the four extremal words, which
     are images under the Thue-Morse morphism 0 -> 01, 1 -> 10;
  2. the explicit word L3_WITNESS of length 207 has every forced run <= 3, so L(3) >= 207; direct Hankel
     determinants give the same bound on the part of the wall the word determines; both one-letter
     extensions exceed 3; its letters at positions 0 and 2 mod 4 are 0 and 1, so Theta = V^2 + t/(1+t)^4
     with V the odd-position series, and (1+t)^2 V is a 3-admissible word while V has a forced run of 5;
     the 154-term word read from a model of the unconstrained CNF keeps runs <= 3 and has the same pattern;
  3. on 300 random words: at shift 0 the nonzero Hankel orders equal the linear complexity profile, and over
     all shifts the largest forced run is at least the largest visible run of vanishing determinants;
  4. calibration: the Lai-Sprang counterexample over F_3 keeps every window <= 3 on its first 360 terms,
     while the Thue-Morse word has a window of side 62 within 256 terms;
  5. for M = Z + Z sqrt2 + Z sqrt3: the x in Q(sqrt2, sqrt3) with x QM inside QM are the rationals, and
     since x = x * 1 must lie in M, the multiplier ring {x : x M inside M} is Z, with units +-1.
Run: python3 -E -B -O verify.py
"""

import random
from fractions import Fraction

L3_WITNESS = (
    "0111011001110111001001110011001001100111011001100011011000100110001101110011011101100010011000100111"
    "0011011100100011001000110111011001110110001100100011011000110011011100110010011001110010011101110011"
    "0111001"
)
L3_SAT_WORD = (
    "0111011101100111011000100011011000100110001000110111001001110110001000110010001001100111011001110111"
    "011000100110001001110110011000100111001101100111011100"
)
L2_WORDS = {
    "01010110010101101001101001011001010110011010100101011001",
    "01100101011010100110010101100101101001101001010110010101",
    "10011010100101011001101010011010010110010110101001101010",
    "10101001101010010110010110100110101001100101011010100110",
}


def fail(message):
    raise RuntimeError(message)


# ---------------------------------------------------------------- Berlekamp-Massey over F_2

def bm_step(state, recent, N):
    """process u_N (recent: bit i = u_{N-i}); state = (C, B, L, m, max forced or completed run)"""
    C, B, L, m, best = state
    if bin(C & recent).count("1") & 1:
        T = C
        C ^= B << (N - m)
        if 2 * L <= N:
            L, B, m = N + 1 - L, T, N
    run = N + 1 - 2 * L
    if run > best:
        best = run
    return (C, B, L, m, best)


def bm_max_window(word):
    states, recent, best = [], 0, 0
    for idx, bit in enumerate(word):
        recent = (recent << 1) | bit
        new = []
        for a, st in enumerate(states):
            N = idx - a
            new.append(bm_step(st, recent & ((1 << (N + 1)) - 1), N))
        new.append(bm_step((1, 1, 0, -1, 0), bit, 0))
        states = new
        best = max(best, max(st[4] for st in states))
    return best


def exhaustive(l, limit=400):
    """depth-first search over all binary words whose windows stay <= l"""
    counts = [0] * (limit + 1)
    nodes = 0
    stack = [((), [], 0)]
    while stack:
        word, states, recent = stack.pop()
        n = len(word)
        counts[n] += 1
        nodes += 1
        if n == limit:
            fail("search reached the length limit %d for l=%d" % (limit, l))
        for bit in (0, 1):
            r = (recent << 1) | bit
            new = []
            ok = True
            for a, st in enumerate(states):
                N = n - a
                st2 = bm_step(st, r & ((1 << (N + 1)) - 1), N)
                if st2[4] > l:
                    ok = False
                    break
                new.append(st2)
            if not ok:
                continue
            st2 = bm_step((1, 1, 0, -1, 0), bit, 0)
            if st2[4] > l:
                continue
            new.append(st2)
            stack.append((word + (bit,), new, r))
    longest = max(i for i, c in enumerate(counts) if c)
    return longest, counts[: longest + 1], nodes


def extremal_words(l, length):
    """all words of the given length with windows <= l (enumerated by the same search)"""
    out = []
    stack = [((), [], 0)]
    while stack:
        word, states, recent = stack.pop()
        n = len(word)
        if n == length:
            out.append("".join(map(str, word)))
            continue
        for bit in (0, 1):
            r = (recent << 1) | bit
            new = []
            ok = True
            for a, st in enumerate(states):
                N = n - a
                st2 = bm_step(st, r & ((1 << (N + 1)) - 1), N)
                if st2[4] > l:
                    ok = False
                    break
                new.append(st2)
            if ok:
                st2 = bm_step((1, 1, 0, -1, 0), bit, 0)
                if st2[4] <= l:
                    new.append(st2)
                    stack.append((word + (bit,), new, r))
    return sorted(out)


# ---------------------------------------------------------------- direct Hankel determinants over F_2

def det_f2(rows):
    rows = list(rows)
    n = len(rows)
    for c in range(n):
        p = next((r for r in range(c, n) if rows[r] >> c & 1), None)
        if p is None:
            return 0
        rows[c], rows[p] = rows[p], rows[c]
        for r in range(c + 1, n):
            if rows[r] >> c & 1:
                rows[r] ^= rows[c]
    return 1


def hankel_nonzero(s, a, k):
    return det_f2([sum(s[a + i + j] << j for j in range(k)) for i in range(k)])


def visible_max_run(s):
    """longest run of vanishing H_k(a), over the determinants the word fixes (a + 2k - 2 < len)"""
    n, best = len(s), 0
    for a in range(n):
        run = 0
        for k in range(1, (n - a + 1) // 2 + 1):
            if hankel_nonzero(s, a, k):
                run = 0
            else:
                run += 1
                best = max(best, run)
    return best


def bm_profile_values(u):
    """values taken by the linear complexity profile of u (including 0)"""
    C, B, L, m = 1, 1, 0, -1
    values = {0}
    recent = 0
    for N, bit in enumerate(u):
        recent = ((recent << 1) | bit) & ((1 << (N + 1)) - 1)
        if bin(C & recent).count("1") & 1:
            T = C
            C ^= B << (N - m)
            if 2 * L <= N:
                L, B, m = N + 1 - L, T, N
        values.add(L)
    return values


# ---------------------------------------------------------------- prime-field Berlekamp-Massey

def bm_max_window_mod_p(seq, p):
    n, best = len(seq), 0
    for a in range(n):
        u = seq[a:]
        C, B, L, m, b = [1], [1], 0, -1, 1
        for N in range(len(u)):
            d = 0
            for i in range(L + 1):
                if i < len(C):
                    d += C[i] * u[N - i]
            d %= p
            if d:
                coef = d * pow(b, p - 2, p) % p
                sh = N - m
                T = C[:]
                need = len(B) + sh
                if len(C) < need:
                    C = C + [0] * (need - len(C))
                for i, x in enumerate(B):
                    C[i + sh] = (C[i + sh] - coef * x) % p
                if 2 * L <= N:
                    L, B, b, m = N + 1 - L, T, d, N
            best = max(best, N + 1 - 2 * L)
    return best


def lai_sprang_coefficients(p, count):
    """coefficients of t^{-n}, n = 1..count, of sum_k sum_zeta t^{2^k} / (t^{2^{k+1}} - zeta), zeta^{2^{r-1}} = -1"""
    r = 0
    while (p - 1) % (2 ** (r + 1)) == 0:
        r += 1
    roots = [z for z in range(1, p) if pow(z, 2 ** (r - 1), p) == p - 1]
    out = []
    for n in range(1, count + 1):
        odd = n
        while odd % 2 == 0:
            odd //= 2
        j = (odd - 1) // 2
        out.append(sum(pow(z, j, p) for z in roots) % p)
    return out


# ---------------------------------------------------------------- multiplier ring in Q(sqrt2, sqrt3)

def mul_q23(x, y):
    """product in the basis (1, sqrt2, sqrt3, sqrt6) of Q(sqrt2, sqrt3)"""
    a0, a1, a2, a3 = x
    b0, b1, b2, b3 = y
    return (
        a0 * b0 + 2 * a1 * b1 + 3 * a2 * b2 + 6 * a3 * b3,
        a0 * b1 + a1 * b0 + 3 * a2 * b3 + 3 * a3 * b2,
        a0 * b2 + a2 * b0 + 2 * a1 * b3 + 2 * a3 * b1,
        a0 * b3 + a3 * b0 + a1 * b2 + a2 * b1,
    )


def nullspace_dimension(rows, ncols):
    M = [[Fraction(v) for v in row] for row in rows]
    rank = 0
    for c in range(ncols):
        p = next((r for r in range(rank, len(M)) if M[r][c] != 0), None)
        if p is None:
            continue
        M[rank], M[p] = M[p], M[rank]
        for r in range(len(M)):
            if r != rank and M[r][c] != 0:
                f = M[r][c] / M[rank][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[rank])]
        rank += 1
    return ncols - rank


def main():
    # 1. exhaustive search for l = 1, 2
    longest1, counts1, nodes1 = exhaustive(1)
    if (longest1, nodes1) != (13, 112):
        fail("l=1: expected longest 13 with 112 nodes, got %d, %d" % (longest1, nodes1))
    longest2, counts2, nodes2 = exhaustive(2)
    if (longest2, nodes2, counts2[-1]) != (56, 164269, 4):
        fail("l=2: expected longest 56, 164269 nodes, 4 words; got %d, %d, %d" % (longest2, nodes2, counts2[-1]))
    words56 = extremal_words(2, 56)
    if set(words56) != L2_WORDS:
        fail("unexpected extremal words for l=2: %s" % words56)
    if {w[::-1] for w in words56} != set(words56):
        fail("the extremal words for l=2 are not closed under reversal")
    for w in words56:
        s = [int(c) for c in w]
        if bm_max_window(s) != 2 or visible_max_run(s) != 2:
            fail("extremal word %s does not have maximal window 2" % w)
        for bit in (0, 1):
            if bm_max_window(s + [bit]) <= 2:
                fail("extension of %s keeps windows <= 2" % w)
    for w in words56:
        if any(w[2 * i] == w[2 * i + 1] for i in range(28)):
            fail("extremal word %s is not a Thue-Morse image" % w)
    print("l=1: L(1) = 13, nodes 112, words by length", counts1)
    print("l=2: L(2) = 56, nodes 164269, words of length 56:", len(words56))

    # 2. the witness for l = 3
    s3 = [int(c) for c in L3_WITNESS]
    if len(s3) != 207:
        fail("witness length %d" % len(s3))
    if bm_max_window(s3) != 3:
        fail("witness: Berlekamp-Massey window %d" % bm_max_window(s3))
    if visible_max_run(s3) != 3:
        fail("witness: direct Hankel determinant run %d" % visible_max_run(s3))
    for bit in (0, 1):
        if bm_max_window(s3 + [bit]) != 4:
            fail("witness extended by %d: window is not 4" % bit)
    if set(L3_WITNESS[0::4]) != {"0"} or set(L3_WITNESS[2::4]) != {"1"}:
        fail("witness: letters at positions 0, 2 mod 4 are not 0, 1")
    v = s3[1::2]
    w = [v[n] ^ v[n + 2] for n in range(len(v) - 2)]  # fractional part of (t^2 + 1) V
    if bm_max_window(w) != 3 or bm_max_window(v) != 5:
        fail("odd part: (1+t)^2 V has run %d, V has run %d" % (bm_max_window(w), bm_max_window(v)))
    sat_word = [int(c) for c in L3_SAT_WORD]
    if len(sat_word) != 154 or bm_max_window(sat_word) != 3:
        fail("SAT word: length %d, largest forced run %d" % (len(sat_word), bm_max_window(sat_word)))
    if set(L3_SAT_WORD[0::4]) != {"0"} or set(L3_SAT_WORD[2::4]) != {"1"}:
        fail("SAT word: letters at positions 0, 2 mod 4 are not 0, 1")
    print("l=3: the 207-term witness keeps every forced run <= 3, so L(3) >= 207; both extensions reach 4")
    print("     Theta = V^2 + t/(1+t)^4; (1+t)^2 V (%d terms) keeps runs <= 3, V has a run of 5" % len(w))
    print("     the 154-term word from the unconstrained SAT model keeps runs <= 3 and has the same pattern")

    # 3. Berlekamp-Massey against direct Hankel determinants
    rng = random.Random(20261205)
    for trial in range(300):
        n = rng.randint(1, 22)
        u = [rng.randint(0, 1) for _ in range(n)]
        nonzero = {0} | {k for k in range(1, (n + 1) // 2 + 1) if hankel_nonzero(u, 0, k)}
        profile = {v for v in bm_profile_values(u) if v <= (n + 1) // 2}
        if nonzero != profile:
            fail("Hankel determinants and the linear complexity profile disagree on %s" % u)
        if bm_max_window(u) < visible_max_run(u):
            fail("forced runs below determinant runs on %s" % u)
    print("Berlekamp-Massey profile matches direct Hankel determinants on 300 random words")

    # 4. calibration
    ls = lai_sprang_coefficients(3, 360)
    w = bm_max_window_mod_p(ls, 3)
    if w != 3:
        fail("Lai-Sprang series over F_3: window %d on 360 terms" % w)
    tm = [bin(k).count("1") & 1 for k in range(256)]
    wt = bm_max_window(tm)
    if wt != 62:
        fail("Thue-Morse: window %d" % wt)
    print("calibration: Lai-Sprang over F_3 has windows <= 3 on 360 terms; Thue-Morse has a window of side %d in 256 terms" % wt)

    # 5. multiplier ring of Z + Z sqrt2 + Z sqrt3
    basis = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)]
    rows = []
    for g in basis:
        # coefficient of sqrt6 in x * g must vanish, x = (x0, x1, x2, x3)
        column = [mul_q23(e, g)[3] for e in [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]]
        rows.append(column)
    dim = nullspace_dimension(rows, 4)
    if dim != 1 or any(row[0] != 0 for row in rows):
        fail("multipliers of Q + Q sqrt2 + Q sqrt3 are more than the rationals: nullspace dimension %d" % dim)
    print("x (Q + Q sqrt2 + Q sqrt3) lies in Q + Q sqrt2 + Q sqrt3 only for rational x;")
    print("x * 1 in M then forces x in Z, so Z + Z sqrt2 + Z sqrt3 has multiplier ring Z and units +-1")
    print("all checks passed")


if __name__ == "__main__":
    main()
