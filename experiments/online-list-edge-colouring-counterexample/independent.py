"""Independent checks for G8 (K_{3,3} with one vertex truncated), written without the code of verify.py.

  1. one-factorizations from perfect matchings: G8 has exactly two decompositions into three perfect matchings,
     and their Pfaffian signs (parity of the permutation a1 b1 a2 b2 ...) are opposite;
  2. lister-strategy.txt, read as a game on the edges of G8: Painter answers with any matching of the marked
     edges (maximal or not), and each resulting state must contain a certified state on a subset of its edges
     with at least as many tokens per edge (Lister then plays that strategy and never marks the other edges).
     The actual game state therefore always contains a certified state; each actual round lowers the number of
     uncoloured edges plus tokens, so the game ends, and it cannot end with every edge coloured;
  3. offline 3-edge-choosability from nullstellensatz-witnesses.txt: each witness coefficient is recomputed by
     summing signs over the orientations with the given out-degrees (Alon-Tarsi expansion), every vertex set
     other than the ten listed classes is ruled out by a witness, and every multiset of listed classes that
     covers each edge three times is checked for a proper colouring by brute force.
Run: python3 -E -B -O independent.py"""

import itertools
import os

HERE = os.path.dirname(os.path.abspath(__file__))
EDGES = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 6), (6, 7), (5, 7)]
NE = len(EDGES)


def fail(message):
    raise RuntimeError(message)


def touching(i, j):
    return i != j and bool(set(EDGES[i]) & set(EDGES[j]))


def is_matching(edge_ids):
    seen = set()
    for i in edge_ids:
        for v in EDGES[i]:
            if v in seen:
                return False
            seen.add(v)
    return True


def permutation_sign(seq):
    inv = sum(1 for a, b in itertools.combinations(seq, 2) if a > b)
    return -1 if inv % 2 else 1


def check_factorizations():
    pms = [M for M in itertools.combinations(range(NE), 4) if is_matching(M)]
    facts = []
    for A, B, C in itertools.combinations(pms, 3):
        if len(set(A) | set(B) | set(C)) == NE:
            facts.append((A, B, C))
    signs = []
    for F in facts:
        s = 1
        for M in F:
            seq = []
            for i in sorted(M, key=lambda i: min(EDGES[i])):
                seq += sorted(EDGES[i])
            s *= permutation_sign(seq)
        signs.append(s)
    if len(facts) != 2 or sorted(signs) != [-1, 1]:
        fail("factorizations %d with signs %s" % (len(facts), signs))
    print("G8 has %d perfect matchings and exactly 2 one-factorizations, of opposite sign" % len(pms))


def check_strategy():
    cert = []
    with open(os.path.join(HERE, "lister-strategy.txt")) as f:
        for line in f:
            p = line.split()
            U = frozenset(i for i in range(NE) if int(p[1]) >> i & 1)
            X = frozenset(i for i in range(NE) if int(p[2]) >> i & 1)
            tok = tuple(int(x) for x in p[3:])
            cert.append((p[0], U, X, {i: tok[i] for i in U}))
    index = {}
    for kind, U, X, tok in cert:
        index[(U, tuple(sorted(tok.items())))] = (kind, X)

    def covered(U, tok):
        """a certified state (W, s) with W inside U and s >= tok on W: Painter does no better in (U, tok)"""
        for kind, W, X, s in cert:
            if W <= U and all(s[i] >= tok[i] for i in W):
                return True
        return False

    for kind, U, X, tok in cert:
        if not X or not X <= U:
            fail("move outside state")
        if kind == "R":
            if X == U or not any(W == X and s == {i: tok[i] for i in X} for k2, W, X2, s in cert):
                fail("restriction step not certified")
            continue
        if kind != "M":
            fail("unknown entry")
        for r in range(len(X) + 1):
            for F in itertools.combinations(sorted(X), r):
                if not is_matching(F):
                    continue
                left = X - set(F)
                if any(tok[i] == 1 for i in left):
                    continue
                U2 = U - set(F)
                tok2 = {i: tok[i] - (1 if i in left else 0) for i in U2}
                if not U2 or not covered(U2, tok2):
                    fail("Painter colours %s and escapes" % (F,))
    start = frozenset(range(NE))
    if not any(W == start and all(s[i] == 3 for i in W) for k, W, X, s in cert):
        fail("initial state missing")
    print("Lister strategy re-checked on the edges of G8 against every matching Painter may colour: "
          "G8 is not edge 3-paintable")


def coefficient(removed, d):
    """coefficient of prod_{i<j touching, i,j not removed} (x_i - x_j) at x^d, by summing over orientations"""
    pairs = [(i, j) for i, j in itertools.combinations(range(NE), 2)
             if touching(i, j) and i not in removed and j not in removed]
    need = list(d)
    total = 0
    left = [0] * NE
    for i, j in pairs:
        left[i] += 1; left[j] += 1
    def rec(k, sign):
        nonlocal total
        if k == len(pairs):
            if all(x == 0 for x in need):
                total += sign
            return
        i, j = pairs[k]
        left[i] -= 1; left[j] -= 1
        for take, s in ((i, 1), (j, -1)):
            other = j if take == i else i
            if need[take] > 0:
                need[take] -= 1
                if need[other] <= left[other] and need[take] <= left[take]:
                    rec(k + 1, sign * s)
                need[take] += 1
        left[i] += 1; left[j] += 1
    rec(0, 1)
    return total


def check_offline():
    admissible = None
    witnesses = []
    with open(os.path.join(HERE, "nullstellensatz-witnesses.txt")) as f:
        for line in f:
            p = line.split()
            if not p or p[0].startswith("#"):
                continue
            if p[0] == "admissible":
                admissible = [int(x) for x in p[1:]]
            elif p[0] == "witness":
                I = int(p[1]); d = [int(x) for x in p[2:]]
                witnesses.append((I, d))
            else:
                fail("bad witness line")
    nbr = [sum(1 << j for j in range(NE) if touching(i, j)) for i in range(NE)]
    rules = []
    for I, d in witnesses:
        Iset = {v for v in range(NE) if I >> v & 1}
        if not Iset or any(nbr[v] & I for v in Iset):
            fail("witness set is not independent")
        edges_left = sum(1 for i, j in itertools.combinations(range(NE), 2)
                         if touching(i, j) and i not in Iset and j not in Iset)
        if any(d[v] for v in Iset) or any(x > 2 for x in d) or sum(d) != edges_left:
            fail("witness exponents malformed")
        if coefficient(Iset, d) == 0:
            fail("witness coefficient vanishes")
        NI = 0
        for v in Iset:
            NI |= nbr[v]
        rules.append((I, sum(1 << v for v in range(NE) if NI >> v & 1 and d[v] == 2)))
    for S in range(1, 1 << NE):
        ruled = any(I & ~S == 0 and cap & S == 0 for I, cap in rules)
        if ruled == (S in admissible):
            fail("class %d: ruled out %s, listed %s" % (S, ruled, S in admissible))
    print("%d witness coefficients are nonzero; they rule out every colour class except the %d listed"
          % (len(witnesses), len(admissible)))
    covers = 0
    # a cover uses each vertex 3 times, so it has at most 3 * NE / (smallest class size) classes
    smallest = min(bin(S).count("1") for S in admissible)
    for r in range(1, 3 * NE // smallest + 1):
        for combo in itertools.combinations_with_replacement(admissible, r):
            if any(sum(S >> v & 1 for S in combo) != 3 for v in range(NE)):
                continue
            covers += 1
            options = [[c for c, S in enumerate(combo) if S >> v & 1] for v in range(NE)]
            if not any(all(col[i] != col[j] for i, j in itertools.combinations(range(NE), 2) if touching(i, j))
                       for col in itertools.product(*options)):
                fail("an admissible list assignment has no colouring")
    if covers != 6:
        fail("expected 6 covers, found %d" % covers)
    print("the %d list assignments built from admissible classes are all colourable: G8 is 3-edge-choosable" % covers)


def main():
    check_factorizations()
    check_strategy()
    check_offline()
    print("all checks passed")


if __name__ == "__main__":
    main()
