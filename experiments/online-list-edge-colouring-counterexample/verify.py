"""G8, the 3,3-bipartite graph K_{3,3} with one vertex truncated: chromatic index 3, list chromatic index 3,
and edge-paintability index 4.  Main verifier.

Labels: u1=0, u2=1, w1=2, w2=3, w3=4, t1=5, t2=6, t3=7; edges u_i w_j (i = 1,2; j = 1,2,3), w_j t_j, and the
triangle t1 t2 t3.  Edge k of G8 is vertex k of the line graph H = L(G8) (order of the list G8 below).

Checks:
  1. G8 is cubic and has exactly two 3-edge-colourings up to renaming colours, with opposite Pfaffian signs,
     so chi'(G8) = 3 and its signed 1-factorization sum is 0; the same holds for K_{3,3};
  2. lister-strategy.txt is a winning strategy for Lister in the paint game on H with three tokens per vertex,
     so G8 is not edge 3-paintable;
  3. G8 is 3-edge-choosable: the Nullstellensatz reduction leaves ten admissible colour classes and six
     list assignments, each of which has a proper colouring (with the same pipeline run first on graphs whose
     choosability is known).
Run: python3 -E -B -O verify.py"""

import itertools
import os

HERE = os.path.dirname(os.path.abspath(__file__))
G8 = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 6), (6, 7), (5, 7)]
K33 = [(i, 3 + j) for i in range(3) for j in range(3)]


def fail(message):
    raise RuntimeError(message)


def line_graph(E):
    return len(E), [(i, j) for i, j in itertools.combinations(range(len(E)), 2) if set(E[i]) & set(E[j])]


def neighbour_masks(m, HE):
    nb = [0] * m
    for i, j in HE:
        nb[i] |= 1 << j; nb[j] |= 1 << i
    return nb


# ---------------------------------------------------------------- 1. edge colourings and signs

def crossing_sign(matching):
    """(-1)^(number of crossing pairs a < c < b < d): the sign of the matching's Pfaffian term"""
    s = 1
    for (a, b), (c, d) in itertools.combinations([tuple(sorted(e)) for e in matching], 2):
        if a < c < b < d or c < a < d < b:
            s = -s
    return s


def unordered_colourings(E, k):
    m = len(E)
    m_, HE = line_graph(E)
    nb = neighbour_masks(m, HE)
    col = [-1] * m
    found = []
    def rec(i):
        if i == m:
            found.append(tuple(col)); return
        for c in range(k):
            if all(col[j] != c for j in range(i) if nb[i] >> j & 1):
                col[i] = c; rec(i + 1)
        col[i] = -1
    rec(0)
    classes = {frozenset(frozenset(E[i] for i in range(m) if c[i] == x) for x in range(k)) for c in found}
    return len(found), classes


def check_colourings():
    for name, n, E in (("G8", 8, G8), ("K_{3,3}", 6, K33)):
        if any(sum(v in e for e in E) != 3 for v in range(n)):
            fail(name + " is not cubic")
        ordered, factorizations = unordered_colourings(E, 3)
        signs = []
        for F in factorizations:
            s = 1
            for M in F:
                s *= crossing_sign(M)
            signs.append(s)
        if ordered != 12 or len(factorizations) != 2 or sum(signs) != 0:
            fail("%s: %d colourings, %d factorizations, signed sum %d" % (name, ordered, len(factorizations), sum(signs)))
        print("%s: 12 proper 3-edge-colourings, 2 one-factorizations with signs %s, signed sum 0" % (name, sorted(signs)))
    if unordered_colourings(G8, 2)[0] != 0:
        fail("G8 is 2-edge-colourable")
    print("chi'(G8) = 3")


# ---------------------------------------------------------------- 2. Lister's winning strategy

def check_lister_strategy(path):
    """Entries: 'R U W t' says the induced substate on W is a Lister win (Lister then marks only inside W);
    'M U X t' says Lister marks X.  For a mark, every independent I inside X either leaves a vertex of X \\ I
    with no token, or is extended to a maximal independent J inside X; the state after J is the state after I
    restricted to U \\ J (same tokens), and it must be certified.  Every step lowers |U| + sum t."""
    m, HE = line_graph(G8)
    nb = neighbour_masks(m, HE)
    cert = {}
    with open(path) as f:
        for line in f:
            p = line.split()
            kind, U, X = p[0], int(p[1]), int(p[2])
            t = tuple(int(x) for x in p[3:])
            if kind not in "RM" or len(t) != m or any((t[v] > 0) != bool(U >> v & 1) for v in range(m)):
                fail("malformed certificate line: " + line.strip())
            if (U, t) in cert:
                fail("repeated certificate state")
            cert[(U, t)] = (kind, X)
    for (U, t), (kind, X) in cert.items():
        if X == 0 or X & ~U:
            fail("certificate move outside its state")
        if kind == "R":
            if X == U or (X, tuple(t[v] if X >> v & 1 else 0 for v in range(m))) not in cert:
                fail("restriction not certified")
            continue
        verts = [v for v in range(m) if X >> v & 1]
        for r in range(len(verts) + 1):
            for I in itertools.combinations(verts, r):
                Im = sum(1 << v for v in I)
                if any(nb[v] & Im for v in I):
                    continue
                if any(t[v] == 1 for v in verts if not Im >> v & 1):
                    continue
                J = Im
                for v in verts:
                    if not J >> v & 1 and not nb[v] & J:
                        J |= 1 << v
                U2 = U & ~J
                t2 = tuple((t[v] - (1 if X >> v & 1 else 0)) if U2 >> v & 1 else 0 for v in range(m))
                if U2 == 0 or (U2, t2) not in cert:
                    fail("Painter escapes the certificate")
    if ((1 << m) - 1, (3,) * m) not in cert:
        fail("the initial state is not certified")
    print("lister-strategy.txt: %d certified states; Lister wins the paint game on L(G8) with 3 tokens" % len(cert))


# ---------------------------------------------------------------- 3. offline choosability

def offline_bad_assignments(m, HE, k):
    """Colour classes S of a list assignment that has no colouring must be admissible: no nonempty independent
    I inside S leaves H - I with a nonzero coefficient x^d, d_v <= k-1 - [v in N(I) & S].  Return the admissible
    classes, the multisets of them covering every vertex k times, and those without a proper colouring."""
    nb = neighbour_masks(m, HE)
    indep = [I for I in range(1, 1 << m) if all(not (nb[v] & I) for v in range(m) if I >> v & 1)]
    blocked = {}
    for I in indep:
        poly = {tuple([0] * m): 1}
        for u, v in HE:
            if I >> u & 1 or I >> v & 1:
                continue
            new = {}
            for d, c in poly.items():
                for w, s in ((u, 1), (v, -1)):
                    if d[w] < k - 1:
                        e = list(d); e[w] += 1; e = tuple(e)
                        new[e] = new.get(e, 0) + s * c
            poly = {d: c for d, c in new.items() if c}
        NI = 0
        for v in range(m):
            if I >> v & 1:
                NI |= nb[v]
        caps = {sum(1 << v for v in range(m) if NI >> v & 1 and d[v] == k - 1) for d in poly}
        blocked[I] = caps
    adm = [S for S in range(1, 1 << m)
           if not any(I & ~S == 0 and any(c & S == 0 for c in blocked[I]) for I in indep)]

    def colourable(classes):
        col = [-1] * m
        def rec(v):
            if v == m:
                return True
            for c, S in enumerate(classes):
                if S >> v & 1 and all(col[u] != c for u in range(v) if nb[v] >> u & 1):
                    col[v] = c
                    if rec(v + 1):
                        return True
            col[v] = -1
            return False
        return rec(0)

    covers, bad = [], []
    cnt = [0] * m
    by_low = [[S for S in adm if (S & -S).bit_length() - 1 == v] for v in range(m)]
    chosen = []
    def rec():
        v = next((u for u in range(m) if cnt[u] < k), None)
        if v is None:
            covers.append(list(chosen))
            if not colourable(chosen):
                bad.append(list(chosen))
            return
        def pick(j0, need):
            if need == 0:
                rec(); return
            for j in range(j0, len(by_low[v])):
                S = by_low[v][j]
                if any(cnt[u] >= k for u in range(m) if S >> u & 1):
                    continue
                for u in range(m):
                    if S >> u & 1:
                        cnt[u] += 1
                chosen.append(S)
                pick(j, need - 1)
                chosen.pop()
                for u in range(m):
                    if S >> u & 1:
                        cnt[u] -= 1
        pick(0, k - cnt[v])
    rec()
    return adm, covers, bad


def check_offline():
    cases = [
        ("K_{2,4}, 2-lists", 6, [(i, 2 + j) for i in range(2) for j in range(4)], 2, False),
        ("theta_{2,2,4}, 2-lists", 7, [(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 5), (5, 6), (6, 1)], 2, True),
        ("K_{3,3}, 2-lists", 6, K33, 2, False),
        ("C_5, 2-lists", 5, [(i, (i + 1) % 5) for i in range(5)], 2, False),
        ("K_4, 3-lists", 4, list(itertools.combinations(range(4), 2)), 3, False),
    ]
    m, H = line_graph(K33)
    cases.append(("L(K_{3,3}), 3-lists", m, H, 3, True))
    for name, m, H, k, choosable in cases:
        adm, covers, bad = offline_bad_assignments(m, H, k)
        if (not bad) != choosable:
            fail("offline calibration failed: " + name)
        print("calibration: %s is %schoosable (%d covers, %d uncolourable)" % (name, "" if choosable else "not ", len(covers), len(bad)))
    m, H = line_graph(G8)
    adm, covers, bad = offline_bad_assignments(m, H, 3)
    stars = sorted(sum(1 << i for i, e in enumerate(G8) if v in e) for v in range(8))
    triangle = (1 << 9) | (1 << 10) | (1 << 11)
    net = triangle | (1 << 6) | (1 << 7) | (1 << 8)
    if sorted(adm) != sorted(stars + [triangle, net]) or len(covers) != 6 or bad:
        fail("G8 offline: %d admissible, %d covers, %d uncolourable" % (len(adm), len(covers), len(bad)))
    print("G8: admissible classes = 8 stars, the triangle, the triangle with its 3 pendant edges; "
          "6 covers, all colourable; G8 is 3-edge-choosable")


def main():
    check_colourings()
    check_lister_strategy(os.path.join(HERE, "lister-strategy.txt"))
    check_offline()
    print("chi'(G8) = chi'_l(G8) = 3 < 4 <= chi'_P(G8)")
    print("all checks passed")


if __name__ == "__main__":
    main()
