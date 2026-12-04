"""Independent exact leaf-by-leaf polarization of the permanent and its minors."""

import os
from fractions import Fraction as Fr
from itertools import permutations, combinations_with_replacement

PERMS = list(permutations(range(3)))
TRIPLES = list(combinations_with_replacement(range(4), 3))
H = Fr(1, 2)

def pmat(img):
    return tuple(Fr(1) if img[i] == j else Fr(0) for i in range(3) for j in range(3))

def lin(a, X, b, Y):
    return tuple(a * x + b * y for x, y in zip(X, Y))

def face(zi, zj):
    return [pmat(p) for p in sorted(p for p in PERMS if p[zi] != zj)]

def phi_per(X, Y, Z):
    s = Fr(0)
    for t in permutations((X, Y, Z)):
        for p in PERMS:
            s += t[0][p[0]] * t[1][3 + p[1]] * t[2][6 + p[2]]
    return s / 6

def q_minor(i, j, X, Y):
    r = [k for k in range(3) if k != i]
    c = [k for k in range(3) if k != j]
    e = lambda M, a, b: M[3 * r[a] + c[b]]
    return (e(X, 0, 0) * e(Y, 1, 1) + e(Y, 0, 0) * e(X, 1, 1)
            + e(X, 0, 1) * e(Y, 1, 0) + e(Y, 0, 1) * e(X, 1, 0)) / 2

def q3(i, j, X, Y, Z):
    return (q_minor(i, j, X, Y) + q_minor(i, j, X, Z) + q_minor(i, j, Y, Z)) / 3

def precompute(V):
    out = []
    for t in TRIPLES:
        X, Y, Z = V[t[0]], V[t[1]], V[t[2]]
        p3 = phi_per(X, Y, Z)
        sa = q3(0, 0, X, Y, Z) + q3(1, 1, X, Y, Z)
        sb = q3(0, 1, X, Y, Z) + q3(1, 0, X, Y, Z)
        s1 = q3(2, 2, X, Y, Z)
        out.append((p3, sa, sb, s1))
    return out

def val(pre, c):
    a = (1 + c) / 2
    b = (1 - c) / 2
    return a * a + b * b + 2 * pre[0] - a * pre[1] - b * pre[2] - pre[3]

def check_leaf(V, c0, c1):
    cm = (c0 + c1) / 2
    n = 0
    for k, pre in enumerate(precompute(V)):
        f0, fm, f1 = val(pre, c0), val(pre, cm), val(pre, c1)
        for b in (f0, 2 * fm - (f0 + f1) / 2, f1):
            n += 1
            if b < 0:
                raise ValueError("negative coefficient %s at triple %s c=[%s,%s] verts=%s"
                                 % (b, TRIPLES[k], c0, c1, V))
    if n != 60:
        raise RuntimeError("coefficient count %d != 60" % n)
    return n

def tokenize(line):
    s = "".join(line.split())
    toks, i = [], 0
    while i < len(s):
        ch = s[i]
        if ch in ".c":
            toks.append(ch)
            i += 1
        elif ch in "0123" and i + 1 < len(s) and s[i + 1] in "0123":
            if s[i] == s[i + 1]:
                raise ValueError("degenerate edge token %r" % s[i:i + 2])
            toks.append(s[i:i + 2])
            i += 2
        else:
            raise ValueError("bad token at %d: %r" % (i, s[i:i + 2]))
    return toks

def run_tree(toks, V0, c0, c1):
    stack = [(list(V0), c0, c1)]
    pos = leaves = coeffs = 0
    while stack:
        if pos >= len(toks):
            raise ValueError("tree truncated")
        V, a, b = stack.pop()
        t = toks[pos]
        pos += 1
        if t == ".":
            coeffs += check_leaf(V, a, b)
            leaves += 1
        elif t == "c":
            m = (a + b) / 2
            stack.append((V, m, b))
            stack.append((V, a, m))
        else:
            i, j = int(t[0]), int(t[1])
            M = lin(H, V[i], H, V[j])
            A = list(V)
            A[i] = M
            B = list(V)
            B[j] = M
            stack.append((B, a, b))
            stack.append((A, a, b))
    if pos != len(toks):
        raise ValueError("trailing tokens in tree")
    return leaves, coeffs

def main():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "facet-trees.txt")
    with open(path) as f:
        lines = [l for l in f.read().splitlines() if l.strip()]
    if len(lines) != 4:
        raise ValueError("expected 4 tree lines, got %d" % len(lines))
    T00, T01, T22 = face(0, 0), face(0, 1), face(2, 2)
    I, CYC = pmat((0, 1, 2)), pmat((2, 0, 1))
    iI, iC = T01.index(I), T01.index(CYC)
    M = lin(Fr(19, 20), I, Fr(1, 20), CYC)
    P1 = list(T01)
    P1[iI] = M
    P2 = list(T01)
    P2[iC] = M
    cells = [("(0,0)", T00), ("(0,1)a", P1), ("(0,1)b", P2), ("(2,2)", T22)]
    expected = [4, 76, 88, 4]
    tl = tc = 0
    got = []
    for (name, V), line in zip(cells, lines):
        l, c = run_tree(tokenize(line), V, Fr(0), Fr(7, 8))
        got.append(l)
        tl += l
        tc += c
        print("%s: %d leaves, %d coefficients ok" % (name, l, c))
    if got != expected:
        raise ValueError("leaf counts %s != %s" % (got, expected))
    if tl != 172 or tc != 172 * 60:
        raise ValueError("totals %d leaves, %d coefficients" % (tl, tc))
    print("OK: %d leaves, %d coefficients, all nonnegative" % (tl, tc))

    first_tree = tokenize(lines[0])
    for tokens, expected_reason in (
        (["."], "negative coefficient"),
        (first_tree[:-1], "tree truncated"),
        (first_tree + ["."], "trailing tokens"),
    ):
        try:
            run_tree(tokens, T00, Fr(0), Fr(7, 8))
        except ValueError as error:
            if expected_reason not in str(error):
                raise
        else:
            raise ArithmeticError("accepted an invalid certificate")
    print("OK: unsplit face, truncated tree and trailing tokens rejected")

if __name__ == "__main__":
    main()
