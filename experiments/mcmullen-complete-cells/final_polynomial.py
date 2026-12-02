"""final_polynomial.py N R FILE OUT [--matrix] [--contract K] [--delete D] [--contract-set E,..] [--delete-set E,..]

Looks for a biquadratic final polynomial of a uniform chirotope of rank R on N elements: a proof
that no real matrix has these signs of maximal minors (Bokowski and Richter-Gebert).

For R-2 elements T and four more elements a < b < c < d, the minors of a matrix satisfy
  [T a b][T c d] - [T a c][T b d] + [T a d][T b c] = 0.
With the signs of the chirotope, one of the three terms has the sign that the other two do not
have, so its absolute value is the sum of theirs and is larger than each of them. In logarithms
y[B] = log |[B]| this is a pair of strict linear inequalities
  y[B1] + y[B2] > y[S1] + y[S2].
If no y satisfies a set of them, the chirotope has no realization, and linear programming
duality gives positive integers w with  sum of w * (e[B1] + e[B2] - e[S1] - e[S2]) = 0.
OUT lists them, one inequality per line:  w  B1 B2 S1 S2  (each basis as its elements joined by
commas). check_final_polynomial.py verifies such a file with integer arithmetic.

To keep the proof small the program looks at one minor at a time. For each set C of K elements
and each set D of D other elements (both default to 0) it takes the inequalities with C inside
T and with no element of D in a basis, and solves  max eps  subject to  L y >= eps,
-1 <= y <= 1.  eps = 0 proves that the minor, and with it the chirotope, has no realization.
Among the proofs found it writes the one with the fewest inequalities. If no minor gives one,
this proves nothing. With --contract-set or --delete-set it looks at that one minor only.
Needs NumPy and SciPy.

FILE holds the chirotope as one line of signs, the R-subsets in increasing order of their bit
masks; with --matrix it holds a matrix, and the chirotope is the signs of its minors (a control:
no proof may be found). Exit status 0 with a proof, 3 without.
"""
import itertools
import sys
import time
from fractions import Fraction
from math import gcd

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def read_signs(path, n, r, matrix):
    masks = sorted(sum(1 << e for e in c) for c in itertools.combinations(range(n), r))
    if matrix:
        lines = [l.split() for l in open(path)]
        start = max(i for i, l in enumerate(lines) if len(l) == 2 and l[0] == str(n) and l[1] == str(r))
        rows = np.array([[float(t) for t in lines[start + 1 + i]] for i in range(n)])
        bases = np.array([[e for e in range(n) if m >> e & 1] for m in masks])
        dets = np.linalg.det(rows[bases])
        return masks, np.sign(dets).astype(np.int64), np.log(np.abs(dets))
    text = [l.strip() for l in open(path) if l.strip() and set(l.strip()) <= {"+", "-"}][-1]
    assert len(text) == len(masks)
    return masks, np.array([1 if s == "+" else -1 for s in text], dtype=np.int64), None


def inequalities(n, r, masks, sign):
    pos = np.full(1 << n, -1, dtype=np.int64)
    pos[masks] = np.arange(len(masks))
    quads = np.array(list(itertools.combinations(range(n - r + 2), 4)))
    big, small = [], []
    for tau in itertools.combinations(range(n), r - 2):
        t = sum(1 << e for e in tau)
        rest = np.array([e for e in range(n) if e not in tau])
        a, b, c, d = (np.left_shift(1, rest[quads[:, i]]) for i in range(4))
        pairs = [(pos[t | a | b], pos[t | c | d]), (pos[t | a | c], pos[t | b | d]), (pos[t | a | d], pos[t | b | c])]
        s = [sign[pairs[0][0]] * sign[pairs[0][1]], -sign[pairs[1][0]] * sign[pairs[1][1]], sign[pairs[2][0]] * sign[pairs[2][1]]]
        total = s[0] + s[1] + s[2]
        assert (np.abs(total) == 1).all(), "a Grassmann-Pluecker relation fails"
        for j in range(3):
            odd = s[j] == -total
            for i in range(3):
                if i != j:
                    big.append(np.stack([pairs[j][0][odd], pairs[j][1][odd]], 1))
                    small.append(np.stack([pairs[i][0][odd], pairs[i][1][odd]], 1))
    return np.concatenate(big), np.concatenate(small)


def main():
    n, r, path, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
    k = int(sys.argv[sys.argv.index("--contract") + 1]) if "--contract" in sys.argv else 0
    d = int(sys.argv[sys.argv.index("--delete") + 1]) if "--delete" in sys.argv else 0
    t0 = time.time()
    masks, sign, logs = read_signs(path, n, r, "--matrix" in sys.argv)
    big, small = inequalities(n, r, masks, sign)
    marr = np.array(masks)
    inter, union = marr[big[:, 0]] & marr[big[:, 1]], marr[big[:, 0]] | marr[big[:, 1]]
    print("N %d R %d: %d bases, %d inequalities (%.0f s)" % (n, r, len(masks), len(big), time.time() - t0), flush=True)
    if logs is not None:
        slack = logs[big[:, 0]] + logs[big[:, 1]] - logs[small[:, 0]] - logs[small[:, 1]]
        print("the logarithms of the minors of the matrix: smallest left side minus right side %.3g" % slack.min())
    best, proofs, tried = None, 0, 0
    minors = ((c, dl) for c in itertools.combinations(range(n), k) for dl in itertools.combinations([e for e in range(n) if e not in c], d))
    if "--contract-set" in sys.argv or "--delete-set" in sys.argv:
        chosen = [tuple(int(e) for e in sys.argv[sys.argv.index(flag) + 1].split(",")) if flag in sys.argv else () for flag in ("--contract-set", "--delete-set")]
        minors = [tuple(chosen)]
    for contracted, deleted in minors:
        c, dm = sum(1 << e for e in contracted), sum(1 << e for e in deleted)
        rows = np.flatnonzero(((inter & c) == c) & ((union & dm) == 0))
        used, inverse = np.unique(np.concatenate([small[rows], big[rows]], 1), return_inverse=True)
        cols = np.concatenate([inverse.reshape(len(rows), 4), np.full((len(rows), 1), len(used))], 1).ravel()
        a = coo_matrix((np.tile(np.array([1.0, 1.0, -1.0, -1.0, 1.0]), len(rows)), (np.repeat(np.arange(len(rows)), 5), cols)), shape=(len(rows), len(used) + 1))
        cost = np.zeros(len(used) + 1)
        cost[-1] = -1.0
        res = linprog(cost, A_ub=a.tocsr(), b_ub=np.zeros(len(rows)), bounds=[(-1.0, 1.0)] * (len(used) + 1), method="highs-ds")
        assert res.status == 0, res.message
        tried += 1
        if -res.fun < 1e-9:
            proof = exact_weights(big[rows], small[rows], -res.ineqlin.marginals)
            if proof is None:
                print("contract %s, delete %s: eps 0, but the weights did not become exact" % (contracted, deleted), flush=True)
                continue
            proofs += 1
            if best is None or len(proof) < len(best[2]):
                best = (contracted, deleted, proof)
                print("contract %s, delete %s: proof with %d inequalities (%.0f s)" % (contracted, deleted, len(proof), time.time() - t0), flush=True)
    print("%d minors tried, %d with a proof (%.0f s)" % (tried, proofs, time.time() - t0))
    if best is None:
        print("no biquadratic final polynomial in these minors")
        return 3
    name = lambda i: ",".join(str(e) for e in range(n) if masks[i] >> e & 1)
    with open(out, "w") as h:
        for weight, bg, sm in best[2]:
            h.write("%d %s %s %s %s\n" % (weight, name(bg[0]), name(bg[1]), name(sm[0]), name(sm[1])))
    print("proof after contracting %s and deleting %s: %d inequalities, weights up to %d, written to %s" % (best[0], best[1], len(best[2]), max(p[0] for p in best[2]), out))
    return 0


def exact_weights(big, small, w):
    """Positive integer weights near w whose weighted sum of inequalities is exactly zero, or None."""
    keep = np.flatnonzero(w > 1e-9 * w.max())
    for limit in (1, 2, 6, 60, 1000, 10 ** 5, 10 ** 7):
        fr = [Fraction(float(x / w[keep].min())).limit_denominator(limit) for x in w[keep]]
        den = 1
        for f in fr:
            den = den * f.denominator // gcd(den, f.denominator)
        ints = [int(f * den) for f in fr]
        total = {}
        for weight, i in zip(ints, keep):
            for basis, sgn in ((big[i][0], 1), (big[i][1], 1), (small[i][0], -1), (small[i][1], -1)):
                total[basis] = total.get(basis, 0) + sgn * weight
        if all(v == 0 for v in total.values()) and all(x > 0 for x in ints):
            g = 0
            for x in ints:
                g = gcd(g, x)
            return [(x // g, big[i], small[i]) for x, i in zip(ints, keep)]
    return None


sys.exit(main())
