"""realize.py N R TARGET OUT SECONDS SEED [--from-matrix] [--start FILE] [--polish]

Looks for a real N x R matrix whose maximal minors have the signs of a given chirotope.
TARGET holds the chirotope: its last line of + and - (one sign for each R-subset in increasing
order of bit masks), or with --from-matrix the signs of the minors of the last matrix in TARGET.

The search is a gradient descent on the rows (kept at unit length): every minor whose signed
value is below a margin is pushed up. It starts from random rows, or with --start from the last
matrix in FILE. OUT receives the best matrix seen: fewest minors with the wrong sign, then the
largest smallest minor. The program stops at the first matrix with all signs right.
With --start FILE --polish the start matrix must already have all signs right; the program then
raises its smallest minor until SECONDS are over (the rows keep unit length), so that the matrix
can be rounded to small integers.
Failing to find a matrix says nothing about realizability.
"""
import itertools
import sys
import time

import numpy as np

from matrix_file import last_matrix


def matrix_of(path):
    return np.array([[float(t) for t in row] for row in last_matrix(path)[2]])


def raise_minors(v, bases, chi, out, seconds, n, r):
    """Raises the smallest signed minor of a matrix that already has all signs right."""
    t0 = time.time()
    v = v / np.linalg.norm(v, axis=1, keepdims=True)
    d = chi * np.linalg.det(v[bases])
    if (d <= 0).any():
        print("the start matrix has %d minors with the wrong sign" % int((d <= 0).sum()))
        return 3
    best_v, best_min, first = v.copy(), float(d.min()), float(d.min())
    rate, steps, back = 1e-7, 0, 0
    while time.time() - t0 < seconds:
        sub = v[bases]
        d = chi * np.linalg.det(sub)
        low_now = float(d.min())
        if low_now <= 0.7 * best_min:
            # too far: go back to the best matrix with a shorter step
            v, rate, back = best_v.copy(), rate * 0.5, back + 1
            continue
        if low_now > best_min:
            best_v, best_min = v.copy(), low_now
            rate *= 1.05
        low = d < 1.3 * low_now
        cof = np.linalg.det(sub[low])[:, None, None] * np.transpose(np.linalg.inv(sub[low]), (0, 2, 1))
        g = np.zeros_like(v)
        # each of the smallest minors pulls with the same weight
        np.add.at(g, bases[low], (chi[low] / d[low])[:, None, None] * cof)
        g -= (g * v).sum(1, keepdims=True) * v
        v = v + rate * g / (np.abs(g).max() + 1e-300)
        v /= np.linalg.norm(v, axis=1, keepdims=True)
        steps += 1
        if steps % 2000 == 0:
            print("step %d: smallest minor %.3g, step length %.3g, steps back %d (%.0f s)" % (steps, best_min, rate, back, time.time() - t0), flush=True)
    np.savetxt(out, best_v, fmt="%.17g", header="%d %d" % (n, r), comments="")
    print("smallest minor raised from %.3g to %.3g in %d steps; written to %s" % (first, best_min, steps, out))
    return 0


def main():
    n, r, path, out, seconds, seed = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4], float(sys.argv[5]), int(sys.argv[6])
    polish = "--polish" in sys.argv
    start = sys.argv[sys.argv.index("--start") + 1] if "--start" in sys.argv else None
    rng = np.random.default_rng(seed)
    masks = sorted(sum(1 << e for e in c) for c in itertools.combinations(range(n), r))
    bases = np.array([[e for e in range(n) if m >> e & 1] for m in masks])
    if "--from-matrix" in sys.argv:
        chi = np.sign(np.linalg.det(matrix_of(path)[bases]))
    else:
        signs = [l.strip() for l in open(path) if l.strip() and set(l.strip()) <= {"+", "-"}][-1]
        assert len(signs) == len(masks)
        chi = np.array([1.0 if s == "+" else -1.0 for s in signs])
    t0 = time.time()
    best_key, trial = (len(masks) + 1, 0.0), 0

    def keep(v, wrong, low):
        nonlocal best_key
        key = (wrong, -low)
        if key < best_key:
            best_key = key
            np.savetxt(out, v, fmt="%.17g", header="%d %d" % (n, r), comments="")

    if polish:
        if not start:
            sys.exit("--polish needs --start FILE")
        return raise_minors(matrix_of(start), bases, chi, out, seconds, n, r)
    while time.time() - t0 < seconds:
        trial += 1
        v = matrix_of(start) if start and trial == 1 else rng.normal(size=(n, r))
        v /= np.linalg.norm(v, axis=1, keepdims=True)
        m1 = np.zeros_like(v)
        m2 = np.zeros_like(v)
        margin, rate, best, stall = 0.02, 0.01, len(masks) + 1, 0
        if start and trial == 1:
            rate = 1e-4
        for it in range(1, 10 ** 9):
            sub = v[bases]
            d = chi * np.linalg.det(sub)
            wrong = int((d <= 0).sum())
            keep(v, wrong, float(d.min()))
            if wrong == 0:
                print("realized in trial %d after %d steps (%.0f s); smallest |minor| %.3g; written to %s" % (trial, it, time.time() - t0, d.min(), out))
                return 0
            if wrong < best:
                best, stall = wrong, 0
            else:
                stall += 1
            if stall > 3000 or time.time() - t0 > seconds:
                break
            low = d < margin
            # the gradient of a determinant is the determinant times the inverse transpose
            cof = np.linalg.det(sub[low])[:, None, None] * np.transpose(np.linalg.inv(sub[low]), (0, 2, 1))
            g = np.zeros_like(v)
            np.add.at(g, bases[low], -chi[low][:, None, None] * cof)
            g -= (g * v).sum(1, keepdims=True) * v
            m1 = 0.9 * m1 + 0.1 * g
            m2 = 0.999 * m2 + 0.001 * g * g
            v -= rate * (m1 / (1 - 0.9 ** it)) / (np.sqrt(m2 / (1 - 0.999 ** it)) + 1e-12)
            v /= np.linalg.norm(v, axis=1, keepdims=True)
            if it % 500 == 0:
                margin = max(margin * 0.8, 1e-4)
                rate = max(rate * 0.9, 1e-4)
        print("trial %d: fewest wrong signs %d of %d (%.0f s)" % (trial, best, len(masks), time.time() - t0), flush=True)
    print("not realized: fewest wrong signs %d; that matrix is in %s" % (best_key[0], out))
    return 3


sys.exit(main())
