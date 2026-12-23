# Are the pieces Q_M skew Specht modules whose rows are the cells of M?
#
# For a piece with decomposition dec (nu -> multiplicity) and matrix M, try every ordering of the non-zero
# cells of M and every way of stacking consecutive rows into a skew shape D, and compare the
# Littlewood-Richardson expansion of s_D with dec.
# Usage: python3 skewfit.py pickle_from_qm [all]
import sys, pickle, itertools, functools
from collections import defaultdict

def lr_expand(rows):
    """rows: list of (offset, length), offsets weakly decreasing, offset+length weakly decreasing (a skew shape,
    row r occupying columns offset..offset+length-1).  Returns dict nu -> LR coefficient."""
    cells = []
    for r, (o, l) in enumerate(rows):
        for c in range(o + l - 1, o - 1, -1):      # reading order: right to left, top to bottom
            cells.append((r, c))
    res = defaultdict(int)
    fill = {}
    content = []
    def rec(k):
        if k == len(cells):
            res[tuple(content)] += 1; return
        r, c = cells[k]
        # constraints: row weakly increasing left to right => value <= right neighbour (already filled)
        hi = fill.get((r, c + 1), None)
        lo = 1
        up = fill.get((r - 1, c), None)
        if up is not None: lo = up + 1
        maxv = len(content) + 1
        if hi is not None: maxv = min(maxv, hi)
        for v in range(lo, maxv + 1):
            # lattice condition: count(v) < count(v-1) before adding (v > 1)
            cv = content[v - 1] if v - 1 < len(content) else 0
            if v > 1 and cv + 1 > content[v - 2]: continue
            if v - 1 < len(content): content[v - 1] += 1
            else: content.append(1)
            fill[(r, c)] = v
            rec(k + 1)
            del fill[(r, c)]
            if content[v - 1] == 1 and v == len(content): content.pop()
            else: content[v - 1] -= 1
    rec(0)
    return dict(res)

def stackings(lengths):
    """all skew shapes with the given row lengths in the given order (top to bottom): offsets relative, the overlap
    of consecutive rows ranges from 0 (disconnected) to min(len)."""
    k = len(lengths)
    out = []
    def rec(i, offs):
        if i == k:
            m = min(offs)
            out.append([(o - m, l) for o, l in zip(offs, lengths)]); return
        prev_o = offs[-1]; prev_l = lengths[i - 1]; l = lengths[i]
        # row i occupies [o, o+l-1]; need o <= prev_o and o+l <= prev_o+prev_l ; overlap = o+l-prev_o in 0..min(l,prev_l)
        for ov in range(0, min(l, prev_l) + 1):
            o = prev_o + ov - l
            if o > prev_o or o + l > prev_o + prev_l: continue
            rec(i + 1, offs + [o])
    rec(1, [0])
    return out

def fits(M, dec):
    cells = [(i, j, M[i][j]) for i in range(len(M)) for j in range(len(M[0])) if M[i][j]]
    found = []
    seen = set()
    for perm in itertools.permutations(cells):
        lengths = [c[2] for c in perm]
        for rows in stackings(lengths):
            key = (tuple(lengths), tuple(rows))
            ex = lr_expand(rows)
            if ex == dec:
                found.append(([(c[0] + 1, c[1] + 1) for c in perm], rows))
    return found

if __name__ == "__main__":
    data = pickle.load(open(sys.argv[1], "rb"))
    showall = len(sys.argv) > 2
    nfit = 0; nfail = 0
    for (lam, mu), res in sorted(data.items()):
        dl = len(set(lam)) == len(lam); dm = len(set(mu)) == len(mu)
        tag = "distinct" if (dl and dm) else ("semi" if (dl or dm) else "repeated")
        for M, dec in sorted(res.items(), reverse=True):
            f = fits(M, dec)
            if f: nfit += 1
            else: nfail += 1
            if not f or showall:
                print(lam, mu, tag, M, dec, "FITS %d" % len(f) if f else "NO FIT", f[:2] if f else "", flush=True)
    print("fit", nfit, "no fit", nfail)
