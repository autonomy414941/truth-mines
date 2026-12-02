"""matrix_cells.py FILE [DIGITS]

Reads the last matrix in FILE ("N R" followed by N rows of R numbers), multiplies it by
10**DIGITS (default 6) and rounds to integers, and counts the cells of the arrangement of the
N hyperplanes with these integer normals in exact arithmetic:
  - every R x R minor is computed as an integer and must be nonzero (general position),
  - a sign vector is a cell unless a circuit conforms to it or to its negative,
  - a cell is complete when flipping any one sign gives a cell again.
Prints the integer matrix, the number of cells by number of bounding hyperplanes, and the
number of complete cells. Exit status 0 when there is no complete cell.
"""
import itertools
import math
import sys
from fractions import Fraction

from matrix_file import last_matrix


def det(m):
    # fraction-free elimination on integers
    m = [row[:] for row in m]
    n, sign, prev = len(m), 1, 1
    for c in range(n):
        p = next((i for i in range(c, n) if m[i][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            m[p], m[c] = m[c], m[p]
            sign = -sign
        for i in range(c + 1, n):
            for j in range(c + 1, n):
                m[i][j] = (m[i][j] * m[c][c] - m[i][c] * m[c][j]) // prev
        prev = m[c][c]
    return sign * m[n - 1][n - 1]


def main():
    path = sys.argv[1]
    digits = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    n, r, text = last_matrix(path)
    rows = [[int(round(Fraction(t) * 10 ** digits)) for t in row] for row in text]
    chi = {}
    smallest = None
    for b in itertools.combinations(range(n), r):
        d = det([rows[e] for e in b])
        if d == 0:
            print("a minor is zero: not in general position")
            return 2
        chi[b] = 1 if d > 0 else -1
        smallest = abs(d) if smallest is None else min(smallest, abs(d))
    full = (1 << n) - 1
    cell = bytearray([1]) * (1 << n)
    for s in itertools.combinations(range(n), r + 1):
        sm = sum(1 << e for e in s)
        pat = 0
        for i, e in enumerate(s):
            if chi[s[:i] + s[i + 1:]] * (-1) ** i > 0:
                pat |= 1 << e
        rest = full ^ sm
        q = rest
        while True:
            cell[pat | q] = 0
            cell[(sm ^ pat) | q] = 0
            if q == 0:
                break
            q = (q - 1) & rest
    count = sum(cell)
    expect = 2 * sum(math.comb(n - 1, i) for i in range(r))
    hist = [0] * (n + 1)
    for x in range(1 << n):
        if cell[x]:
            hist[sum(cell[x ^ (1 << e)] for e in range(n))] += 1
    print("%d %d" % (n, r))
    for row in rows:
        print(" ".join(map(str, row)))
    print("smallest |minor| %d" % smallest)
    print("cells %d (expected %d)" % (count // 2, expect // 2))
    print("cells by number of bounding hyperplanes:", " ".join(str(h // 2) for h in hist))
    print("complete cells:", hist[n] // 2)
    if count != expect:
        return 2
    return 0 if hist[n] == 0 else 1


sys.exit(main())
