"""check_final_polynomial.py N R CHIROTOPE CERTIFICATE

Verifies a proof that a uniform chirotope of rank R on N elements is not the chirotope of any
real matrix (a biquadratic final polynomial, Bokowski and Richter-Gebert).

CHIROTOPE holds one sign for each R-subset, the subsets in increasing order of their bit masks.
The program takes the last line of the file that consists of signs only, so the output of
om_walk can be given as it is.
Each line of CERTIFICATE is  w B1 B2 S1 S2:  a positive integer and four bases, each written as
R different elements from 0 to N-1 joined by commas. The line claims that every matrix with
these signs has
  |[B1]| |[B2]| > |[S1]| |[S2]|.
The program checks, with integers only:

  1. Each claim follows from the signs. The four bases must be T+{a,b}, T+{c,d} and another
     pairing of the same four elements a < b < c < d with the same R-2 elements T. The minors
     of a matrix, each taken with its rows in increasing order, satisfy
       [T a b][T c d] - [T a c][T b d] + [T a d][T b c] = 0
     up to a common sign. The claim holds when the term of {B1, B2} has the sign that the
     other two terms do not have: its absolute value is then the sum of theirs.
  2. The sum of  w * (e[B1] + e[B2] - e[S1] - e[S2])  over the lines is zero.

Multiply the claims, each raised to its power w. By 2 the two sides are the same product of
absolute values of minors, so the product of the claims says that a number is larger than
itself. Hence no matrix has these signs. Exit status 0 when both checks pass.
"""
import itertools
import sys


def read_chirotope(path, n, r):
    text = [l.strip() for l in open(path) if l.strip() and set(l.strip()) <= {"+", "-"}][-1]
    masks = sorted(sum(1 << e for e in c) for c in itertools.combinations(range(n), r))
    if len(text) != len(masks):
        raise ValueError("expected %d signs, found %d" % (len(masks), len(text)))
    return {m: (1 if s == "+" else -1) for m, s in zip(masks, text)}


def read_basis(token, n, r):
    """The bit mask of a basis written as R different elements below n joined by commas, or None."""
    parts = token.split(",")
    if len(parts) != r or not all(p.isdigit() for p in parts):
        return None
    elements = {int(p) for p in parts}
    if len(elements) != r or max(elements) >= n:
        return None
    return sum(1 << e for e in elements)


def follows(chi, r, b1, b2, s1, s2):
    """True when |[b1]| |[b2]| > |[s1]| |[s2]| follows from the signs chi; the bases are bit masks."""
    common = b1 & b2
    four = (b1 | b2) & ~common
    if (bin(common).count("1") != r - 2 or bin(four).count("1") != 4 or bin(b1).count("1") != r
            or bin(b2).count("1") != r or s1 & s2 != common or s1 | s2 != b1 | b2 or bin(s1).count("1") != r):
        return False
    a, b, c, d = (1 << e for e in range(four.bit_length()) if four >> e & 1)
    pairings = [(common | a | b, common | c | d), (common | a | c, common | b | d), (common | a | d, common | b | c)]
    signs = [chi[x] * chi[y] * factor for (x, y), factor in zip(pairings, (1, -1, 1))]
    big = [i for i, p in enumerate(pairings) if set(p) == {b1, b2}]
    small = [i for i, p in enumerate(pairings) if set(p) == {s1, s2}]
    if len(big) != 1 or len(small) != 1 or big == small:
        return False
    return all(signs[i] != signs[big[0]] for i in range(3) if i != big[0])


def main():
    n, r = int(sys.argv[1]), int(sys.argv[2])
    chi = read_chirotope(sys.argv[3], n, r)
    total, lines, largest = {}, 0, 0
    for number, line in enumerate(open(sys.argv[4]), 1):
        if not line.strip():
            continue
        parts = line.split()
        bases = [read_basis(p, n, r) for p in parts[1:]]
        if len(parts) != 5 or not parts[0].isdigit() or int(parts[0]) == 0 or None in bases:
            print("line %d is not a positive integer and four bases of %d elements" % (number, r))
            return 1
        weight = int(parts[0])
        if not follows(chi, r, *bases):
            print("line %d does not follow from the signs" % number)
            return 1
        for basis, sign in zip(bases, (1, 1, -1, -1)):
            total[basis] = total.get(basis, 0) + sign * weight
        lines, largest = lines + 1, max(largest, weight)
    left = sum(1 for v in total.values() if v)
    print("%d inequalities follow from the signs; largest weight %d" % (lines, largest))
    if lines == 0 or left:
        print("the weighted sum is not zero (%d bases left over): no proof" % left)
        return 1
    print("the weighted sum is zero: no real matrix has this chirotope")
    return 0


if __name__ == "__main__":
    sys.exit(main())
