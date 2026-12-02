"""round_matrix.py FILE SCALE

Prints the last matrix in FILE with every row divided by its largest absolute entry, multiplied
by SCALE and rounded to integers ("N R", then the rows). Scaling a row does not move its
hyperplane, so only the rounding changes the arrangement; check the result with matrix_cells.py 0.
"""
import sys
from fractions import Fraction

from matrix_file import last_matrix

n, r, text = last_matrix(sys.argv[1])
scale = int(sys.argv[2])
print(n, r)
for line in text:
    row = [Fraction(t) for t in line]
    big = max(abs(x) for x in row)
    print(" ".join(str(round(x / big * scale)) for x in row))
