"""check_colouring.py a b c FILE: FILE holds one digit per number 1, 2, ..., N (the colour of that number).
Counts the solutions of a x + b y = c z in {1..N} and the monochromatic ones; exits with status 1 if there is one."""
import sys
from pathlib import Path

if len(sys.argv) == 1:
    a, b, c = 3, 6, 11
    path = Path(__file__).parent / "3-6-11-2662" / "colouring_2661.txt"
elif len(sys.argv) == 5:
    a, b, c = map(int, sys.argv[1:4])
    path = Path(sys.argv[4])
else:
    sys.exit("Usage: check_colouring.py [a b c FILE]")
col = [None] + [int(ch) for ch in path.read_text().split()[0]]
N = len(col) - 1
if len(sys.argv) == 1 and (N != 2661 or len(set(col[1:])) > 4):
    raise ValueError("Expected a four-colouring of 1 through 2661")
total = bad = 0
for x in range(1, N + 1):
    for y in range(1, N + 1):
        z, r = divmod(a * x + b * y, c)
        if r == 0 and z <= N:
            total += 1; bad += col[x] == col[y] == col[z]
print("numbers", N, "colours", len(set(col[1:])), "solutions", total, "monochromatic", bad)
sys.exit(1 if bad else 0)
