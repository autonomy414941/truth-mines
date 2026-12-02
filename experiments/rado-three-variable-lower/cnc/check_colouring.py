"""check_colouring.py a b c FILE: FILE holds one digit per number 1, 2, ..., N (the colour of that number).
Counts the solutions of a x + b y = c z in {1..N} and the monochromatic ones; exits with status 1 if there is one."""
import sys
a, b, c = (int(t) for t in sys.argv[1:4])
col = [None] + [int(ch) for ch in open(sys.argv[4]).read().split()[0]]
N = len(col) - 1; total = bad = 0
for x in range(1, N + 1):
    for y in range(1, N + 1):
        z, r = divmod(a * x + b * y, c)
        if r == 0 and z <= N:
            total += 1; bad += col[x] == col[y] == col[z]
print("numbers", N, "colours", len(set(col[1:])), "solutions", total, "monochromatic", bad)
sys.exit(1 if bad else 0)
