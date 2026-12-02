"""gen_matrix.py N R SEED: prints "N R" and N random rows of R numbers (a start for om_walk)."""
import random
import sys

n, r, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
print(n, r)
for _ in range(n):
    print(" ".join("%.12f" % rng.gauss(0, 1) for _ in range(r)))
