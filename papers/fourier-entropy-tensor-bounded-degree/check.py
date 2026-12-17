"""Integer and rational sanity checks for the tensor truncation obstruction."""
from fractions import Fraction as F
from itertools import product
from math import comb


def require(condition):
    if not condition:
        raise ValueError("finite check failed")


def pair_checks():
    tests = 0
    # Vertices of the square intersected with |p0-p1| <= delta.
    for d in range(2, 12):
        for b in range(1, d):
            for m in range(2, 24):
                masses = [comb(m, j) * b**j * (d-b)**(m-j) for j in range(m+1)]
                total_imbalance = 0
                for j in range(0, m, 2):
                    a, c = masses[j:j+2]
                    total_imbalance += abs(a-c)
                    for delta in (F(1, 5), F(1, 2), F(4, 5)):
                        for s in (-1, 1):
                            for u, v in ((s, s), (s, s*(1-delta)), (s*(1-delta), s)):
                                require(abs(a*u-c*v) <= abs(a-c)+min(a,c)*delta)
                                tests += 1
                if m % 2 == 0:
                    total_imbalance += masses[-1]
                require(total_imbalance <= 3*max(masses))
                tests += 1
    return tests


def conditioning_checks():
    tests = 0
    for truth in range(1, 15):
        for masks in product(range(4), repeat=3):
            local = [[F(sum((-1)**((x & mask).bit_count() % 2)
                           for x in range(4) if (truth >> x) & 1 == z),
                        sum((truth >> x) & 1 == z for x in range(4)))
                      for z in (0, 1)] for mask in masks]
            values = [local[0][a]*local[1][b]*local[2][c]
                      for c, b, a in product((0, 1), repeat=3)]
            degree_bound = sum(mask != 0 for mask in masks)
            for s in range(8):
                if s.bit_count() > degree_bound:
                    require(sum(v*(-1)**((x & s).bit_count() % 2)
                                for x, v in enumerate(values)) == 0)
                    tests += 1
    return tests


def influence_checks():
    tests = 0
    for n in range(1, 6):
        for blocks in range(1, min(4, 15//n)+1):
            N = 1+n*blocks
            vals = []
            for x in range(1 << N):
                hits = sum((x >> (1+n*j)) & ((1 << n)-1) == 0 for j in range(blocks))
                vals.append((x & 1) ^ (hits & 1))
            require(sum(vals) == 1 << (N-1))
            count = sum(vals[x] != vals[x ^ (1 << i)] for x in range(1 << N) for i in range(N))
            require(F(count, 1 << N) == 1+F(2*n*blocks, 1 << n))
            tests += 1
    return tests


if __name__ == "__main__":
    print("pairing, conditioning, balancing:", pair_checks(), conditioning_checks(), influence_checks())
