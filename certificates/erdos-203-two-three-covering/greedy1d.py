"""Calibration: the same greedy on the 1D Sierpinski problem 2^k m + 1 (period N).

Usage: greedy1d.py N USE3   (USE3 = 1 allows the prime 3 with modulus 2)
"""
import sys

import numpy as np

from common import load_table


def main(n, use3):
    events = sorted((o2, p) for p, o2, _o3, _m in load_table() if n % o2 == 0)
    if use3:
        events = [(2, 3)] + events
    k = np.arange(n)
    cov = np.zeros(n, dtype=np.uint16)
    chosen = []
    for o, p in events:
        f = k % o
        c = int(np.argmax(np.bincount(f[cov == 0], minlength=o)))
        cov += f == c
        chosen.append([o, c])
    for _ in range(5):
        for e in chosen:
            f = k % e[0]
            cov -= f == e[1]
            e[1] = int(np.argmax(np.bincount(f[cov == 0], minlength=e[0])))
            cov += f == e[1]
    print("N=%d use3=%d primes=%d S1d=%.4f uncovered=%.5f" % (
        n, use3, len(chosen), sum(1 / o for o, _ in chosen), (cov == 0).mean()))


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
