"""Tabulate (p, ord_p 2, ord_p 3, lcm) for all primes 5 <= p < B; writes orders_B.pkl."""
import pickle
import sys
from math import gcd

import numpy as np

from common import table_path


def main(bound):
    spf = np.zeros(bound + 1, dtype=np.int32)
    for i in range(2, int(bound ** 0.5) + 1):
        if spf[i] == 0:
            s = spf[i * i :: i]
            s[s == 0] = i
            spf[i * i :: i] = s
    is_prime = spf == 0
    is_prime[:2] = False

    def factor_set(n):
        out = set()
        while n > 1:
            q = int(spf[n]) or n
            out.add(q)
            while n % q == 0:
                n //= q
        return out

    def order(a, p, fs):
        o = p - 1
        for q in fs:
            while o % q == 0 and pow(a, o // q, p) == 1:
                o //= q
        return o

    rows = []
    for p in np.nonzero(is_prime)[0]:
        p = int(p)
        if p < 5:
            continue
        fs = factor_set(p - 1)
        o2, o3 = order(2, p, fs), order(3, p, fs)
        rows.append((p, o2, o3, o2 * o3 // gcd(o2, o3)))
    with open(table_path(bound), "wb") as fh:
        pickle.dump(rows, fh)
    print(len(rows), "primes tabulated")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 20_000_000)
