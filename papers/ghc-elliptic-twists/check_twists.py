#!/usr/bin/env python3
"""Check the two orientations and their exact obstructions on integer sums."""
from collections import Counter
from math import comb


def check(condition, data):
    if not condition:
        raise ValueError(data)


def box(N, a_max=6, l_max=5, excess=5):
    counts = Counter()
    first = None
    for a in range(1, a_max+1):
        for r in range(a+2, a+excess+2):
            for x in range(r, r*(N-1)+1):
                delta = int(x % N == 0)
                n = a-delta
                h = r-a-1
                k = x//N-delta
                kk = (N*r-x)//N-delta
                check(n+h == k+kk, (x, r, n, h, k, kk))
                if not k < n < kk:
                    continue
                u, v = n-k, kk-n
                for l in range(1, l_max+1):
                    for t in range(l+1, l+excess+2):
                        for y in range(t, t*(N-1)+1):
                            if (x+y) % N:
                                continue
                            b = l+1-(y+N-1)//N
                            c = l+1-(t*N-y+N-1)//N
                            H = min(max(0, b+u, b), max(0, c-v, c))
                            G = max(0, min(b+u, c-v), min(b, c))
                            data = (N, a, l, r, t, x, y, H, G)
                            check(H >= G, data)
                            if H == G:
                                continue
                            counts["strict"] += 1
                            w = c-b
                            J = max(b, c-v)
                            e = t-l-1-delta
                            check(min(b+e, c+e, b+u+e+h,
                                      c-v+e+h) >= 0, data)
                            check(0 < w < u+v, data)
                            check(H-J == min(u, v, w, u+v-w), data)
                            if k == 0:
                                counts["definite"] += 1
                            elif H == J+1:
                                if J == b:
                                    check(w >= 1 and n-k >= 1, data)
                                    counts["direct"] += 1
                                else:
                                    check(u+v-w >= 1 and h-k >= 1, data)
                                    counts["dual"] += 1
                            else:
                                check(min(a, r-a-1) >= (5 if N == 3 else 3), data)
                                counts["unresolved"] += 1
                                key = (a+l, r+t, data, (k, kk, u, v, w))
                                if first is None or key < first:
                                    first = key
    print(N, dict(sorted(counts.items())), "first outside", first)


def quartic_orbit():
    # Fivefold, N=4, lambda=1^7, nu=3^3.  The moving space
    # has n=3, m=8, k=1 on the small embedding.
    return [comb(1, 3-i)*comb(5, i) for i in range(4)]


if __name__ == "__main__":
    for m in (3, 4, 6):
        box(m)
    print("quartic test, one character", quartic_orbit())
