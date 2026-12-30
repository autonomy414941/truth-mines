"""Check direct evaluation against batched triangular evaluation and masks.

We test the decomposition into rectangular products, using plain products
over the binary field. The asymptotic rank theorem is an external result.
"""
from itertools import product
from random import Random

from check_core import affine, require


def decode(n, s, word):
    def take(k):
        nonlocal word
        v, word = word % (1 << k), word >> k
        return v
    pairs = [(take(n+i+1), take(n+i+1)) for i in range(s)]
    out = take(n+s+1)
    require(word == 0)
    return pairs, out


def bits(n, s):
    return s*s + (2*n+2)*s + n+1


def direct(n, pairs, out):
    table = 0
    for i in range(1 << n):
        acc = (i << 1) | 1
        used = 0
        for j, (l, r) in enumerate(pairs):
            left = (acc & l).bit_count() % 2
            right = (acc & r).bit_count() % 2
            acc |= (left & right) << (n+j+1)
            used += 2*j+1
        table |= ((out & acc).bit_count() % 2) << i
        require(used + len(pairs) == len(pairs)**2 + len(pairs))
    return table


def rectangle(masks, rows, length, p):
    m = len(rows)
    width = min(length, m**p)
    require(len(masks) == m and length % width == 0)
    result = [0]*m
    for j in range(0, length, width):
        tile = [(x >> j) % (1 << width) for x in rows]
        for idx, mask in enumerate(masks):
            for pos, x in enumerate(tile):
                if (mask >> pos) & 1:
                    result[idx] ^= x << j
    return result


def batch(n, pairs, out, p):
    S = 1 << (max(1, len(pairs))-1).bit_length()
    data = pairs + [(0, 0)]*(S-len(pairs))
    A = affine(n)
    parts = [[A[m % len(A)] for m in row] for row in data]
    prod = [None]*S
    visits = set()

    def interval(start, k):
        if k == 1:
            prod[start] = parts[start][0] & parts[start][1]
            return
        m = k//2
        mid = start+m
        interval(start, m)
        for side in range(2):
            masks = [data[i][side] >> (n+1+start) for i in range(mid, mid+m)]
            mixed = rectangle(masks, prod[start:mid], 1 << n, p)
            for offset, word in enumerate(mixed):
                parts[mid+offset][side] ^= word
                for j in range(start, mid):
                    key = (mid+offset, j, side)
                    require(key not in visits)
                    visits.add(key)
        interval(mid, m)

    interval(0, S)
    require(len(visits) == S*(S-1))
    answer = A[out % len(A)]
    for j, w in enumerate(prod):
        if out >> (n+1+j) & 1:
            answer ^= w
    return answer


def main():
    rng = Random(939)
    checked = 0
    for n, s in [(0, 2), (1, 2), (2, 1), (3, 1)]:
        for word in range(1 << bits(n, s)):
            pairs, out = decode(n, s, word)
            require(direct(n, pairs, out) == batch(n, pairs, out, 1))
            checked += 1
    print("exhaustive descriptions", checked)
    trials = 0
    for n, s, p in product([1, 3, 5, 8], [0, 1, 2, 3, 7, 8, 11, 16], [1, 2, 3]):
        for _ in range(10):
            pairs, out = decode(n, s, rng.getrandbits(bits(n, s)))
            require(direct(n, pairs, out) == batch(n, pairs, out, p))
            trials += 1
    print("seeded tests", trials)


if __name__ == "__main__":
    main()
