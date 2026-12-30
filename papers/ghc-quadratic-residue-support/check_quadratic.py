"""Integer checks for quadratic-residue Dwork supports. Standard library only."""

from math import isqrt


def require(test, *data):
    if not test:
        raise ArithmeticError(data)


def least_prime(n):
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            return d
    return n


def best_order(p):
    if p % 8 in (5, 7):
        return 2
    if p % 8 == 3:
        return 3
    return min(((p - 1) & (1 - p)) // 2, least_prime((p + 1) // 2))


def defect(p, h):
    t = (p + (1 if p % 4 == 1 else -1)) // 2
    d = 2 * ((t * (h - 1) + h) // (2 * h))
    require(abs(d * h - t * (h - 1)) < h, p, h)
    return d


def projective_order(p, b):
    # Right multiplication by [[1,-b],[-1,1+b]].
    x, y, z, w = 1, 0, 0, 1
    for i in range(1, p + 2):
        x, y, z, w = ((x - y) % p, (y - b * (x - y)) % p,
                      (z - w) % p, (w - b * (z - w)) % p)
        if y == z == 0 and x == w:
            return i
    raise ArithmeticError(p, b)


def walk(p, residues):
    word = [0] + [1 if i in residues else -1 for i in range(1, p)]
    prefix = []
    s = 0
    for a in word:
        s += a
        prefix.append(s)
    require(s == 0 and sum(prefix) % p == 0, p)
    mean = sum(prefix) // p
    h = 2 * max(abs(v - mean) for v in prefix)
    # Independent calculation from the Fermat translation formula.
    if p < 128:
        c = min(sum((1 + e * word[i]) * ((i - j) % p) for i in range(p)) // p - 1
                for e in (-1, 1) for j in range(p) if e * word[j] == -1)
        require(h == p - 1 - 2 * c, p)
    return h


def run(bound):
    exact = []
    checked = 0
    for p in range(5, bound, 2):
        if least_prime(p) != p:
            continue
        checked += 1
        residues = {i * i % p for i in range(1, p)}
        h = best_order(p)
        d = defect(p, h)
        width = walk(p, residues)
        require(width <= d, p, d, width)
        if width == d:
            exact.append(p)
        if p <= 101:
            order = min(projective_order(p, b) for b in range(1, p)
                        if b not in residues and b != p - 4)
            require(order == h, p, h, order)
        if p <= 31:
            print(p, h, d, width, (p - 1 - d) // 2, (p - 1 - width) // 2)
    require(exact == [5, 7, 11, 13, 23], exact)
    print("checked", checked, "primes below", bound, "exact", exact)


if __name__ == "__main__":
    print("p, projective order, defect, height, support, Hodge step")
    run(4096)
