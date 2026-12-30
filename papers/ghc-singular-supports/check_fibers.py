"""Finite Hodge and sign checks for the singular-supports note."""

from math import comb


def require(test, *where):
    if not test:
        raise ValueError(where)


def primitive(n, d):
    """Primitive h^(m-j,j) for degree d in P^n with m = n-1."""
    coeff = [1]
    for _ in range(n + 1):
        new = [0] * (len(coeff) + d - 2)
        for i, v in enumerate(coeff):
            for j in range(d - 1):
                new[i + j] += v
        coeff = new
    rows = []
    for j in range(n):
        a = (j + 1) * d - n - 1
        rows.append(coeff[a] if 0 <= a < len(coeff) else 0)
    require(rows == rows[::-1], n, d)
    require(d * sum(rows) == (d - 1) ** (n + 1) + (-1) ** (n - 1) * (d - 1),
            n, d)
    return rows


def threshold(n, d):
    c = n // d
    w = n - 1 - 2 * c
    require(c > 0 and c % 2 == 1 and w >= 1, n, d)
    h = primitive(n, d)
    need = h[c:-c]
    require(need[0] and len(need) == w + 1 and sum(need) == sum(h), h)
    a = w + 2
    while True:
        avail = primitive(w + 1, a)
        require(avail[0] == comb(a - 1, w + 1), w, a)
        if all(u <= v for u, v in zip(need, avail)):
            return (n, d, c, w, need[0], sum(need), a)
        a += 1


def sign_check():
    n = 0
    for c in range(1, 101):
        for w in range(1, 101):
            m = 2 * c + w
            require(comb(m, 2) - comb(w, 2) == c * (2 * w + 2 * c - 1), c, w)
            require((comb(m, 2) - comb(w, 2) - c) % 2 == 0, c, w)
            d = w + 2
            require(((1 - d) ** c > 0) == (c % 2 == 0), c, w)
            n += 1
    return n


if __name__ == "__main__":
    print("sign and cone tests", sign_check())
    print("n d c w g rank min_a")
    for deg, n in ((3, 9), (3, 10), (3, 11), (3, 15), (4, 12), (5, 15),
                   (5, 19), (6, 18), (7, 21), (8, 24), (9, 27)):
        print(*threshold(n, deg))
