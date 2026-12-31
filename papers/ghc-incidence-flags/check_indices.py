"""Check the flag formulas on products of projective spaces with explicit flags."""

from itertools import product


def require(predicate, description):
    if not predicate:
        raise ArithmeticError(description)


def bounded_powers(shape):
    return list(product(*(range(d+1) for d in shape)))


def sample(shape):
    n = sum(shape)
    powers = bounded_powers(shape)
    basis = [[p for p in powers if sum(p) == d] for d in range(n+1)]

    def betti(i):
        if i < 0 or i > 2*n or i % 2:
            return 0
        return len(basis[i//2])

    cases = 0
    for c in range(1, n):
        k = n-c

        def ambient(i):
            return betti(min(i, 2*k-i))

        def ih(q):
            return sum(betti(i)-ambient(i) for i in range(k+q, -1, -2))

        # Each successive section is a product of general hyperplanes
        # on the separate factors. Track reachable component dimensions.
        dims = {shape}
        for _ in range(c):
            dims = {s[:i]+(a-1,)+s[i+1:] for s in dims
                    for i, a in enumerate(s) if a > 0}
        require(dims == set(basis[k]), ('components', shape, c))
        detected = set()
        for dim in dims:
            detected.update(bounded_powers(dim))

        for m in range(2*c, n+c):
            q = n+c-m
            j = 2*n-m
            require(j == k+q and 1 <= q <= k, ('range', n, c, q))
            require(j+2*c == 2*n-(k-q), 'dual Lefschetz degree')
            for p in range(max(0, m-n), min(m, n)+1):
                r = m-p
                require((min(p, r) >= c) == (min(n-p, n-r) >= q),
                        ('Hodge reflection', n, m, p, c))
            rank = sum(1 for h in detected if 2*sum(h) == j)
            require(rank == betti(m), ('flag', shape, c, q))
            require(ih(q)-ih(q-2) == rank-betti(k-q),
                    ('global quotient', shape, c, q))
            cases += 1
    return cases


if __name__ == '__main__':
    shapes = [s for size in range(1, 5)
              for s in product(range(1, 5), repeat=size)
              if sum(s) >= 2 and tuple(sorted(s)) == s]
    shapes += [(1,)*size for size in range(5, 10)]
    count = sum(sample(s) for s in shapes)
    print(f'{len(shapes)} products, {count} flag index pairs passed')
