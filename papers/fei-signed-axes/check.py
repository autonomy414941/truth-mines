"""Compare the signed affine formula to exact integer orbit costs."""
from itertools import combinations


def monotone_tables(n):
    tables = [0, 1]
    for j in range(n):
        shift = 1 << j
        tables = [low | (high << shift) for low in tables for high in tables
                  if not (low & ~high)]
    return tables


def basis_cost(weights):
    span = {0}
    cost = 0
    for d in sorted(range(1, len(weights)), key=weights.__getitem__):
        if d not in span:
            span |= {x ^ d for x in span}
            cost += weights[d]
    return cost


def is_basis(cols):
    span = {0}
    for d in cols:
        if d in span:
            return False
        span |= {x ^ d for x in span}
    return True


for n in range(1, 6):
    size = 1 << n
    bases = [d for d in combinations(range(1, size), n) if is_basis(d)] if n <= 3 else []
    tables = monotone_tables(n)
    count_odd = sharp = 0
    for f in tables:
        vals = [(f >> x) & 1 for x in range(size)]
        fees = [sum(vals[x] != vals[x ^ d] for x in range(size)) for d in range(size)]
        a = [fees[1 << i] for i in range(n)]
        total = sum(a)
        bias = abs(size - 2 * sum(vals))
        q = size - fees[-1]
        weights = [min(c, size-c) for c in fees]
        expected = min(total, total-max(a)+q)
        actual = basis_cost(weights)
        if actual != expected or actual < total-max(0, max(a)-bias):
            raise SystemExit(f"incorrect minimum at {(n, f)}")
        if bases and min(sum(weights[d] for d in b) for b in bases) != actual:
            raise SystemExit(f"exhaustive comparison failed at {(n, f)}")
        direct = sum(min(c, size-c) for c in a)
        if 2*direct > 3*actual:
            raise SystemExit(f"ratio bound failed at {(n, f)}")
        sharp += 2*direct == 3*actual and direct > 0
        count_odd += q == 0
    print(f"n={n}: {len(tables)} monotone tables; {count_odd} odd; {sharp} sharp")
