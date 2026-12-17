"""Exact finite checks for simultaneous cancellation by quadratic tag phases."""
from random import Random


def require(condition):
    if not condition:
        raise ValueError("phase check failed")


def span(basis):
    values = [0]
    for v in basis:
        values.extend([x ^ v for x in values])
    return values


def add_basis(basis, values, v):
    if v not in values:
        basis.append(v)
        values.update([x ^ v for x in values])


def check_one(n, b, d, rng):
    n_all = n+b
    base_mask = (1 << n)-1
    generator, d_span = [], {0}
    while len(generator) < d:
        add_basis(generator, d_span, rng.randrange(1 << n_all))
    basis, values = [], {0}
    for v in sorted(d_span):
        if not (v & base_mask):
            add_basis(basis, values, v)
    for v in generator:
        add_basis(basis, values, v)
    require(len(basis) == d)
    linear, dual_span = [], {0}
    for w in range(1 << b):
        if all(not ((w & (v >> n)).bit_count() & 1) for v in generator):
            add_basis(linear, dual_span, w)
            if len(linear) == d:
                break
    require(len(linear) == d)
    for i in range(n, n_all):
        add_basis(basis, values, 1 << i)
    end_tag = len(basis)
    for i in range(n):
        add_basis(basis, values, 1 << i)
    require(len(basis) == n_all)
    coords = span(basis)
    cross = [(i, j) for i in range(d) for j in range(d, end_tag)
             if ((basis[j] >> n) & linear[i]).bit_count() & 1]
    phase = [1] * (1 << n_all)
    for u, s in enumerate(coords):
        phase[s] = (-1)**(sum((u >> i & 1) * (u >> j & 1) for i, j in cross) & 1)
    raw = [rng.randrange(1, 27) for _ in range(1 << n)]
    signed = [phase[s] * raw[s & base_mask] for s in range(1 << n_all)]
    for delta in d_span - {0}:
        require(sum(v * signed[s ^ delta] for s, v in enumerate(signed)) == 0)
    return len(d_span)-1


if __name__ == "__main__":
    rng = Random(415078)
    print("Exact joint correlation cancellations:", sum(
        check_one(n, b, d, rng)
        for n in range(1, 5)
        for b in (2, 4, 6)
        for d in range(1, b//2+1)
        for _ in range(30)
    ))
