"""Exact orbit charges for the near-perfect Erdős matching theorem."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial, prod


@dataclass(frozen=True)
class Orbit:
    occupancies: tuple
    residual: int
    size: int
    width: int
    count: int
    coefficients: tuple


def short_orbits(k):
    for occupancies in combinations_with_replacement(range(k), k):
        width = sum(t > 0 for t in occupancies)
        if width == 0:
            continue
        for residual in range(k - sum(occupancies)):
            size = sum(occupancies) + residual
            h = size - width
            count = factorial(k) // prod(factorial(n) for n in Counter(occupancies).values())
            count *= comb(k - 1, residual) * prod(comb(k, t) for t in occupancies)
            bias = Fraction(k, k - 1)
            coefficients = ((residual + 1, k - 1 - residual, 0) if residual
                            else (bias * (k - 1 - h), 0, bias * h))
            yield Orbit(occupancies, residual, size, width, count, coefficients)


def normalized_loads(k, orbits, u, *, b=None, q=None):
    if (b is None) == (q is None):
        raise ValueError("Choose exact outside size b or a ratio bound q")
    loads = [Fraction(0) for _ in range(3)]
    for orbit in orbits:
        j = k - orbit.size
        h = orbit.size - orbit.width
        if b is not None:
            weight = Fraction(comb(b, j), comb(u + k - 1 - orbit.width, k - orbit.width))
        else:
            weight = q**j * Fraction(factorial(k - orbit.width), factorial(j) * u**h)
        for index, coefficient in enumerate(orbit.coefficients):
            loads[index] += orbit.count * weight * coefficient
    population = k**k
    return (loads[0] / population,
            loads[1] * u / ((k - 1) * population),
            loads[2] * 2 * u / ((k - 1)**2 * population))


def completion_types(orbit):
    """Build one concrete complement partition for each shape and check its rows."""
    counts = list(orbit.occupancies)
    k = len(counts)
    for i in [i for i, t in enumerate(counts) if t == 0][:k - 1 - orbit.size]:
        counts[i] = 1
    trace = {(i, v) for i, t in enumerate(counts) for v in range(t)}
    trace.update((k, v) for v in range(orbit.residual))
    core = {(i, v) for i in range(k) for v in range(k)}
    core.update((k, v) for v in range(k - 1))
    assert len(trace) == k - 1

    reserved = set()
    if orbit.residual:
        slots = [list(range(k)) for _ in range(k)]
        holes = [i for i, t in enumerate(counts) for _ in range(t)]
        for row, column in zip(slots, holes):
            row[column] = k
    else:
        slots = [list(range(k)) for _ in range(k - 1)]
        skipped = [i for i, t in enumerate(counts) if t == 0]
        anchor = skipped.pop()
        reserved = {(k, v) for v in range(k - 1)} | {(anchor, 0)}
        holes = [i for i, t in enumerate(counts) for _ in range(t - 1)]
        assert len(holes) == len(skipped)
        for row, column, extra in zip(slots, holes, skipped):
            row[column] = extra

    available = core - trace - reserved
    columns = [[vertex for vertex in available if vertex[0] == i] for i in range(k + 1)]
    rows = [{columns[i].pop() for i in row} for row in slots]
    assert all(len(row) == k for row in rows)
    assert set.union(*rows) == available and len(available) == k * len(rows)
    profiles = Counter()
    for row in rows:
        indices = [v[0] for v in row]
        if len(set(indices)) == k:
            profiles["J" if k in indices else "F"] += 1
        else:
            assert k not in indices and len(set(indices)) == k - 1
            profiles["D"] += 1
    scale = 1 if orbit.residual else Fraction(k, k - 1)
    assert tuple(scale * profiles[t] for t in ("F", "J", "D")) == orbit.coefficients


def verify():
    k = 5
    orbits = list(short_orbits(k))
    assert len(orbits) == 21
    assert sum(o.count for o in orbits) == sum(comb(29, d) - comb(4, d) for d in range(1, 5))
    for orbit in orbits:
        completion_types(orbit)
    finite = [(s, normalized_loads(k, orbits, s - 4, b=1 + (s + 1) // 6))
              for s in range(138, 504)]
    maxima = [max((row[i], s) for s, row in finite) for i in range(3)]
    assert maxima == [(Fraction(323349843, 324690100), 143),
                      (Fraction(268777, 583975), 143),
                      (Fraction(104701, 747488), 143)]
    tail = normalized_loads(k, orbits, 500, q=Fraction(511, 3000))
    assert tail == (Fraction(9318693927777857, 10125000000000000),
                    Fraction(121688084161, 281250000000),
                    Fraction(357922203751, 2700000000000))
    assert max(v for v, _ in maxima) < 1 and max(tail) < 1
    assert Fraction(5, 9) * (1 + Fraction(1, 2) + Fraction(1, 8) / (1 - Fraction(1, 6))) == Fraction(11, 12)
    too_small = normalized_loads(k, orbits, 133, b=24)[0]
    assert too_small == Fraction(852742624, 852114375) and too_small > 1
    # Omitting the minimum bias would incorrectly certify this boundary.
    unbiased = [Orbit(o.occupancies, o.residual, o.size, o.width, o.count,
                      o.coefficients if o.residual else tuple(a * Fraction(4, 5) for a in o.coefficients))
                for o in orbits]
    assert max(normalized_loads(k, unbiased, 133, b=24)) < 1
    # One unit of additional outside size can also defeat the certificate.
    assert max(normalized_loads(k, orbits, 139, b=26)) > 1
    print(f"{len(orbits)} orbit partitions, {len(finite)} finite endpoints, and the infinite tail passed.")
    print("Normalized tail bounds:", *(str(v) for v in tail))
    print("General rational margin and three negative controls passed.")


if __name__ == "__main__":
    verify()
