"""Certify a lower bound for nearest-neighbor bond percolation on Z^3."""
from array import array
from fractions import Fraction
from math import lcm
import sys

# Balanced base 64 encodes the coordinates without overlap in these windows.
STEPS = (1, -1, 64, -64, 4096, -4096)
UNITS = frozenset(STEPS)
RESERVE = Fraction(8, 9)
LOOKBACK = 11


def canonical(word):
    """Choose signed axis names in order of first appearance."""
    names = {}
    result = []
    for step in word:
        axis = abs(step)
        if axis not in names:
            names[axis] = STEPS[2 * len(names)] * (1 if step > 0 else -1)
        result.append(names[axis] if step > 0 else -names[axis])
    return tuple(result)


def signature(points):
    """Return incoming chord count and exterior-star data at the penultimate site."""
    center_index = len(points) - 2
    center = points[center_index]
    medium = 0
    stars = []
    for delta in STEPS:
        w = center + delta
        if w == points[center_index - 1] or w == points[-1]:
            continue
        if w in points:
            medium += 1
            continue
        ages = [center_index - i for i in range(center_index) if w - points[i] in UNITS]
        if ages:
            stars.append((len(ages), sum(age > 2 for age in ages), 2 in ages))
    return medium, tuple(sorted(stars))


def histories(length, word=(), points=(0,), used=0):
    if len(word) == length:
        yield word
        return
    # An unseen axis must first appear as the next unused positive direction.
    for i, step in enumerate(STEPS[:2 * used + 1]):
        v = points[-1] + step
        if v not in points:
            yield from histories(length, word + (step,), points + (v,), max(used, i // 2 + 1))


def transfers(length):
    index = {s: i for i, s in enumerate(histories(length))}
    offsets, targets, labels = array("I", [0]), array("I"), array("I")
    patterns = {}
    for state in index:
        points = positions(state)
        for step in STEPS:
            target = points[-1] + step
            if target not in points:
                child = canonical(state[1:] + (step,))
                targets.append(index[child])
                shape = signature(points + [target])
                labels.append(patterns.setdefault(shape, len(patterns)))
        offsets.append(len(targets))
    return offsets, targets, labels, list(patterns)


def positions(word):
    points = [0]
    for step in word:
        points.append(points[-1] + step)
    return points


def coefficients(patterns, p):
    q = 1 - p
    if not 0 < p < 1 or RESERVE ** 2 < q or q > RESERVE:
        raise ValueError("density outside the range of the chord reserve")

    def weight(pattern):
        medium, stars = pattern
        value = p * q ** medium / RESERVE ** max(0, medium - 1)
        for count, bad, corner in stars:
            loss = p ** 2 / (q + count * p)
            factor = max(RESERVE, 1 - bad * loss)
            if corner:
                factor = (factor + max(RESERVE, 1 - (bad + 1) * loss)) / 2
            value *= factor
        return value

    weights = [weight(pattern) for pattern in patterns]
    scale = lcm(*(v.denominator for v in weights))
    return scale, [int(v * scale) for v in weights]


def certify(offsets, targets, labels, scale, weights, limit=160):
    vector = [10 ** 18] * (len(offsets) - 1)
    for iteration in range(limit):
        image = [
            sum(weights[labels[k]] * vector[targets[k]] for k in range(start, end))
            for start, end in zip(offsets, offsets[1:])
        ]
        if all(x < scale * y for x, y in zip(image, vector)):
            return True, iteration, max(Fraction(x, scale * y) for x, y in zip(image, vector))
        # Subtract one to allow zero entries for dead ends. Compute M(v-1)
        # only when the cheaper preliminary comparison could certify growth.
        if all(x >= scale * (y - 1) for x, y in zip(image, vector)):
            small = [v - 1 for v in vector]
            if any(small):
                lower = [
                    sum(weights[labels[k]] * small[targets[k]] for k in range(a, b))
                    for a, b in zip(offsets, offsets[1:])
                ]
                if all(x > scale * y for x, y in zip(lower, small) if y):
                    return False, iteration, min(
                        Fraction(x, scale * y) for x, y in zip(lower, small) if y
                    )
        vector = [max(1, (x + scale - 1) // scale) for x in image]
    raise ArithmeticError("inconclusive power iteration")


def main():
    offsets, targets, labels, patterns = transfers(LOOKBACK)
    size = len(offsets) - 1, len(targets)
    if size != (881147, 4177905):
        raise ArithmeticError(f"unexpected state and extension counts {size}")
    print(f"{size[0]} states, {size[1]} directed extensions", flush=True)

    if len(sys.argv) == 3 and sys.argv[1] == "--check-contract":
        p = Fraction(sys.argv[2])
        scale, weights = coefficients(patterns, p)
        contracts, iteration, ratio = certify(offsets, targets, labels, scale, weights)
        if contracts:
            print(f"contraction certified: p={p} iteration={iteration} rho(M) <= {ratio}", flush=True)
            return
        print(f"contraction rejected: p={p} iteration={iteration} rho(M) >= {ratio}", flush=True)
        raise SystemExit(1)

    if len(sys.argv) != 1:
        raise SystemExit("usage: verify.py [--check-contract P/D]")

    checks = [
        (
            Fraction(22553, 100000),
            True,
            14,
            Fraction(
                71593346171911206101565327970524551543,
                71593650579479928200000000000000000000,
            ),
        ),
        (
            Fraction(113, 500),
            False,
            9,
            Fraction(7794829608754163119151197, 7789930180046388050000000),
        ),
        (
            Fraction(1, 2),
            False,
            2,
            Fraction(84226190476190476113, 80000000000000000000),
        ),
    ]
    for p, expected_contraction, expected_iteration, expected_ratio in checks:
        scale, weights = coefficients(patterns, p)
        contracts, iteration, ratio = certify(offsets, targets, labels, scale, weights)
        if (contracts, iteration, ratio) != (expected_contraction, expected_iteration, expected_ratio):
            raise ArithmeticError(f"unexpected certificate at p={p}: {contracts}, {iteration}, {ratio}")
        relation = "<=" if contracts else ">="
        print(f"p={p}  iteration={iteration}  rho(M) {relation} {ratio}", flush=True)


if __name__ == "__main__":
    main()
