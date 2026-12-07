"""Exact finite checks for faithful tracial lifts and prescribed UHF embeddings."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial, lcm


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def upper_families(rank):
    full = (1 << rank) - 1
    # Choose membership in decreasing order of cardinality. Every immediate
    # superset is already decided when a support can be added.
    optional = sorted(range(1, full), key=int.bit_count, reverse=True)

    def extend(i, family):
        if i == len(optional):
            yield frozenset(family)
            return
        mask = optional[i]
        yield from extend(i + 1, family)
        # Bits already in mask give mask itself, whose membership is undecided.
        covers = (mask | 1 << j for j in range(rank) if not (mask >> j) & 1)
        if all(cover in family for cover in covers):
            yield from extend(i + 1, family | {mask})

    yield from extend(0, {full})


def arms(rank, family):
    full = (1 << rank) - 1
    forbidden = set(range(full + 1)) - family
    maximal = sorted(s for s in forbidden if all(s == t or s & t != s for t in forbidden))
    labels = list(range(rank))
    rows = []
    for s in maximal:
        row = [j for j in labels if not (s >> j) & 1]
        rows.append(row + [row[0]] * (2 * rank - len(row)))
    count = 2 * rank * (1 << rank)
    remaining = count - len(rows)
    used = Counter(j for row in rows for j in row)
    deficits = [2 * count - remaining - used[j] for j in labels]
    require(min(deficits) >= 0 and sum(deficits) == remaining * rank, "padding budget")
    slots = iter(j for j in labels for _ in range(deficits[j]))
    rows.extend(labels + [next(slots) for _ in labels] for _ in range(remaining))
    return rows


def balanced(rows, rank):
    count = len(rows)
    counts = Counter(j for row in rows for j in row)
    return (all(len(row) == 2 * rank for row in rows)
            and counts == {j: 2 * count for j in range(rank)})


def signed_witnesses(rank):
    """Enumerate positive integral masses on each support, normalized implicitly."""
    vectors = list(product((-1, 0, 1), repeat=rank))
    witnessed = [0] * (1 << rank)
    for masses in product(range(rank + 1), repeat=rank):
        support = sum(1 << j for j, weight in enumerate(masses) if weight)
        if not support:
            continue
        for k, x in enumerate(vectors):
            if sum(a * b for a, b in zip(masses, x)) == 0:
                witnessed[support] |= 1 << k
    predicted = [0] * (1 << rank)
    for s in range(1, 1 << rank):
        for k, x in enumerate(vectors):
            values = {v for j, v in enumerate(x) if (s >> j) & 1}
            if values == {0} or {-1, 1} <= values:
                predicted[s] |= 1 << k
        require(predicted[s] == witnessed[s], "signed annihilation on an exact support")
    return vectors, witnessed


def check_profiles():
    counts, pairs, class_tests = [], 0, 0
    for rank in range(1, 5):
        vectors, witnessed = signed_witnesses(rank)
        families = list(upper_families(rank))
        require(len(set(families)) == len(families), "duplicate family")
        counts.append(len(families))
        for family in families:
            rows = arms(rank, family)
            require(balanced(rows, rank), "labelled trace stars")
            union = 0
            for mask in family:
                union |= witnessed[mask]
            for k, x in enumerate(vectors):
                zeros = sum(1 << j for j, a in enumerate(x) if not a)
                killable = min(x) < 0 < max(x) or zeros in family
                require(killable == bool((union >> k) & 1), "faithful annihilation")
                class_tests += 1
            # Unequal positive weights on the selected support; integer mass
            # units represent probabilities divided by their total.
            for s in range(1, 1 << rank):
                pairs += 1
                weights = [(2 * j + 1) * ((s >> j) & 1) for j in range(rank)]
                choices = [next((j for j in row if weights[j]), None) for row in rows]
                feasible = None not in choices
                require(feasible == (s in family), "prescribed support")
                allowed_zero = any(t & s == t for t in family)
                require(allowed_zero == feasible, "singular class annihilation")
                if not feasible:
                    missed = next(row for row, j in zip(rows, choices) if j is None)
                    require(sum(weights[j] for j in missed) == 0, "missed cone ideal")
                    continue
                # ray mass = 1 per arm, total mass = 2N * sum(weights)
                assigned = Counter(choices)
                atoms = [2 * len(rows) * w - assigned[j] for j, w in enumerate(weights)]
                require(min(atoms) >= 0, "negative root mass")
                require(len(choices) + sum(atoms) == 2 * len(rows) * sum(weights),
                        "probability normalization")
                require(all(atoms[j] + assigned[j] == 2 * len(rows) * w
                            for j, w in enumerate(weights)), "trace pairing")
    require(counts == [1, 4, 18, 166], "upper families (Dedekind counts less two)")
    return counts, pairs, class_tests


def matrix(rank, slope):
    return [[Q(1 - slope, rank) + (slope if i == j else 0) for j in range(rank)]
            for i in range(rank)]


def mul(left, right):
    return [[sum(x * y for x, y in zip(row, column)) for column in zip(*right)]
            for row in left]


def b(rank, n, inverse=False):
    slope = Q(n + 1, n)
    return matrix(rank, 1 / slope if inverse else slope)


def stochastic(matrix_rows):
    return all(sum(row) == 1 and min(row) > 0 for row in matrix_rows)


def check_stages():
    checks = 0
    for k, ell, n in product(range(1, 5), range(1, 5), (1, 2, 5)):
        selection = [[int(j == (i % k)) for j in range(k)] for i in range(ell)]
        average = [[Q(2 * j + 1, k * k) for j in range(k)] for _ in range(ell)]
        transition = mul(b(k, n + 1), b(k, n, inverse=True))
        require(stochastic(transition), "strict Bratteli multiplicities")
        require(mul(b(k, n), b(k, n, inverse=True)) == matrix(k, 1), "coordinates")
        for attaching in (selection, average):
            source_size = k * n * factorial(n)
            raw = mul(attaching, b(k, n, inverse=True))
            denominator = lcm(*(Q(x, source_size).denominator for row in raw for x in row))
            # Use a moderate level with a large enough matrix size. Multiples
            # of the displayed budget are always allowed in the construction.
            m = 128
            target_size = ell * m * factorial(m) * source_size * denominator
            cross = mul(b(ell, m), raw)
            require(stochastic(cross), "positive attaching multiplicities")
            require(all((x * target_size / source_size).denominator == 1
                        for row in cross for x in row), "integer block sizes")
            require(mul(cross, b(k, n)) == mul(b(ell, m), attaching), "attaching K0 map")
            target_step = mul(b(ell, m + 1), b(ell, m, inverse=True))
            next_cross = mul(b(ell, m + 1), mul(attaching, b(k, n + 1, inverse=True)))
            require(mul(target_step, cross) == mul(next_cross, transition),
                    "finite intertwining square")
            checks += 1
    return checks


def negative_controls():
    rows = arms(2, {1, 2, 3})
    changed = [row.copy() for row in rows]
    changed[0][0] = 1 - changed[0][0]
    require(not balanced(changed, 2), "changed incidence undetected")
    forced = arms(2, {3})
    require(balanced(forced, 2) and balanced(rows, 2), "fixed star invariant")
    require(any(0 not in row for row in forced) and all(0 in row for row in rows),
            "identical counts with opposite endpoint lift")
    require(any(1 in row for row in rows), "allowed endpoint can miss occurrences")
    # A state with untested rational cuts might only be close to the requested
    # one. Distinguish unequal states by a strict half-space witness.
    s, t = Q(3, 7), Q(4, 9)
    middle = (s + t) / 2
    require(middle - s > 0 > middle - t, "strict semigroup test")
    require(not stochastic(mul(b(2, 2), b(2, 3, inverse=True))),
            "reversed AF transition accepted")
    # Early target stages may fail even when the limit attaching map exists.
    pick = [[1, 0], [0, 1], [0, 1]]
    require(not stochastic(mul(b(3, 1), mul(pick, b(2, 5, inverse=True)))),
            "premature target accepted")


if __name__ == "__main__":
    counts, pairs, class_tests = check_profiles()
    print(f"Upper families by simplex size: {counts}; support decisions: {pairs}")
    print(f"Signed class decisions: {class_tests}")
    print(f"Exact AF intertwining squares: {check_stages()}")
    negative_controls()
    print("Incidence, support, separation and AF negative controls passed.")
