"""Verify exact coefficient identities for ordinary immanants."""

import argparse
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from functools import cache
from itertools import permutations
import json
from math import factorial, gcd, lcm, prod
from pathlib import Path

CLAIMS = {
    16: ("certificate.json", 231, 4, frozenset()),
    18: ("order-eighteen.json", 385, 18, frozenset({(3, 3, 3, 3, 3, 3)})),
}


@cache
def partitions(n, largest=None):
    if n == 0:
        return ((),)
    if largest is None:
        largest = n
    return tuple(
        (part,) + tail
        for part in range(min(n, largest), 0, -1)
        for tail in partitions(n - part, part)
    )


@cache
def dimension(shape):
    hooks = [
        length - column + sum(row_length > column for row_length in shape[row + 1:])
        for row, length in enumerate(shape)
        for column in range(length)
    ]
    return factorial(sum(shape)) // prod(hooks)


@cache
def character(shape, cycle_type):
    if not cycle_type:
        return int(not shape)
    # Murnaghan–Nakayama in beta numbers: each bead move removes a rim hook.
    length = len(shape)
    beads = tuple(part + length - 1 - i for i, part in enumerate(shape))
    result = 0
    for i, bead in enumerate(beads):
        end = bead - cycle_type[0]
        if end < 0 or end in beads:
            continue
        moved = sorted(beads[:i] + (end,) + beads[i + 1:], reverse=True)
        reduced = tuple(value - length + 1 + j for j, value in enumerate(moved))
        sign = (-1) ** sum(end < b < bead for b in beads)
        result += sign * character(tuple(p for p in reduced if p), cycle_type[1:])
    return result


@cache
def class_denominator(cycle_type):
    return prod(size ** count * factorial(count) for size, count in Counter(cycle_type).items())


def cycles(perm):
    remaining = set(range(len(perm)))
    groups = []
    while remaining:
        first = min(remaining)
        cycle = []
        point = first
        while point in remaining:
            cycle.append(point)
            remaining.remove(point)
            point = perm[point]
        groups.append(tuple(cycle))
    return groups


def representative(cycle_type):
    perm = []
    for size in cycle_type:
        first = len(perm)
        perm.extend(range(first + 1, first + size))
        perm.append(first)
    return tuple(perm)


@cache
def compositions(total, parts):
    if parts == 0:
        return ((),) if total == 0 else ()
    return tuple(
        (first,) + tail
        for first in range(total + 1)
        for tail in compositions(total - first, parts - 1)
    )


def marked_data(size, k):
    for used in range(size - k + 1):
        for tail in partitions(size - k - used):
            count = factorial(size - k) // class_denominator(tail)
            for lengths in compositions(used, k):
                yield lengths, tail, count


def cycle_type_from_marks(groups, lengths, tail):
    return tuple(sorted(tail + tuple(sum(1 + lengths[i] for i in c) for c in groups),
                        reverse=True))


@cache
def permutation_counts(p, q, k):
    # Compress each block permutation to the successor permutation on its
    # marked labels. Record each intervening unmarked run and unmarked cycle.
    left_data = list(marked_data(p, k))
    right_data = list(marked_data(q, k))
    right_perms = list(permutations(range(k)))
    right_groups = [cycles(t) for t in right_perms]
    counts = Counter()
    for local_type in partitions(k):
        s = representative(local_type)
        left_groups = cycles(s)
        multiplicity = factorial(k) // class_denominator(local_type)
        left = [
            (a, r, w * multiplicity, cycle_type_from_marks(left_groups, a, r))
            for a, r, w in left_data
        ]
        for t, right_cycles in zip(right_perms, right_groups):
            # The cross-swap sends a left mark to the matching right mark
            # before the right successor is applied, and vice versa.
            mixed = cycles(tuple(k + i for i in t) + s)
            left_slices = [tuple(i - k for i in c if i >= k) for c in mixed]
            right_slices = [tuple(i for i in c if i < k) for c in mixed]
            left_runs = [
                (tuple(sum(1 + a[i] for i in c) for c in left_slices), tail, w, kind)
                for a, tail, w, kind in left
            ]
            right = [
                (tuple(sum(1 + b[i] for i in c) for c in right_slices),
                 tail, w, cycle_type_from_marks(right_cycles, b, tail))
                for b, tail, w in right_data
            ]
            for a, r, w, left_type in left_runs:
                for b, tail, v, right_type in right:
                    mixed_type = tuple(sorted(r + tail + tuple(map(int.__add__, a, b)),
                                              reverse=True))
                    counts[left_type, right_type, mixed_type] += w * v
    if sum(counts.values()) != factorial(p) * factorial(q):
        raise ValueError("incomplete permutation counts")
    return counts


def removal_contents(shape):
    return tuple(length - i - 1 for i, length in enumerate(shape)
                 if i + 1 == len(shape) or length > shape[i + 1])


def addable_shapes(shape):
    extended = shape + (0,)
    for i, length in enumerate(extended):
        if i == 0 or length < extended[i - 1]:
            yield (extended[:i] + (length + 1,) + extended[i + 1:] if length == 0
                   else shape[:i] + (length + 1,) + shape[i + 1:]), length - i


def node_moves(shape):
    for i, part in enumerate(shape):
        next_part = shape[i + 1] if i + 1 < len(shape) else 0
        if part > max(1, next_part):
            yield shape[:i] + (part - 1,) + shape[i + 1:] + (1,)


@cache
def literature_cases(order):
    shapes = partitions(order)
    proved = set()
    for shape in shapes:
        large = tuple(part for part in shape if part >= 3)
        tail = shape[1:]
        if (len(large) <= 3
                or (len(large) == 4 and large[1] == large[2])
                or (len(shape) == 4 and tail == (4, 3, 3))
                or (tail and shape[0] >= sum(tail) + max(removal_contents(tail)) - 1)
                or (len(shape) == 4 and shape[2:] == (3, 3) and shape[1] >= 4
                    and 5 * shape[0] >= 8 * shape[1])):
            proved.add(shape)
    # A node move increases the number of singleton rows, so this order
    # propagates closure in one pass.
    for shape in sorted(shapes, key=lambda shape: shape.count(1)):
        if shape in proved:
            proved.update(node_moves(shape))
    return frozenset(proved)


@cache
def character_column(cycle_type):
    return tuple((shape, value) for shape in partitions(sum(cycle_type))
                 if (value := character(shape, cycle_type)))


@cache
def central_row(alpha, beta, k):
    p, q = sum(alpha), sum(beta)
    weighted_types = Counter()
    for (left, right, mixed), count in permutation_counts(p, q, k).items():
        weighted_types[mixed] += character(alpha, left) * character(beta, right) * count
    values = Counter()
    for mixed, coefficient in weighted_types.items():
        if coefficient:
            for shape, value in character_column(mixed):
                values[shape] += coefficient * value
    if k == 1:
        # The certificate uses primitive integer one-swap traces.
        divisor = gcd(*values.values())
        if divisor == 0:
            raise ValueError("zero central row")
        values = {shape: value // divisor for shape, value in values.items()}
    row = {shape: value * dimension(shape) for shape, value in values.items() if value}
    if not row or sum(row.values()) != 0:
        raise ValueError("invalid central-swap balance")
    return row


def parse_shape(value):
    if not isinstance(value, list) or any(type(part) is not int for part in value):
        raise ValueError("expected a list of integer parts")
    return tuple(value)


def witness_row(label, order):
    sign = (1,) * order
    shapes = partitions(order)
    kind = label[0]
    if kind == "nonneg" and len(label) == 2 and parse_shape(label[1]) == sign:
        return {sign: 1}
    if kind == "Schur" and len(label) == 2:
        shape = parse_shape(label[1])
        if shape in shapes and shape != sign:
            return {shape: 1, sign: -1}
    if kind == "PDC" and len(label) == 2:
        shape = parse_shape(label[1])
        if shape in literature_cases(order) and shape != (order,):
            return {(order,): 1, shape: -1}
    if kind == "Pate" and len(label) == 3:
        parent, child = map(parse_shape, label[1:])
        if parent in shapes and child in node_moves(parent):
            return {parent: 1, child: -1}
    if kind == "Branch" and len(label) == 3:
        shape, content = parse_shape(label[1]), label[2]
        if (type(content) is int and shape in partitions(order - 1)
                and content in removal_contents(shape)):
            return {child: Fraction(dimension(child), added - content)
                    for child, added in addable_shapes(shape)}
    if kind == "central" and len(label) == 4:
        alpha, beta = map(parse_shape, label[1:3])
        k = label[3]
        p, q = sum(alpha), sum(beta)
        if (type(k) is int and 1 <= k <= min(p, q) and p + q == order
                and alpha in partitions(p) and beta in partitions(q)):
            return central_row(alpha, beta, k)
    raise ValueError(f"invalid witness {label!r}")


@cache
def integral_witness(label_json, order):
    row = witness_row(json.loads(label_json), order)
    denominator = lcm(*(value.denominator for value in row.values()))
    return denominator, tuple((shape, int(value * denominator)) for shape, value in row.items())


def verify(certificate, order, *, quiet=False):
    _, partition_count, residual_count, unresolved = CLAIMS[order]
    shapes = partitions(order)
    residual = set(shapes) - literature_cases(order)
    if len(shapes) != partition_count or len(residual) != residual_count or not unresolved <= residual:
        raise ValueError("unexpected literature closure")
    expected = residual - unresolved
    targets = [parse_shape(proof["shape"]) for proof in certificate]
    if len(targets) != len(set(targets)):
        raise ValueError(f"repeated order-{order} target")
    if set(targets) != expected:
        raise ValueError(f"incorrect order-{order} proof coverage")
    for target, proof in zip(targets, certificate):
        weighted_rows = []
        for label, weight in proof["terms"]:
            if not isinstance(weight, str):
                raise ValueError("expected a rational string")
            w = Fraction(weight)
            if w < 0:
                raise ValueError(f"negative weight at {label!r}")
            denominator, row = integral_witness(json.dumps(label), order)
            weighted_rows.append((w / denominator, row))
        # Clear denominators once per identity, before adding coefficients.
        scale = lcm(*(weight.denominator for weight, _ in weighted_rows))
        lhs = Counter()
        for weight, row in weighted_rows:
            integer_weight = weight.numerator * (scale // weight.denominator)
            for shape, value in row:
                lhs[shape] += integer_weight * value
        rhs = {(order,): scale, target: -scale}
        if any(lhs[shape] != rhs.get(shape, 0) for shape in shapes):
            raise ValueError(f"coefficient identity failed for {target}")
        if not quiet:
            print(f"Verified {target} with {len(proof['terms'])} terms", flush=True)
    if not quiet:
        print(f"Verified {len(targets)} coefficient identities at order {order}", flush=True)


def negative_controls(certificate, order):
    controls = [(certificate[:-1], "proof coverage")]
    weight = Fraction(certificate[0]["terms"][0][1])
    for replacement, reason in [(-1, "negative weight"), (weight + 1, "coefficient identity failed")]:
        changed = deepcopy(certificate)
        changed[0]["terms"][0][1] = str(replacement)
        controls.append((changed, reason))
    changed = deepcopy(certificate)
    changed[0]["terms"][0][0] = ["PDC", list(changed[0]["shape"])]
    controls.append((changed, "invalid witness"))
    changed = deepcopy(certificate)
    changed[0]["terms"][0][0] = ["nonneg", [True] + [1] * (order - 1)]
    controls.append((changed, "expected a list of integer parts"))
    changed = deepcopy(certificate)
    branch = next(label for proof in changed for label, _ in proof["terms"]
                  if label[0] == "Branch" and label[2] in (0, 1))
    branch[2] = bool(branch[2])
    controls.append((changed, "invalid witness"))
    for changed, reason in controls:
        try:
            verify(changed, order, quiet=True)
        except ValueError as error:
            if reason not in str(error):
                raise
        else:
            raise ValueError(f"negative control accepted at order {order}: {reason}")
    print(f"Rejected {len(controls)} negative controls at order {order}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, choices=CLAIMS)
    parser.add_argument("certificate", type=Path, nargs="?")
    args = parser.parse_args()
    if args.certificate and args.order is None:
        parser.error("specify --order when providing a certificate")
    orders = (args.order,) if args.order else CLAIMS
    for order in orders:
        path = args.certificate or Path(__file__).with_name(CLAIMS[order][0])
        certificate = json.loads(path.read_text(encoding="utf-8"))
        verify(certificate, order)
        if args.certificate is None:
            negative_controls(certificate, order)
