"""Recount small rotated twist diagrams by resolving every crossing."""
from collections import Counter
from itertools import product
from math import comb

from verify import family


def diagram(lengths, counts, last_sign):
    crossing_signs = []
    wires = []

    def append_stack(stack, rotate):
        boxes = []
        for sign in stack:
            start = 4 * len(crossing_signs)
            boxes.append(tuple(range(start, start + 4)))
            crossing_signs.append(sign)
        for first, second in zip(boxes, boxes[1:]):
            wires.extend(zip(first[2:], second[:2]))
        tl, tr = boxes[0][:2]
        bl, br = boxes[-1][2:]
        return (bl, tl, br, tr) if rotate else (tl, tr, bl, br)

    stacks = [
        append_stack([1] * (length - count) + [-1] * count, True)
        for length, count in zip(lengths, counts)
    ]
    stacks.append(append_stack([last_sign], False))
    for index, stack in enumerate(stacks):
        wires.extend(zip(stack[2:], stacks[(index + 1) % len(stacks)][:2]))
    return crossing_signs, wires


def count_loops(port_count, edges):
    adjacent = [[] for _ in range(port_count)]
    for first, second in edges:
        adjacent[first].append(second)
        adjacent[second].append(first)
    unseen = set(range(port_count))
    loops = 0
    while unseen:
        loops += 1
        stack = [unseen.pop()]
        while stack:
            for node in adjacent[stack.pop()]:
                if node in unseen:
                    unseen.remove(node)
                    stack.append(node)
    return loops


def check_seed_smoothings():
    signs, wires = diagram((1, 1), (1, 1), 1)
    for smooth_u, smooth_v in product((False, True), repeat=2):
        edges = wires.copy()
        for index, smooth in enumerate((smooth_u, smooth_v, False)):
            a, b, c, d = range(4 * index, 4 * index + 4)
            # The first two boxes are rotated. Their oriented caps are
            # horizontal in internal coordinates, across each pair of ends.
            edges.extend(((a, b), (c, d)) if smooth else ((a, d), (b, c)))
        expected = 2 if smooth_u != smooth_v else 1
        if count_loops(4 * len(signs), edges) != expected:
            raise ValueError(f"wrong component count for seed smoothings {smooth_u}, {smooth_v}")
    print("Seed component counts verified: 1 before smoothing, 2 for each single, 1 for both")


def state_sum(lengths, counts, last_sign):
    signs, wires = diagram(lengths, counts, last_sign)
    writhe = last_sign + sum(2 * count - length for length, count in zip(lengths, counts))
    answer = Counter()
    for state in product((0, 1), repeat=len(signs)):
        edges = wires.copy()
        weight = 0
        for index, bit in enumerate(state):
            a, b, c, d = range(4 * index, 4 * index + 4)
            if bit:
                edges.extend(((a, b), (c, d)))
                weight -= signs[index]
            else:
                edges.extend(((a, c), (b, d)))
                weight += signs[index]
        loops = count_loops(4 * len(signs), edges)
        for choice in range(loops):
            exponent = weight - 3 * writhe - 2 * (loops - 1) + 4 * choice
            if exponent % 2:
                raise ValueError("fractional x exponent")
            answer[-exponent // 2] += (-1) ** ((writhe + loops - 1) % 2) * comb(loops - 1, choice)
    return {e: c for e, c in answer.items() if c}


def main():
    check_seed_smoothings()
    count = 0
    for lengths in ((1, 1), (3, 5), (3, 3, 3)):
        for point in product(*(range(length + 1) for length in lengths)):
            for sign in (-1, 1):
                if state_sum(lengths, point, sign) != family(lengths, point, sign):
                    raise ValueError(f"state sum disagrees for {lengths}, {point}, {sign}")
                count += 1
    print(f"Direct state sum agreed on {count} signed diagrams")


if __name__ == "__main__":
    main()
