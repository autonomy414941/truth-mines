"""Insert one unrestricted disk into all recursive five-peg demolition paths."""
from functools import cache
from itertools import product
from math import inf as INF

PEGS = tuple(range(5))
ALL = 31
IMPOSSIBLE = ((INF,) * 5,) * 5


def require(test, message):
    if not test:
        raise ValueError(message)


@cache
def freedom(blocked):
    """Inserted-disk distances while the old disks remain stationary."""
    return tuple(tuple(0 if x == y else
                       INF if blocked & ((1 << x) | (1 << y)) else 1
                       for y in PEGS) for x in PEGS)


def compose(a, b):
    cols = tuple(zip(*b))
    return tuple(tuple(min(x + y for x, y in zip(row, col)) for col in cols)
                 for row in a)


def minimum(a, b):
    return tuple(tuple(map(min, row, other)) for row, other in zip(a, b))


def mark(mask, peg, occupied):
    return mask | (1 << peg) if occupied else mask


@cache
def relabel(src, dst, available, blocked):
    others = sorted((i for i in PEGS if i not in (src, dst)),
                    key=lambda i: (available >> i & 1, blocked >> i & 1))
    perm = (src, dst, *others)
    inv = tuple(perm.index(i) for i in PEGS)

    def transform(mask):
        return sum((mask >> i & 1) << j for j, i in enumerate(perm))

    return inv, transform(available), transform(blocked)


def distance(kind, count, small, src, dst, available, blocked):
    # small counts old disks smaller than the inserted disk in this block.
    inv, av, bl = relabel(src, dst, available, blocked)
    mat = canonical(kind, count, small, av, bl)
    return tuple(tuple(mat[i][j] for j in inv) for i in inv)


@cache
def canonical(kind, count, small, available, blocked):
    # Source is 0. For a transfer, 1 is the target. For a demolition, 1 is
    # the second peg that must be empty of old disks at the end.
    if not count:
        return freedom(blocked)
    spare = [i for i in PEGS[2:] if available & (1 << i)]
    if kind == "transfer" and count == 1:
        before = freedom(mark(blocked, 0, small))
        after = freedom(mark(blocked, 1, small))
        # A larger old disk can move only with the inserted disk off BOTH pegs.
        during = PEGS if small else PEGS[2:]
        return tuple(tuple(1 + min(before[i][j] + after[j][k] for j in during)
                           for k in PEGS) for i in PEGS)
    if not spare:
        return IMPOSSIBLE
    best = IMPOSSIBLE
    if kind == "park" and len(spare) == 1:
        return distance("transfer", count, small, 0, spare[0], available, blocked)
    for peg in spare:
        fewer = available ^ (1 << peg)
        # Zero also allows voluntarily discarding a free peg.
        cuts = range(count + 1) if kind == "park" else range(count)
        if kind == "transfer" and len(spare) == 1:
            cuts = (count - 1,)
        for top in cuts:
            ns = min(small, top)
            nb = small - ns
            left = distance("transfer", top, ns, 0, peg, available,
                            mark(blocked, 0, nb))
            middle = distance(kind, count - top, nb, 0, 1, fewer,
                              mark(blocked, peg, ns))
            result = compose(left, middle)
            if kind == "transfer":
                right = distance("transfer", top, ns, peg, 1, available,
                                 mark(blocked, 1, nb))
                result = compose(result, right)
            best = minimum(best, result)
    return best


def costs(total):
    return [min(canonical("park", total - 1, small, ALL, 0)[0][2:])
            for small in range(total)]


def bfs_cost(total):
    """Independent literal unweighted search, used only for tiny controls."""
    from collections import deque
    start = (0,) * total
    queue = deque([(start, 0)])
    seen = {start}
    while queue:
        state, length = queue.popleft()
        if all(x >= 2 for x in state):
            return length
        tops = [total] * 5
        for disk, peg in enumerate(state):
            tops[peg] = min(tops[peg], disk)
        for a, b in product(PEGS, repeat=2):
            if tops[a] < tops[b]:
                k = tops[a]
                nxt = state[:k] + (b,) + state[k + 1:]
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append((nxt, length + 1))
    raise RuntimeError("unreachable")


def main():
    for small in range(1, 6):
        require(set(costs(small)) == {bfs_cost(small)}, "literal Hanoi control")
    immediate = canonical("transfer", 1, 0, ALL, 0)
    require(immediate[2][2] == 1 and immediate[0][0] == 3,
            "inserted smaller disk must vacate the source and return")
    buried = canonical("transfer", 1, 1, ALL, 0)
    require(buried[0][0] == 1 and buried[0][1] >= INF,
            "inserted larger disk cannot move directly onto the smaller disk")
    for total in range(20, 35):
        by_rank = costs(total)
        expected = 63 + 8 * (total - 20)
        require(min(by_rank) == expected, f"one-disk search on {total} parked disks")
        if total == 20:
            require(by_rank[-1] == 73, "largest-rank restriction is active")
        print(f"{total+1} disks: best demolition {expected}, "
              f"{len(by_rank)} insertion ranks", flush=True)


if __name__ == "__main__":
    main()
