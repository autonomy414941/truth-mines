"""Exact charging, deletion, and per-disk controls for five-peg Hanoi."""
from collections import Counter
from functools import cache
from math import comb


def check(ok, description):
    if not ok:
        raise ValueError(description)


@cache
def fs(pegs, size):
    if size <= 1:
        return size
    if pegs == 3:
        return 2**size - 1
    return min(2 * fs(pegs, k) + fs(pegs - 1, size - k) for k in range(1, size))


def transfer(disks, pegs, src, dst, cuts=None, address=()):
    if not disks:
        return
    if len(disks) == 1:
        yield disks[0], src, dst
        return
    spare = next(peg for peg in pegs if peg not in (src, dst))
    p, n = len(pegs), len(disks)
    if p == 3:
        k = n - 1
    else:
        k = next(k for k in range(1, n) if 2 * fs(p, k) + fs(p-1, n-k) == fs(p, n))
    if cuts and address in cuts:
        k = cuts[address]
    yield from transfer(disks[:k], pegs, src, spare, cuts, address + (0,))
    yield from transfer(disks[k:], tuple(i for i in pegs if i != spare), src, dst,
                        cuts, address + (1,))
    yield from transfer(disks[:k], pegs, spare, dst, cuts, address + (2,))


def replay(n, moves):
    tower = list(range(n, 0, -1))
    stacks = [tower[:], [], [], [], []]
    for disk, src, dst in moves:
        check(src != dst and stacks[src] and stacks[src][-1] == disk, 'source top')
        check(not stacks[dst] or stacks[dst][-1] > disk, 'destination top')
        stacks[dst].append(stacks[src].pop())
    return stacks


def half_count(k):
    return (fs(5, k+1) - 1) // 2


def projection_ok(counts):
    ordered = sorted(counts)
    return all(sum(ordered[:k]) >= half_count(k) for k in range(1, len(ordered)))


def main():
    pegs = tuple(range(5))
    disks = tuple(range(1, 21))
    route = list(transfer(disks, pegs, 0, 1))
    largest = [(j, src, dst) for j, (d, src, dst) in enumerate(route) if d == 20]
    check(largest == [(55, 0, 1)] and len(route) == 111, '20-disk route')
    check(replay(20, route)[1] == list(reversed(disks)), '20-disk endpoint')
    half = route[:55]
    heights = [len(peg) for peg in replay(20, half)[2:]]
    check(heights == [10, 6, 3], 'parking heights')
    charge = 19 + sum(comb(h, 2) for h in heights)
    check(charge == 82 and len(half) < charge, 'actual charging witness')
    best_charge = min(19 + sum(comb(h, 2) for h in (a, b, 19-a-b))
                      for a in range(20) for b in range(20-a))
    check(best_charge == 70, 'balanced charging witness')
    # Locate the last two permanent placements on the first auxiliary.
    times = sorted(max(j for j, (d, _, _) in enumerate(half, 1) if d == disk)
                   for disk in replay(20, half)[2])
    a, b = times[-2:]
    check((a, b) == (30, 31) and b-a-1 < 10-2, 'too few intervening moves for Definition 7')
    print(f'20 disks: 55 + 1 + 55, heights {heights}, charge {charge}; '
          f'permanent placements 9 and 10 at moves {a} and {b}')

    counts = [2, 2] + [3] * 18
    check(half_count(19) == 55 and half_count(20) == 63, '5-peg FS half lengths')
    check(sum(counts) == 58 and 19*57 < 20*55 <= 19*58 and projection_ok(counts),
          'sharp integer deletion relaxation')
    counts[2] -= 1
    check(not projection_ok(counts), 'one-move reduction violates a deletion')

    # Split the 21-disk prefix into consecutive transfers of 10, 7, and 3 disks.
    # Opposite halves of the seven-disk transfer use different four-disk splits.
    route = list(transfer(tuple(range(1, 11)), pegs, 0, 2))
    route += list(transfer(tuple(range(11, 18)), (0, 1, 3, 4), 0, 3,
                           {(): 4, (0,): 1, (2,): 2}))
    route += list(transfer((18, 19, 20), (0, 1, 4), 0, 4))
    state = replay(21, route)
    freq = Counter(d for d, _, _ in route)
    check(state[:2] == [[21], []] and len(route) == 63, '21-disk demolition')
    check(len(freq) == 20 and max(freq.values()) == 6, 'per-disk cap')
    reverse = [(d, {0: 1, 1: 0}.get(dst, dst), {0: 1, 1: 0}.get(src, src))
               for d, src, dst in reversed(route)]
    complete = route + [(21, 0, 1)] + reverse
    check(len(complete) == 127 and replay(21, complete)[1] == list(range(21, 0, -1)),
          'reflected 21-disk transfer')
    try:
        replay(21, route + [(21, 0, 2)])
    except ValueError as error:
        check(str(error) == 'destination top', 'reject the intended illegal move')
    else:
        raise RuntimeError('illegal move accepted')
    print('21 disks: proper-subset relaxation 58, FS demolition 63, '
          f'per-disk move histogram {sorted(Counter(freq.values()).items())}')


if __name__ == '__main__':
    main()
