"""Independent checks for the curvature transport on planar Jordan polygons."""
from fractions import Fraction as Q
from itertools import product
import numpy as np
from scipy.optimize import linear_sum_assignment

rng = np.random.default_rng(791460)


def forks():
    # Records contain interval name, position along the common line.
    for a, c, b in ((Q(-5), Q(-3, 10), Q(7, 4)), (Q(0), Q(1, 71), Q(2000))):
        inter = [(a, c), (c, b), (a, b)]
        for parent in range(3):
            kids = [i for i in range(3) if i != parent]
            w = [right-left for left, right in inter]
            budget = (w[kids[0]]+w[kids[1]]-w[parent])/2
            for q in inter[parent]:
                cost = min(min(abs(x-c)+abs(y-q), abs(x-q)+abs(y-c))
                           for x, y in product(*(inter[j] for j in kids)))
                assert cost <= budget


def polygon(i):
    m = int(rng.integers(7, 74))
    if i % 2 == 0:
        # Star-shaped, allowing very narrow notches.
        t = 2*np.pi*(np.arange(m)+rng.uniform(-0.38, 0.38, size=m))/m
        r = np.exp(rng.uniform(-4, 0, size=m))
        return r[:, None]*np.stack([np.cos(t), np.sin(t)], axis=1)
    # Interleaved combs at both sides of a narrow corridor.
    xx = np.sort(rng.uniform(0, 1, size=m))
    bot = np.column_stack((xx, -rng.uniform(0.001, 1, size=m)))
    top = np.column_stack((xx, rng.uniform(0.001, 1, size=m)))
    return np.concatenate([bot, top[::-1]])


def test(i):
    p = polygon(i)
    d = np.roll(p, -1, axis=0)-p
    prev = np.roll(d, 1, axis=0)
    tang = np.arctan2(d[:, 1], d[:, 0])
    turn = np.angle(np.exp(1j*(tang-np.roll(tang, 1))))
    assert abs(turn.sum()-2*np.pi) < 1e-10
    L = np.linalg.norm(d, axis=1).sum()
    # Exact angular partition by all edge normals. Independent check
    # via a minimum-cost bipartite matching, without using the tree.
    grid = np.sort((tang+np.pi/2) % np.pi)
    grid = np.concatenate([grid, grid[:1]+np.pi])
    eventintegral = np.zeros_like(turn)
    mx = 0
    lengths = np.linalg.norm(p[:, None]-p[None, :], axis=-1)
    for left, right in zip(grid, grid[1:]):
        if right-left < 1e-12:
            continue
        theta = (left+right)/2
        normal = np.array([np.cos(theta), np.sin(theta)])
        event = ((d@normal)*(prev@normal) < 0)
        pos = np.flatnonzero(event & (turn > 0))
        neg = np.flatnonzero(event & (turn < 0))
        assert len(pos) == len(neg)+2
        root = pos[int(rng.integers(len(pos)))]
        costs = lengths[np.ix_(pos, np.r_[neg, root, root])]
        rows, cols = linear_sum_assignment(costs)
        mx = max(mx, costs[rows, cols].sum()/L)
        eventintegral += (right-left)*np.sign(turn)*event
    assert mx <= 2+1e-10
    assert np.max(abs(eventintegral-turn)) < 1e-9
    # Nonlinear ambient 1-Lipschitz weight from several cones.
    f = np.min(lengths+rng.uniform(-0.2, 0.2, size=len(turn)), axis=1)
    ratio = np.max(abs(f@turn-2*np.pi*f))/L
    assert ratio <= 4*np.pi
    return len(turn), mx, ratio


if __name__ == '__main__':
    forks()
    data = np.array([test(i) for i in range(128)])
    print("All exact fork cases, both choices of outgoing endpoint")
    print("128 Jordan polygons,", int(data[:, 0].sum()), "vertex tests")
    print("Peak matching/length, weighted error/length", data[:, 1:].max(axis=0))
