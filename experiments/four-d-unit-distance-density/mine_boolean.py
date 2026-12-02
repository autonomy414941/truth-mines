"""Separate the spectral moments from the convex cone of Boolean occupations."""

import argparse
from functools import lru_cache
from itertools import combinations_with_replacement, product
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog, minimize
from scipy.special import jv

from search import frequencies, omega, solve


@lru_cache(maxsize=None)
def patterns(size):
    pairs = np.array(list(combinations_with_replacement(range(size), 2)))
    first, second = pairs.T
    occupancy = np.array(list(product((0, 1), repeat=size)), dtype=np.int64)
    return first, second, first == second, occupancy[:, first] * occupancy[:, second]


def separate(points, spectrum, masses):
    size, dimension = points.shape
    first, second, diagonal, rows = patterns(size)
    radii = np.linalg.norm(points[first] - points[second], axis=1)
    values = omega(radii[:, None] * spectrum) @ masses
    values[diagonal] = 1

    # Write each coefficient as a difference of nonnegative variables. The last
    # inequality bounds their sum to normalize the separating polynomial.
    result = linprog(np.r_[values, -values],
                     A_ub=np.vstack((np.c_[-rows, rows], np.ones(2 * len(radii)))),
                     b_ub=np.r_[np.zeros(len(rows)), 1], method='highs')
    if not result.success or result.fun >= -5e-7:
        return None
    coefficient = result.x[:len(radii)] - result.x[len(radii):]
    for scale in (10, 100, 1000, 1000000):
        integers = np.rint(coefficient * scale).astype(np.int64)
        # Adding the largest deficit to each diagonal rescues every nonempty
        # occupancy, while all coefficients evaluate to zero on the empty one.
        integers[diagonal] += (-rows @ integers).max()
        if integers @ values < -5e-6:
            break
    else:
        return None

    left, right = first[~diagonal], second[~diagonal]
    linear = integers[diagonal].sum()
    weights = integers[~diagonal]

    def value_gradient(flat):
        pts = np.vstack((np.zeros(dimension), flat.reshape(size - 1, dimension)))
        difference = pts[left] - pts[right]
        squared = np.sum(difference**2, axis=1)
        argument = np.sqrt(squared)[:, None] * spectrum
        moments = omega(argument) @ masses
        gradient = np.zeros_like(pts)
        factor = np.divide(-2 * (jv(2, argument) @ masses) * weights, squared,
                           where=squared > 1e-20, out=np.zeros_like(squared))
        np.add.at(gradient, left, factor[:, None] * difference)
        np.add.at(gradient, right, -factor[:, None] * difference)
        return linear + weights @ moments, gradient[1:].ravel()

    minimum = minimize(value_gradient, (points[1:] - points[0]).ravel(), jac=True,
                       method='L-BFGS-B', options={'maxiter': 150, 'gtol': 1e-6, 'ftol': 1e-11})
    coordinates = np.zeros((size, 4))
    coordinates[1:, :dimension] = minimum.x.reshape(size - 1, dimension)
    active = np.unique(np.r_[first[integers != 0], second[integers != 0]])
    keep = np.isin(first, active) & np.isin(second, active)
    cut = {'kind': 'boolean', 'points': [[f'{x:.9f}' for x in p] for p in coordinates[active]],
           'coefficients': integers[keep].tolist()}
    return minimum.fun / np.abs(integers).sum(), cut


def trial_points(cuts, rng, trial, maximum):
    if trial % 4 == 0:
        size = int(rng.integers(3, maximum + 1))
        dimension = int(rng.integers(1, 5))
        return rng.normal(0, rng.uniform(0.13, 0.48), (size, dimension))
    eligible = [i for i, cut in enumerate(cuts) if cut['kind'] == 'boolean']
    cloud = np.array(cuts[rng.choice(eligible)]['points'], dtype=float)
    size = min(maximum, len(cloud) + int(rng.integers(0, 3)))
    points = np.zeros((size, 4))
    points[:min(size, len(cloud))] = cloud[:size]
    points[min(size, len(cloud)):] = cloud[rng.integers(0, len(cloud), size=max(size-len(cloud), 0))]
    return points + rng.normal(0, [0., 0.015, 0.05, 0.14][trial % 16 // 4], points.shape)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--max-points', type=int, choices=range(3, 11), default=8)
    parser.add_argument('--rounds', type=int, default=10)
    parser.add_argument('--trials', type=int, default=320)
    parser.add_argument('--seed', type=int, default=28165)
    args = parser.parse_args()
    cuts = json.loads(args.input.read_text())
    rng = np.random.default_rng(args.seed)
    grid = frequencies()
    seen = {json.dumps(cut, sort_keys=True) for cut in cuts}
    for round_number in range(args.rounds):
        result = solve(cuts, grid)
        active = (result.x > 1e-10) & np.isfinite(grid)
        print(round_number, len(cuts), f'value={-result.fun:.12f}', flush=True)
        candidates = []
        for trial in range(args.trials):
            points = trial_points(cuts, rng, trial, args.max_points)
            candidate = separate(points, grid[active], result.x[active])
            if candidate:
                candidates.append(candidate)
        kept = 0
        for _, cut in sorted(candidates, key=lambda entry: entry[0]):
            key = json.dumps(cut, sort_keys=True)
            if key not in seen:
                cuts.append(cut)
                seen.add(key)
                kept += 1
                if kept == 12:
                    break
        print(f'added {kept} cuts', flush=True)
        if not kept:
            break
        args.output.write_text(json.dumps(cuts, separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()
