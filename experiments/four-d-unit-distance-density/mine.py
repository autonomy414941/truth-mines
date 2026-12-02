"""Search finite occupancy inequalities against the current spectral measure."""
import argparse
import json
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.optimize import minimize
from scipy.special import jv

from search import frequencies, omega, solve
from cuts import read_cut


def hypermetric(points, weights):
    return {
        'kind': 'boolean',
        'points': [[f'{x / 10**9:.9f}' for x in p] for p in np.rint(points * 10**9).astype('int64')],
        'coefficients': [a * (a - 1) if i == j else 2 * a * b
                         for i, a in enumerate(weights) for j, b in enumerate(weights) if j >= i],
    }


def convert_external(source):
    data = json.loads(Path(source).read_text())
    if data['Q'] != 10**9 or data['n'] != 4:
        raise ValueError('Unexpected coordinate scale or dimension')
    return [json.loads(Path(__file__).with_name('seed-cuts.json').read_text())[0]] + [
        hypermetric(np.array(h['pts']) / data['Q'], h['b']) for h in data['hyp']
    ]


def separate(spectrum, masses, rng, round_number, trials):
    candidates = []
    # The all-ones positive coordinates and both signs are interchangeable.
    patterns = [(1, 1, -1), (1, 1, 1, -1, -1), (1, 1, 1, 1, -1, -1),
                (1, 1, 1, 1, 1, -1, -1), (1, 1, 1, 1, -1, -1, -1),
                (1, 1, 1, 1, 1, -1, -1, -1), (1, 1, 1, 1, 1, 1, -1, -1, -1),
                (1, 1, 1, 1, 1, 1, -1, -1, -1, -1),
                (2, 1, 1, -1, -1), (2, 1, 1, 1, -1, -1),
                (2, 1, 1, 1, -1, -1, -1), (1, 1, 1, 1, 1, -2, -1)]
    for k in range(trials):
        weights = patterns[(k + round_number) % len(patterns)]
        n = len(weights)
        first, second = np.array(list(combinations(range(n), 2))).T
        coeff = 2 * np.array(weights)[first] * np.array(weights)[second]
        diag = sum(c * (c - 1) for c in weights)
        dimension = 1 + (k // len(patterns)) % 4
        magnitude = [0.13, 0.26, 0.55, 0.85][k % 4]
        initial = rng.normal(0, magnitude, size=(n - 1, dimension))

        def value_gradient(movable):
            points = np.vstack((np.zeros(dimension), movable.reshape((n - 1, dimension))))
            difference = points[first] - points[second]
            radii = np.linalg.norm(difference, axis=1)
            argument = radii[:, None] * spectrum
            values = omega(argument) @ masses
            gradient = np.zeros_like(points)
            multipliers = np.divide(-2 * (jv(2, argument) @ masses) * coeff, radii**2,
                                    out=np.zeros_like(radii), where=radii > 1e-16)
            np.add.at(gradient, first, multipliers[:, None] * difference)
            np.add.at(gradient, second, -multipliers[:, None] * difference)
            return diag + coeff @ values, gradient[1:].ravel()

        result = minimize(value_gradient, initial.ravel(), method='L-BFGS-B', jac=True,
                          options={'maxiter': 180, 'ftol': 1e-11, 'gtol': 1e-7})
        if result.fun < -1e-6:
            points = np.zeros((n, 4))
            points[1:, :dimension] = result.x.reshape(n - 1, dimension)
            candidates.append((float(result.fun), hypermetric(points, weights)))
    return sorted(candidates, key=lambda pair: pair[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument('--external', type=Path)
    source.add_argument('--input', type=Path)
    parser.add_argument('--output', type=Path, default=Path('mined-cuts.json'))
    parser.add_argument('--rounds', type=int, default=24)
    parser.add_argument('--trials', type=int, default=96)
    args = parser.parse_args()
    cuts = json.loads(args.input.read_text()) if args.input else convert_external(args.external)
    grid = frequencies()
    rng = np.random.default_rng(2602)
    for round_number in range(args.rounds + 1):
        result = solve(cuts, grid)
        active = result.x > 1e-10
        print(round_number, len(cuts), f'value={-result.fun:.12f}', 'support=', np.sum(active), flush=True)
        if round_number == args.rounds:
            break
        finite = active & np.isfinite(grid)
        candidates = separate(grid[finite], result.x[finite], rng, round_number, args.trials)
        print('  violations=', [round(value, 8) for value, _ in candidates[:10]], flush=True)
        best = candidates[:10]
        if not best:
            break
        cuts.extend(cut for _, cut in best)
        args.output.write_text(json.dumps(cuts, separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()
