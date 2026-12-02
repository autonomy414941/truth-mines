"""Refine the frequency grid to find a rational spectral dual candidate."""
import argparse
import json
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog, minimize_scalar
from scipy.special import jv

from cuts import read_cut
from search import frequencies, omega, sample


def dual(cuts, grid, tail):
    if grid[-1] != np.inf:
        raise ValueError('Expected the infinity column')
    finite = grid[:-1]
    unit = omega(finite)
    derivative = 2 * jv(2, finite)
    columns = [np.ones(len(finite)), unit, -unit, derivative, -derivative]
    tail_row = [1., *[-2 / tail**1.5] * 2, *[-2 / np.sqrt(tail)] * 2]
    for cut in cuts:
        terms, rhs = read_cut(cut, validate=False)
        if rhs:
            raise ValueError('Expected homogeneous cuts')
        columns.append(-sample(terms, grid)[:-1])
        decay = sum(float(abs(c)) * (2 / (np.sqrt(float(r2)) * tail)**1.5
                                     if np.sqrt(float(r2)) * tail >= 4 else 1)
                    for r2, c in terms if r2)
        tail_row.append(-sum(float(c) for r2, c in terms if not r2) - decay)
    objective = np.zeros(len(columns))
    objective[0] = 1
    matrix = np.vstack((np.array(columns).T, tail_row))
    bounds = np.zeros(len(matrix))
    bounds[0] = 1
    result = linprog(objective, A_ub=-matrix, b_ub=-bounds, method='highs',
                     options={'dual_feasibility_tolerance': 1e-9, 'primal_feasibility_tolerance': 1e-9})
    if not result.success:
        raise RuntimeError(result.message)
    constant, up, un, dp, dn, *weights = result.x
    return constant, up - un, dp - dn, weights


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cuts', type=Path)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--padding', type=float, default=1e-6)
    parser.add_argument('--tail', type=int, default=2048)
    args = parser.parse_args()
    if args.tail < 4:
        raise ValueError('Tail must start at or above four')
    cuts = json.loads(args.cuts.read_text())
    grid = np.unique(np.r_[frequencies(), np.arange(700, args.tail + 0.25, 0.25)])
    rational_scale = 10**13

    def rational(value):
        return str(Fraction(round(value * rational_scale), rational_scale))

    for _ in range(12):
        constant, unit, derivative, weights = dual(cuts, grid, args.tail)
        weighted = []
        terms = defaultdict(float)
        terms[Fraction(1)] = unit
        for cut, weight in zip(cuts, weights, strict=True):
            if weight > 1e-12:
                cut_terms, rhs = read_cut(cut)
                if rhs:
                    raise ValueError('Expected homogeneous cuts')
                weighted.append(dict(cut, weight=rational(weight)))
                for r2, c in cut_terms:
                    terms[r2] -= weight * float(c)
        offset = constant + terms.pop(Fraction(0), 0)
        radii = np.sqrt(np.array([float(r2) for r2 in terms]))
        coefficients = np.array(list(terms.values()))

        def evaluate(t):
            return offset + derivative * 2 * jv(2, t) + coefficients @ omega(radii * t)

        def evaluate_many(points):
            values = np.full(len(points), offset) + derivative * 2 * jv(2, points)
            for radius, coefficient in zip(radii, coefficients, strict=True):
                values += coefficient * omega(radius * points)
            return values

        check_grid = np.r_[np.arange(0.001, 150, 0.01), np.arange(150., args.tail, 0.1)]
        values = evaluate_many(check_grid)
        minima = np.flatnonzero((values[:-2] >= values[1:-1]) & (values[2:] >= values[1:-1])) + 1
        additions = []
        low = 0
        for i in minima:
            local = minimize_scalar(evaluate, bounds=(check_grid[i-1], check_grid[i+1]), method='bounded')
            low = min(low, local.fun)
            if local.fun < -1e-9:
                additions.append(local.x)
        print(f'bound={constant:.13f} tail={offset:.9f} active={len(weighted)} '
              f'minimum={low:.3g} new_grid={len(additions)}', flush=True)
        if low >= -args.padding / 4:
            args.certificate.write_text(json.dumps(dict(constant=rational(constant + args.padding),
                                                         unit=rational(unit), derivative=rational(derivative),
                                                         cuts=weighted), indent=2) + '\n')
            return
        grid = np.unique(np.r_[grid, additions])
    raise RuntimeError('Frequency refinement did not converge')


if __name__ == '__main__':
    main()
