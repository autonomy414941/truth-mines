"""Find dual candidates on a finite frequency grid."""

import argparse
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.special import jv

from cuts import read_cut


def omega(s):
    s = np.asarray(s)
    return np.divide(2 * jv(1, s), s, out=np.ones_like(s, dtype=float), where=s != 0)


def sample(terms, grid):
    result = np.zeros(len(grid))
    for squared_radius, coefficient in terms:
        if squared_radius:
            result[:-1] += float(coefficient) * omega(np.sqrt(float(squared_radius)) * grid[:-1])
        else:
            result += float(coefficient)
    return result


def solve(cuts, grid, derivative=True, threshold=1 / 11):
    objective = np.zeros(len(grid))
    objective[0] = -1
    h = np.r_[omega(grid[:-1]), 0]
    equality = [np.ones(len(grid)), h]
    if derivative:
        equality.append(np.r_[2 * jv(2, grid[:-1]), 0])
    pairs = [read_cut(cut, validate=False) for cut in cuts]
    matrix = np.array([sample(terms, grid) for terms, _ in pairs]) if pairs else None
    result = linprog(objective, A_eq=equality, b_eq=[1, *[0] * (len(equality) - 1)],
                     A_ub=-matrix if pairs else None,
                     b_ub=[-float(rhs) / threshold for _, rhs in pairs] if pairs else None,
                     method="highs", options={"dual_feasibility_tolerance": 1e-9,
                                               "primal_feasibility_tolerance": 1e-9})
    if not result.success:
        raise RuntimeError(result.message)
    return result


def frequencies():
    return np.r_[np.linspace(0, 60, 1201), np.linspace(60.1, 200, 1400),
                 np.linspace(200.25, 700, 2000), np.inf]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    cuts = json.loads(Path(__file__).with_name("seed-cuts.json").read_text())
    grid = frequencies()
    if args.baseline:
        for name, derivative in (("DOV cuts", False), ("DOV cuts + Davies derivative", True)):
            result = solve(cuts, grid, derivative)
            print(f"{name}: {-result.fun:.10f}")
            print("equality", -result.eqlin.marginals, "cuts", -result.ineqlin.marginals)
            print("support", list(zip(grid[result.x > 1e-9], result.x[result.x > 1e-9])))


if __name__ == "__main__":
    main()
