"""With a fixed catalogue and placement policy, search for new rational weights.

Only this optional discovery program needs NumPy and SciPy. Verify its output
with verify.py --weights OUTPUT --bound NUM DEN.
"""
import argparse
from array import array
from collections import defaultdict
from fractions import Fraction
from inspect import signature
from functools import lru_cache
import gzip
import json
from pathlib import Path

import numpy as np
from scipy.sparse.linalg import LinearOperator, gmres

from verify import DEN, HERE, compile_rules, sites


def system(grammar, witness):
    patterns = {k: (sites(row["occ"]), sites(row["forb"]))
                for k, row in grammar["patterns"].items()}
    entries = defaultdict(list)
    states = []
    weights = []
    with gzip.open(witness, "rt") as stream:
        for line in stream:
            key, value, *coordinates = line.split()
            values = iter(map(int, coordinates))
            extra = frozenset(zip(values, values, strict=True))
            states.append((key, extra))
            weights.append(int(value))
            entries[key].append((extra, int(value)))

    index, _, rules = compile_rules(patterns, grammar["derivations"], entries)
    choices = defaultdict(list)
    for i, ((key, extra), weight) in enumerate(zip(states, weights)):
        mask = sum(index[key][p] for p in extra)
        choices[key].append((weight, mask, i))
    for row in choices.values():
        row.sort()

    @lru_cache(maxsize=400000)
    def choose(key, known):
        return next(i for _, mask, i in choices[key] if mask & known == mask)

    parent = array("i")
    degree = array("i")
    factors = array("i")
    arity = max(len(children) for row in rules.values() for _, _, children in row)
    for i, (key, extra) in enumerate(states):
        mask = sum(index[key][p] for p in extra)
        for occupied, power, children in rules[key]:
            if mask & occupied:
                continue
            parent.append(i)
            degree.append(power)
            for name, known, inherited in children:
                for source, target in inherited:
                    if source & mask:
                        known |= target
                factors.append(choose(name, known))
            factors.extend([len(states)] * (arity - len(children)))

    return (states, np.log(np.asarray(weights) / DEN), np.asarray(parent),
            np.asarray(degree), np.asarray(factors).reshape(len(parent), arity).T)


def search(log_weight, parent, degree, factors, rate):
    size = len(log_weight)
    log_z_term = -np.log(float(rate)) * degree

    def evaluate(point):
        log_terms = log_z_term + np.sum(np.append(point, 0)[factors], axis=0)
        terms = np.exp(log_terms)
        # Positive headroom for the subsequent rounding to a rational grid.
        total = np.bincount(parent, weights=terms, minlength=size) + 1e-9
        return np.log(total) - point, terms / total[parent]

    tolerance = {"rtol" if "rtol" in signature(gmres).parameters else "tol": 1e-8}
    for _ in range(32):
        residual, coefficients = evaluate(log_weight)
        error = np.max(np.abs(residual))
        if error < 3e-13:
            return np.ceil(np.exp(log_weight) * DEN).astype(np.int64)

        def jacobian(vector):
            children = np.sum(np.append(vector, 0)[factors], axis=0)
            return vector - np.bincount(parent, weights=coefficients * children, minlength=size)

        operator = LinearOperator((size, size), matvec=jacobian)
        step, status = gmres(operator, residual, atol=1e-15, restart=35, maxiter=8, **tolerance)
        if status:
            break
        for j in range(12):
            trial = log_weight + step / 2**j
            if np.max(np.abs(evaluate(trial)[0])) < error:
                log_weight = trial
                break
        else:
            break
    raise RuntimeError("No numerical witness found at this rate and policy")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grammar", type=Path, default=HERE / "grammar.json.gz")
    parser.add_argument("--weights", type=Path, default=HERE / "weights.tsv.gz")
    parser.add_argument("--bound", type=int, nargs=2, required=True, metavar=("NUM", "DEN"))
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    with gzip.open(args.grammar, "rt") as stream:
        states, start, parent, degree, factors = system(json.load(stream), args.weights)
    new = search(start, parent, degree, factors, Fraction(*args.bound))
    with gzip.open(args.output, "xt") as stream:
        for (key, extra), weight in zip(states, new, strict=True):
            print(key, weight, *(c for point in sorted(extra) for c in point), sep="\t", file=stream)
