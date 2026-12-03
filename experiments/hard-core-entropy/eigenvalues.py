"""Floating-point spectral radii theta of the transfer matrices between torus layers, for the
lower-bound comparison in lower_bounds.py (not part of any certificate).

theta_3(a, b): layer T(a) x T(b), all 2 <= a <= b with at most MAX_DENSE dense entries;
theta_4(a, b, c): layer T(a) x T(b) x T(c), likewise.  Each layer is computed in the orientation
with the smallest dense tensor.  Output lines: "3 a b theta" and "4 a b c theta".

Usage: python3 eigenvalues.py OUT.txt [MAX_DENSE]
"""

import itertools
import sys

import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

from torus import Layer, independent_sets


def spectral_radius(layer: Layer) -> float:
    n = len(layer.states)
    if n < 50:
        dense = np.array([layer.apply(e) for e in np.eye(n)])
        return float(np.linalg.eigvalsh(dense)[-1])
    op = LinearOperator((n, n), matvec=lambda x: layer.apply(np.asarray(x).ravel()), dtype=np.float64)
    return float(eigsh(op, k=1, which="LA", tol=1e-13, ncv=8)[0][0])


def best_orientation(periods: tuple[int, ...], max_dense: float):
    options = []
    for k, R in enumerate(periods):
        row = periods[:k] + periods[k + 1:]
        if int(np.prod(row)) > 30:
            continue
        P = len(independent_sets(row))
        options.append((P ** R, row, R))
    options = [o for o in options if o[0] <= max_dense]
    return min(options) if options else None


def main() -> None:
    max_dense = float(sys.argv[2]) if len(sys.argv) > 2 else 3e8
    with open(sys.argv[1], "w") as out:
        for d, top in ((3, 12), (4, 8)):
            for periods in itertools.combinations_with_replacement(range(2, top + 1), d - 1):
                choice = best_orientation(periods, max_dense)
                if choice is None:
                    continue
                _, row, R = choice
                theta = spectral_radius(Layer(row, R))
                print(d, *periods, repr(theta), file=out, flush=True)


if __name__ == "__main__":
    main()
