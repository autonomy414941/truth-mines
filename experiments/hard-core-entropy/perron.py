"""Float Perron eigenpair of a layer transfer matrix; writes the eigenvector for certificate.py.

Usage: python3 perron.py ROW_PERIODS R OUT.npz   (e.g. 4,6 2 perron-2-4-6.npz)
"""

import sys
import time

import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

from torus import Layer


def main() -> None:
    row = tuple(int(a) for a in sys.argv[1].split(","))
    R = int(sys.argv[2])
    start = time.time()
    layer = Layer(row, R)
    n = len(layer.states)
    print(f"layer {row} x {R}: {layer.P} row patterns, {n} states, {layer.sites} sites", flush=True)
    calls = [0]

    def matvec(x):
        calls[0] += 1
        return layer.apply(np.asarray(x).ravel())

    op = LinearOperator((n, n), matvec=matvec, dtype=np.float64)
    lam, vec = eigsh(op, k=1, which="LA", tol=1e-13, ncv=8)
    v = np.abs(vec[:, 0])
    v /= v.max()
    residual = np.abs(layer.apply(v) - lam[0] * v).max()
    print(f"theta = {lam[0]:.15g}  per-site {lam[0] ** (1 / layer.sites):.12f}  matvecs {calls[0]}"
          f"  residual {residual:.3g}  min/max {v.min():.4g}  {time.time() - start:.0f}s", flush=True)
    np.savez(sys.argv[3], row=np.array(row), R=R, theta=lam[0], vector=v)


if __name__ == "__main__":
    main()
