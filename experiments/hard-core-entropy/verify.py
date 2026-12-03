"""Check an upper-bound certificate for the hard-core entropy and print the bound it proves.

The certificate file lists, for each symmetry orbit of configurations of the layer
T(2) x T(m1) x T(m2), one representative pair (sigma1, sigma2) of independent sets of T(m1) x T(m2)
(bitmasks, site (r, c) at bit r*m2 + c) and a positive integer v.  The check, all in exact integers:

1. the layer configurations are exactly the disjoint pairs of independent sets; their number agrees
   with an independent count, tr(M^m1) for the transfer matrix M of T(2) x T(m2) along T(m1);
2. every configuration gets the value of its orbit, each orbit has exactly one stored value;
3. (T v)(s) <= lambda v(s) for every configuration s, where T is the hard-core transfer matrix,
   computed through the factorisation of T(m1) x T(m2) into m1 cyclic rows of T(m2).

Then rho(T) <= lambda (Collatz-Wielandt), and by Friedland-Peled Theorem 3.4 the entropy per site
of the hard-core model on Z^(d) with d = 4 satisfies kappa <= lambda^(1/sites).

Usage: python3 verify.py CERTIFICATE.txt.xz
"""

import lzma
import sys
from fractions import Fraction

import numpy as np

from certificate import orbit_keys
from torus import Layer, independent_sets

BLOCK = 256


class CertificateError(Exception):
    """The certificate does not prove the bound."""


def require(condition, reason: str) -> None:
    if not condition:
        raise CertificateError(reason)


def count_layer_configurations(m1: int, m2: int) -> int:
    """Independent sets of T(2) x T(m1) x T(m2) as tr(M^m1), M the compatibility matrix of
    independent sets of T(2) x T(m2), in exact integer arithmetic."""
    rows = independent_sets((2, m2))
    M = [[int((a & b) == 0) for b in rows] for a in rows]
    n = len(rows)
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(m1):
        power = [[sum(power[i][k] * M[k][j] for k in range(n) if M[k][j]) for j in range(n)] for i in range(n)]
    return sum(power[i][i] for i in range(n))


def apply_row_operator(X: np.ndarray, embed: np.ndarray, Q: int, k: int, compat: list[list[int]]) -> np.ndarray:
    """Y[r, j] = sum_i X[r, i] D(i, j) for the disjointness matrix D of independent sets of
    T(k) x T(m2), using D = restriction of E (x) ... (x) E (k factors, E on independent sets of T(m2))."""
    out = np.empty_like(X)
    for start in range(0, X.shape[0], BLOCK):
        block = X[start:start + BLOCK]
        dense = np.zeros((len(block), Q ** k), dtype=np.int64)
        dense[:, embed] = block
        dense = dense.reshape((len(block),) + (Q,) * k)
        for axis in range(1, k + 1):
            summed = np.zeros_like(dense)
            for a in range(Q):
                target = [slice(None)] * (k + 1)
                target[axis] = a
                for b in compat[a]:
                    source = [slice(None)] * (k + 1)
                    source[axis] = b
                    summed[tuple(target)] += dense[tuple(source)]
            dense = summed
        out[start:start + BLOCK] = dense.reshape(len(block), -1)[:, embed]
    return out


def main() -> None:
    with lzma.open(sys.argv[1], "rt") as handle:
        header = handle.readline().split()
        require(len(header) == 7 and header[0] == "#" and header[1] == "row" and header[3] == "R"
                and header[5] == "lambda", "malformed header")
        m1, m2 = (int(a) for a in header[2].split(","))
        require(int(header[4]) == 2 and m1 % 2 == 0 and m2 % 2 == 0 and m1 >= 2 and m2 >= 2,
                "the layer must be T(2) x T(m1) x T(m2) with even m1, m2")
        num, den = (int(a) for a in header[6].split("/"))
        rows = [tuple(int(a) for a in line.split()) for line in handle]
    layer = Layer((m1, m2), 2)
    P = layer.P
    patterns = layer.patterns
    pairs = np.array(rows, dtype=np.int64)
    require(pairs.ndim == 2 and pairs.shape[1] == 3, "each line must hold sigma1 sigma2 value")
    require(pairs[:, 2].min() > 0 and pairs[:, 2].max() < 2 ** 34, "values must be integers in [1, 2^34)")
    require(num > 0 and den > 0, "lambda must be positive")

    # 1. the configuration list
    i, j = np.divmod(layer.states, P)
    require(np.all((patterns[i] & patterns[j]) == 0), "a listed configuration is not independent")
    require(len(np.unique(layer.states)) == len(layer.states), "repeated configuration")
    expected = count_layer_configurations(m1, m2)
    require(len(layer.states) == expected, f"{len(layer.states)} configurations, expected {expected}")

    # 2. one value per orbit
    keys = orbit_keys(layer)
    si = np.searchsorted(patterns, pairs[:, 0])
    sj = np.searchsorted(patterns, pairs[:, 1])
    si, sj = np.minimum(si, P - 1), np.minimum(sj, P - 1)
    require(np.array_equal(patterns[si], pairs[:, 0]) and np.array_equal(patterns[sj], pairs[:, 1]),
            "a stored set is not an independent set of the row torus")
    require(np.all((pairs[:, 0] & pairs[:, 1]) == 0), "a stored pair is not a layer configuration")
    stored = Layer.__new__(Layer)
    stored.__dict__.update(row=layer.row, R=2, patterns=patterns, D=layer.D, states=si * P + sj)
    stored_keys = orbit_keys(stored)
    order = np.argsort(stored_keys)
    stored_keys, values = stored_keys[order], pairs[order, 2]
    require(len(np.unique(stored_keys)) == len(stored_keys), "an orbit is stored twice")
    position = np.searchsorted(stored_keys, keys)
    position = np.minimum(position, len(stored_keys) - 1)
    require(np.array_equal(stored_keys[position], keys), "an orbit has no stored value")
    v = values[position]

    # 3. T v <= lambda v, exactly
    Q_patterns = independent_sets((m2,))
    Q = len(Q_patterns)
    compat = [[b for b in range(Q) if (Q_patterns[a] & Q_patterns[b]) == 0] for a in range(Q)]
    mask = (1 << m2) - 1
    embed = np.zeros(P, dtype=np.int64)
    for r in range(m1):
        embed = embed * Q + np.searchsorted(Q_patterns, (patterns >> (r * m2)) & mask)
    V = np.zeros((P, P), dtype=np.int64)
    V[i, j] = v
    require(P * P * int(v.max()) < 2 ** 63, "int64 overflow bound")
    W = apply_row_operator(V, embed, Q, m1, compat)
    Y = apply_row_operator(np.ascontiguousarray(W.T), embed, Q, m1, compat).T
    y = Y[i, j]
    # y/v and lambda are compared in floating point with a margin far above the rounding error
    # (each of y, v, y/v carries a relative error below 2^-53); the few configurations inside the
    # margin are compared exactly as integers.
    lam_low = float(Fraction(num, den)) * (1 - 2.0 ** -50)
    close = np.flatnonzero(y / v * (1 + 2.0 ** -50) > lam_low)
    for s in close:
        require(den * int(y[s]) <= num * int(v[s]), "(T v)(s) > lambda v(s) at some configuration s")
    worst = Fraction(int(y[np.argmax(y / v)]), int(v[np.argmax(y / v)]))

    # the bound kappa <= lambda^(1/sites): the smallest K = k / 10^10 with K^sites >= lambda
    sites = 2 * m1 * m2
    scale = 10 ** 10
    k = int(float(Fraction(num, den)) ** (1 / sites) * scale) - 2
    while den * k ** sites < num * scale ** sites:
        k += 1
    require(den * (k - 1) ** sites < num * scale ** sites, "rounding search started too high")
    bound = f"{k // scale}.{k % scale:010d}"
    print(f"layer T(2) x T({m1}) x T({m2}): {len(layer.states)} configurations, {len(values)} orbits")
    print(f"max (Tv)/v = {float(worst):.10f} <= lambda = {num}/{den}")
    print(f"CERTIFIED: hard-core entropy constant kappa_4 <= {bound}  ({sites} sites)")


if __name__ == "__main__":
    try:
        main()
    except CertificateError as error:
        print(f"FAILED: {error}")
        sys.exit(1)
    except (ValueError, IndexError, OSError, EOFError, lzma.LZMAError) as error:
        print(f"FAILED: malformed certificate ({error!r})")
        sys.exit(1)
