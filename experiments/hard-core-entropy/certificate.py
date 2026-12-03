"""Turn a float Perron vector into an exact Collatz-Wielandt certificate for an upper bound.

For a nonnegative matrix T and a positive vector v, rho(T) <= max_i (T v)_i / v_i.  The vector v is
made constant on orbits of the layer symmetry group (so only one value per orbit is stored), scaled
to integers below 2^34, and T v is computed exactly.  The certificate records lambda = a / b with
T v <= lambda v at every layer configuration, where b is a power of two chosen so that
a * max(v) stays below 2^63.

Usage: python3 certificate.py PERRON.npz OUT.txt.xz
"""

import lzma
import sys

import numpy as np

from torus import Layer, torus_automorphisms, permute_patterns

SCALE_BITS = 34
LIMB_BITS = 24


def orbit_keys(layer: Layer) -> np.ndarray:
    """Smallest flat index i*P + j over the images of each configuration (i, j) under the
    automorphisms of the row torus combined with the swap of the two rows (R = 2 only)."""
    assert layer.R == 2
    P = layer.P
    i, j = np.divmod(layer.states, P)
    best = np.full(len(i), np.iinfo(np.int64).max, dtype=np.int64)
    for site_perm in torus_automorphisms(layer.row):
        g = permute_patterns(layer.patterns, site_perm)
        a, b = g[i], g[j]
        np.minimum(best, np.minimum(a * P + b, b * P + a), out=best)
    return best


def exact_apply(layer: Layer, v: np.ndarray) -> np.ndarray:
    """T v for integer v < 2^SCALE_BITS, exactly: each 24-bit limb goes through float64 BLAS, where
    every partial sum is an integer below P^2 * 2^24 < 2^53 and therefore exact."""
    assert layer.P ** 2 * 2 ** LIMB_BITS < 2 ** 53 and v.max() < 2 ** SCALE_BITS
    low = v & (2 ** LIMB_BITS - 1)
    high = v >> LIMB_BITS
    y = np.zeros(len(v), dtype=np.int64)
    for limb, shift in ((low, 0), (high, LIMB_BITS)):
        part = layer.apply(limb.astype(np.float64))
        assert np.array_equal(part, np.round(part))
        y += part.astype(np.int64) << shift
    return y


def main() -> None:
    data = np.load(sys.argv[1])
    layer = Layer(tuple(int(m) for m in data["row"]), int(data["R"]))
    x = data["vector"]
    keys = orbit_keys(layer)
    orbits, inverse = np.unique(keys, return_inverse=True)
    mean = np.bincount(inverse, weights=x) / np.bincount(inverse)
    values = np.ceil(mean / mean.max() * (2 ** SCALE_BITS - 1)).astype(np.int64)
    v = values[inverse]
    y = exact_apply(layer, v)
    assert y.max() < 2 ** 62
    ratio = (y / v).max()
    denominator = 2 ** (62 - SCALE_BITS - int(np.ceil(np.log2(ratio))))
    a = int(np.ceil(ratio * denominator * (1 + 1e-12)))
    assert a * int(v.max()) < 2 ** 63
    assert np.all(y <= (a * v) // denominator)
    print(f"orbits {len(orbits)}  max ratio {ratio:.10f}  lambda = {a}/{denominator} = {a / denominator:.10f}"
          f"  float theta {float(data['theta']):.10f}", flush=True)
    P = layer.P
    with lzma.open(sys.argv[2], "wt", preset=9) as out:
        out.write(f"# row {','.join(map(str, layer.row))} R {layer.R} lambda {a}/{denominator}\n")
        for key, value in zip(orbits, values):
            i, j = divmod(int(key), P)
            out.write(f"{layer.patterns[i]} {layer.patterns[j]} {value}\n")


if __name__ == "__main__":
    main()
