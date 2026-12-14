#!/usr/bin/env python3
"""Extract the factor arrays U, V of a certificate NPZ into raw little-endian int32 files.

Guards: no pickles, exact dtype int32, exact shapes (2^xbits, rank) and
(2^(L-1-xbits), rank). Also writes hsample.txt: H[s] = floor(dot(U[x], V[y]) / div)
for s = x + 2^xbits * y at corner and random states, computed with Python integers.
bond_edge_verify --hsample hsample.txt checks its own expander against these.

Run with `python3 -I`.
"""
import argparse
import hashlib
import os
import sys

import numpy as np


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as fp:
        for chunk in iter(lambda: fp.read(1 << 24), b""):
            h.update(chunk)
    return h.hexdigest()


def load_int32(z, key, shape):
    if key not in z.files:
        sys.exit(f"ERROR: key {key!r} not in NPZ (keys: {z.files})")
    arr = z[key]
    if arr.dtype.kind != "i" or arr.dtype.itemsize != 4:
        sys.exit(f"ERROR: {key} has dtype {arr.dtype}, expected int32")
    if arr.shape != shape:
        sys.exit(f"ERROR: {key} has shape {arr.shape}, expected {shape}")
    return np.ascontiguousarray(arr, dtype="<i4")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("npz")
    ap.add_argument("outdir")
    ap.add_argument("--u-key", default="U")
    ap.add_argument("--v-key", default="V")
    ap.add_argument("--L", type=int, default=32)
    ap.add_argument("--xbits", type=int, default=13)
    ap.add_argument("--rank", type=int, default=48)
    ap.add_argument("--div", type=int, default=10000)
    ap.add_argument("--samples", type=int, default=4096)
    ap.add_argument("--seed", type=int, default=20261203)
    args = ap.parse_args()

    nbits = args.L - 1
    nx, ny = 2 ** args.xbits, 2 ** (nbits - args.xbits)
    with np.load(args.npz, allow_pickle=False) as z:
        print(f"npz keys: {z.files}")
        U = load_int32(z, args.u_key, (nx, args.rank))
        V = load_int32(z, args.v_key, (ny, args.rank))

    os.makedirs(args.outdir, exist_ok=True)
    upath = os.path.join(args.outdir, "U.i32")
    vpath = os.path.join(args.outdir, "V.i32")
    U.tofile(upath)
    V.tofile(vpath)
    print(f"npz sha256 {sha256(args.npz)}")
    print(f"U {U.shape} |U|max {int(np.abs(U.astype(np.int64)).max())} sha256 {sha256(upath)}")
    print(f"V {V.shape} |V|max {int(np.abs(V.astype(np.int64)).max())} sha256 {sha256(vpath)}")

    n = 2 ** nbits
    corners = {0, 1, 2, n - 1, n - 2, nx - 1, nx, n - nx, n // 2, n // 2 - 1}
    rng = np.random.default_rng(args.seed)
    states = sorted(corners | {int(v) for v in rng.integers(0, n, size=args.samples)})
    Ul, Vl = U.tolist(), V.tolist()
    out_of_range = 0
    spath = os.path.join(args.outdir, "hsample.txt")
    with open(spath, "w") as fp:
        for s in states:
            x, y = s % nx, s // nx
            h = sum(a * b for a, b in zip(Ul[x], Vl[y])) // args.div
            if not -(2 ** 31) <= h < 2 ** 31:
                out_of_range += 1
            fp.write(f"{s} {h}\n")
    print(f"wrote {len(states)} exact samples to {spath}" + (f" ({out_of_range} outside int32)" if out_of_range else ""))


if __name__ == "__main__":
    main()
