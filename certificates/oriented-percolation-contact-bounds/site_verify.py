"""Check the integer Poisson inequality for every availability mask."""

import argparse
import ctypes
from pathlib import Path

import numpy as np

from certificate import expand_site_array


def load_potential(path):
    if path.suffix == ".npz":
        with np.load(path, allow_pickle=False) as data:
            return expand_site_array(data)
    return np.loadtxt(path, dtype=np.int64, ndmin=1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("length", "numerator", "denominator"):
        parser.add_argument(key, type=int)
    parser.add_argument("potential", type=Path)
    parser.add_argument("--sign", choices=["negative", "positive"], default="negative")
    parser.add_argument("--lib", type=Path, default=None, help="path to compiled site_transfer.so")
    args = parser.parse_args()
    length, a, b = args.length, args.numerator, args.denominator
    if not (2 <= length <= 31 and 0 < a < b <= 10**6):
        raise ValueError("unsupported width or probability")
    so_path = args.lib if args.lib is not None else Path(__file__).resolve().with_name("site_transfer.so")
    lib = ctypes.CDLL(str(so_path))
    ptr, integer = ctypes.c_void_p, ctypes.c_int
    vec = np.ctypeslib.ndpointer(dtype=np.int64, flags="C_CONTIGUOUS")
    lib.model.argtypes, lib.model.restype = [integer] * 3, ptr
    lib.count.argtypes, lib.count.restype = [ptr], integer
    lib.exact.argtypes = [ptr, vec, vec, ctypes.c_int64, integer]
    model = lib.model(length, a, b)
    h = np.ascontiguousarray(load_potential(args.potential), dtype=np.int64)
    if h.shape != (lib.count(model),):
        raise ValueError("wrong potential dimensions")
    scale = 10**9
    if (
        max(-int(h.min()), int(h.max())) + (2 * length + 4 + 2 * b // a) * scale
        >= 2**61
    ):
        raise ValueError("potential exceeds integer range")
    upper = args.sign == "negative"
    out = np.empty_like(h)
    lib.exact(model, h, out, scale, 1 if upper else -1)
    drift = out - h
    dmin, dmax = int(drift.min()), int(drift.max())
    print(
        len(h),
        "states; drift numerator range",
        dmin,
        dmax,
        "denominator",
        scale,
    )
    ok = bool(dmax < 0 if upper else dmin > 0)
    print("CERTIFIED" if ok else "NOT CERTIFIED")
    return ok


if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)
