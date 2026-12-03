#!/usr/bin/env python3
"""Write a mutated copy of a certificate for negative-control runs of
verify_site_drift.py.  The verifier must not PASS any of these copies.

  drop-last, extra-line  -> must be rejected as malformed (exit 2)
  negate, reverse        -> expected to fail the drift test (exit 1)
  bump-mask              -> add DELTA to H at one mask (default -10^9, i.e. h -= 1);
                            at the worst row this must fail (exit 1)
"""

import argparse
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import numpy as np  # noqa: E402

import verify_site_drift as vsd  # noqa: E402


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cert", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--kind", required=True, choices=("drop-last", "extra-line", "negate", "reverse", "bump-mask"))
    ap.add_argument("--L", type=int, help="window length (bump-mask only)")
    ap.add_argument("--mask", type=int, help="allowed mask whose entry changes (bump-mask only)")
    ap.add_argument("--delta", type=int, default=-10**9, help="added to H at --mask")
    args = ap.parse_args()

    with open(args.cert, "rb") as fh:
        lines = fh.read().split(b"\n")
    if lines and lines[-1] == b"":
        lines.pop()
    if args.kind == "drop-last":
        lines = lines[:-1]
    elif args.kind == "extra-line":
        lines = lines + [b"0"]
    elif args.kind == "negate":
        lines = [str(-int(x)).encode() for x in lines]
    elif args.kind == "reverse":
        lines = lines[::-1]
    else:
        if args.L is None or args.mask is None:
            sys.exit("bump-mask needs --L and --mask")
        masks = vsd.allowed_masks(args.L, vsd.row_levels(args.L))
        i = int(np.searchsorted(masks, args.mask))
        if i >= len(masks) or int(masks[i]) != args.mask or len(lines) != len(masks):
            sys.exit("mask is not an allowed mask, or the certificate has the wrong length")
        lines[i] = str(int(lines[i]) + args.delta).encode()
    with open(args.out, "wb") as fh:
        fh.write(b"".join(x + b"\n" for x in lines))
    return 0


if __name__ == "__main__":
    sys.exit(main())
