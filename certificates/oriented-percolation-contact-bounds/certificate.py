"""Expand the signed integer site or bond potential into its verifier's row order."""

import argparse
from pathlib import Path

import numpy as np


def site_masks(length):
    """Carry the previous occupied bit while forming OR-images of rooted words."""
    keys = np.array([3], dtype=np.int64)
    for j in range(1, length):
        word, carry = keys >> 1, keys & 1
        zero = 2 * (word | (carry << j))
        one = 2 * (word | (1 << j)) + 1
        keys = np.unique(np.concatenate((zero, one)))
    return np.unique(keys >> 1)


def factors(data, names):
    matrices = [data[key] for key in names]
    if any(mat.ndim != 2 or mat.dtype != np.int32 for mat in matrices):
        raise ValueError("expected two signed int32 matrices")
    left, right = [mat.astype(np.int64) for mat in matrices]
    if left.shape[1] != right.shape[1] or left.shape[1] == 0:
        raise ValueError("invalid inner dimensions")
    maximum = sum(int(a) * int(b) for a, b in zip(abs(left).max(0), abs(right).max(0)))
    if maximum >= 2**62:
        raise ValueError("dot product can exceed signed integer range")
    return left, right


def expand_site_array(data):
    left, right = factors(data, ("left", "right"))
    cut, divisor, count = map(int, data["dimensions"])
    if (data["words"].tolist(), cut, divisor, count) != ([31], 15, 100000, 15346786):
        raise ValueError("wrong site certificate metadata")
    if data["indices"].size or data["adjust"].size:
        raise ValueError("this certificate uses an uncorrected factorization")
    modulus = 1 << cut
    masks = site_masks(31)
    low, high = np.unique(masks % modulus), np.unique(masks >> cut)
    if (len(masks), len(low), len(high)) != (count, len(left), len(right)):
        raise ValueError("site factors do not match the availability language")
    result = np.empty(count, dtype=np.int64)
    offset = 0
    batch = max(1, 1048576 // len(left))
    for i in range(0, len(right), batch):
        block = (right[i : i + batch] @ left.T) // divisor
        stop = i + len(block)
        end = np.searchsorted(masks, high[stop] << cut) if stop < len(high) else count
        words = masks[offset:end]
        result[offset:end] = block[
            np.searchsorted(high, words >> cut) - i,
            np.searchsorted(low, words % modulus),
        ]
        offset = end
    return result


def expand_site(data, output):
    values = expand_site_array(data)
    np.savetxt(output, values, fmt="%d")


def expand_bond(data, output):
    left, right = factors(data, ("U", "V"))
    if left.shape != (8192, 48) or right.shape != (262144, 48):
        raise ValueError("wrong bond dimensions")
    for start in range(0, len(right), 128):
        values = (right[start : start + 128] @ left.T) // 10000
        if values.min() < -(1 << 31) or values.max() >= 1 << 31:
            raise ValueError("bond potential exceeds signed int32")
        values.astype("<i4").tofile(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", choices=["site", "bond"])
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with (
        np.load(args.certificate, allow_pickle=False) as data,
        args.output.open("wb") as output,
    ):
        (expand_site if args.model == "site" else expand_bond)(data, output)
