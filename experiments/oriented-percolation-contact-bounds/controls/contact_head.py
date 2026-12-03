"""Compute the exact drift on one row with and without the head correction."""
from pathlib import Path

import numpy as np


def row_drift(u, v, f, divisor, corrected):
    """Direct jump enumeration in Python integers, including the occupied tail."""
    state = 163840
    continued = state | (-1 << 32)
    gap = (continued & -continued).bit_length()

    def value(word):
        x, y = word % (1 << 14), (word >> 14) % (1 << 18)
        product = sum(int(a) * int(b) for a, b in zip(u[x], v[y]))
        return product + (int(f[x]) if corrected else 0)

    initial = value(state)
    total = (159 - 100 * gap) * divisor
    total += 159 * (value(2 * state + 1) - initial)
    total += 100 * (value(continued >> gap) - initial)
    for j in range(32):
        left = 1 if j == 0 else (continued >> (j - 1)) & 1
        right = (continued >> (j + 1)) & 1
        rate = 100 if (state >> j) & 1 else 159 * (left + right)
        total += rate * (value(state ^ (1 << j)) - initial)
    return total


if __name__ == '__main__':
    source = Path(__file__).resolve().parents[1] / 'certificates' / 'contact.npz'
    with np.load(source, allow_pickle=False) as data:
        u, v, f, divisor = data['U'], data['V'], data['f'], int(data['D'].item())
    raw, repaired = (row_drift(u, v, f, divisor, mode) for mode in (False, True))
    print('without correction', raw, 'with correction', repaired, 'denominator', 100*divisor)
    raise SystemExit(0 if raw > 0 > repaired else 1)
