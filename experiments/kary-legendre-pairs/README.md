# Experiments on `k`-ary Legendre pairs

This directory holds the prior-work record, the companion verification script, and its unit tests for the composite-`k` structure theorems in `TruthMines/KaryLegendrePairs`.

## Files

- `prior-work.md`: Unedited Markdown report of `tools/check_prior_art.py` across all eight venues (`2026-12-01` UTC).
- `verify_structure.py`: Standalone Python script that classifies `k` in `[2, 60]`, verifies exact integer cyclotomic identities modulo `Phi_7` and `Phi_15` for `beta_7 = xi_7 + xi_7^2 + xi_7^4` and `beta_15 = 1 + xi_3^2 + xi_5^2 + xi_5^3`, and checks nine explicit Theorem 5 Butson Hadamard matrices at composite `k` (`4, 6, 12, 14, 15, 28`) in complex arithmetic.
- `test_verify_structure.py`: Behavioral unit tests for `verify_structure.py`.

## Run the checks

```sh
python3 experiments/kary-legendre-pairs/verify_structure.py
python3 -m unittest experiments/kary-legendre-pairs/test_verify_structure.py -v
python3 -B tools/check_records.py
```

## Summary of checked values

- **Covered by prime-power or `-1 in <2> (mod k_odd)` criteria in `[2, 60]`**: 45 of 59 values, including every `k` with `2 <= k < 14`, every odd prime power (such as `9, 25, 27, 49`), every power of two (`2, 4, 8, 16, 32`), and composite orders such as `6, 10, 12, 18, 20, 22, 24, 26, 33, 34, 36, 38, 40, 44, 48, 50, 52, 54, 57, 58`.
- **Remaining algebraic boundary in `[2, 60]`**: 14 values (`14, 15, 21, 28, 30, 35, 39, 42, 45, 46, 51, 55, 56, 60`).
