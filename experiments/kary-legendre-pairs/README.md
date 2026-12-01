# Experiments on `k`-ary Legendre pairs

This directory holds the prior-work record and the independent verification script for the composite-`k` structure theorems in `TruthMines/KaryLegendrePairs`.

## Files

- `prior-work.md`: Unedited Markdown report of `tools/check_prior_art.py` across all eight venues (`2026-12-01` UTC).
- `verify_structure.py`: Standalone Python script that checks the classification of `k` in `[2, 60]`, verifies exact cyclotomic norm-2 identities for `beta_7 = xi_7 + xi_7^2 + xi_7^4` and `beta_15 = 1 + xi_3^2 + xi_5^2 + xi_5^3` modulo the cyclotomic polynomials `Phi_7` and `Phi_15`, and builds nine explicit Theorem 5 Butson Hadamard matrices at composite `k` (`4, 6, 12, 14, 15, 28`).

## Run the checks

```sh
python3 experiments/kary-legendre-pairs/verify_structure.py
python3 tools/check_records.py
```

## Summary of checked values

- **Covered by prime-power or `-1 in <2> (mod k_odd)` criteria in `[2, 60]`**: 45 of 59 values, including every `k` with `2 <= k < 14`, every odd prime power (such as `9, 25, 27, 49`), every power of two (`2, 4, 8, 16, 32`), and composite orders such as `6, 10, 12, 18, 20, 22, 24, 26, 33, 34, 36, 38, 40, 44, 48, 50, 52, 54, 57, 58`.
- **Remaining algebraic boundary in `[2, 60]`**: 14 values (`14, 15, 21, 28, 30, 35, 39, 42, 45, 46, 51, 55, 56, 60`).
- **Exact small-length meet-in-the-middle searches (`alpha = 0`, `|beta|^2 = 2`)**: Exhaustive searches found zero `(0, 2)` pairs at `(k = 14, 3 <= ell <= 7)`, `(k = 15, 3 <= ell <= 7)`, `(k = 21, 3 <= ell <= 6)`, and `(k = 30, 3 <= ell <= 6)`, while reproducing the known `k = 4` and `k = 12` pairs at `ell = 4`.
