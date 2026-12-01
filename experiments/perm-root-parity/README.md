# Permutation root parity experiments

This directory holds the prior-art record and exact integer arithmetic checks that accompany `TruthMines/PermRootParity/`.

## Files

- `prior-work.md`: Unedited output from `tools/check_prior_art.py` across all eight configured venues.
- `verify_valuations.py`: Exact integer script whose `main()` cross-checks direct enumeration of `S_c` (`c <= 7`) against the cycle-removal recurrence, checks Rivera's Table 1 values at `c = 9`, checks the Artin-Hasse `p`-adic valuation formula across a grid of `(k, p, c)` triples (`c <= 50`), asserts that the sufficiency set for `T_{c(c-1)}(c) = 0` up to `c = 120` is `{2, 3, 4, 5, 6, 7, 9, 10}`, and exhaustively checks the unrepresentability characterization for all positive `k` and `2 <= c <= 25` by reducing `k` to `gcd(k, lcm(1..c))` and applying `c(c - 1) | k`.
- `test_verify_valuations.py`: Standard library `unittest` suite for `verify_valuations.py`.

## Commands

Run the verification script and test suite from the repository root:

```bash
python3 experiments/perm-root-parity/verify_valuations.py
python3 -m unittest discover -s experiments/perm-root-parity -v
```
