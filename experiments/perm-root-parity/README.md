# Permutation root parity experiments

This directory holds the prior-art record and exact integer arithmetic checks that accompany `TruthMines/PermRootParity/`.

## Files

- `prior-work.md`: Unedited output from `tools/check_prior_art.py` across all eight configured venues.
- `verify_valuations.py`: Exact integer script that cross-checks direct enumeration of `S_c` against the cycle-removal recurrence, checks the Artin-Hasse `p`-adic valuation formula across a grid of `(k, p, c)` triples, verifies the sufficiency set for `T_{c(c-1)}(c) = 0` up to `c = 120`, and tests the unrepresentability characterization up to `c = 25`.
- `test_verify_valuations.py`: Standard library `unittest` suite for `verify_valuations.py`.

## Commands

Run the verification script and test suite from the repository root:

```bash
python3 experiments/perm-root-parity/verify_valuations.py
python3 -m unittest discover -s experiments/perm-root-parity -v
```
