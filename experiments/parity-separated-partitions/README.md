# Parity-separated partitions experiments

This directory holds the prior-art record and exact integer checks that accompany `TruthMines/ParitySeparatedPartitions/`.

## Files

- `prior-work.md`: Unedited output from `tools/check_prior_art.py` across all eight configured venues.
- `verify_conjectures.py`: Exact integer script whose `main()` cross-checks brute-force partition enumeration (`n <= 26`) against dynamic programming, checks the reference values and sharp boundary cases in Alanazi-Kalita-Mahanta-Saikia (`arXiv:2611.38934v1`), verifies Gauss's triangular-number identity, the `p_ou^ed` length-shifted bijection, and the conjugate decompositions, and asserts all four conjectures of Section 10 up to `n = 400`.
- `test_verify_conjectures.py`: Standard-library `unittest` suite for `verify_conjectures.py`.

## Commands

Run the verification script and test suite from the repository root:

```bash
python3 experiments/parity-separated-partitions/verify_conjectures.py
python3 -m unittest discover -s experiments/parity-separated-partitions -v
```
