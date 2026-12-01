# Circulant even cycle decomposition experiments

This directory holds the prior-art record and exact finite verification scripts that accompany `TruthMines/CirculantEvenCycles/`.

## Files

- `prior-work.md`: Unedited output from `tools/check_prior_art.py` across all eight configured venues.
- `verify_circulants.py`: Exact finite verifier implementing the exact O(1) closed-form 3-ecd colourings formalized in `TruthMines/CirculantEvenCycles/` (`rect_k1`, `rect_k2`, `two_quads`, and twisted-torus Cases 2a, 2b, 2c, 3, and 4) and checking Proposition 2 (`prop:ecd-colouring-characterization`) on all connected simple 4-regular odd-order circulants `C_n(a, b)` for odd `7 <= n <= 85`, together with the third-class support bound `<= 8` for all invertible pairs.
- `test_verify_circulants.py`: Standard-library `unittest` suite for `verify_circulants.py`.

## Prior-work review

All hits recorded in `prior-work.md` were inspected before formalization:

- `arXiv:2611.41240v1` (Alex Diko and Ján Mazák, *"Even cycle decompositions of small regular graphs"*, November 2026): the source paper that states Conjecture 5 (Section 8) as open, proving only the same-parity invertible 4-regular case (Theorem 19), the specific families `C_n(1, 2)` and `C_n(1, 3)` (Theorem 20), rotation merging (Lemma 21), `C_n(1, 2, 3, 4)` (Theorem 22), `K_{4n+1}` via Alspach's theorem (Theorem 23), and paired small-support factors with `n > 36(r - 1)` (Corollary 24).
- `PALOMAR-2026-11-22-000032` (`jtraverso/overfull-criteria`): formalizes robust expanders and Hamilton decompositions; disjoint from circulant even cycle decompositions and ecd index.
- `PALOMAR-2026-11-29-000018` (`yingchen066/stable-roommates-threshold-lean`): formalizes approximate stable roommates thresholds; unrelated keyword collision.
- `github_code` (`batxes/4Cin`): mouse chromatin modeling text files; unrelated substring match.

## Commands

Run the verification script and test suite from the repository root:

```bash
python3 experiments/circulant-even-cycles/verify_circulants.py
python3 -m unittest discover -s experiments/circulant-even-cycles -v
```
