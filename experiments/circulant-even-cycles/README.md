# Circulant even cycle decomposition experiments

This directory holds the prior-art record and exact finite verification scripts that accompany `TruthMines/CirculantEvenCycles/`.

## Files

- `prior-work.md`: Unedited output from `tools/check_prior_art.py` across all eight configured venues.
- `verify_circulants.py`: Exact finite verifier implementing the closed-form 3-ecd colourings for invertible pairs (`rect_coloring` for `k in {1, 2}` and `two_quads_coloring`) and for the five twisted-torus regimes (unit-predecessor twist, width-five twist, coprime shift/half-shift/unit-shift, untwisted grid, and composite twist). It checks Proposition 2 (`prop:ecd-colouring-characterization`) on all connected simple 4-regular odd-order circulants `C_n(a, b)` for odd `7 <= n <= 85`, checks the third-class support bound `<= 8` for all invertible pairs, exhaustively confirms that `K_5 = C_5(1, 2)` admits no even cycle decomposition, and verifies rotation-merged `(2r + 1)`-ecd colourings on sample `4r`-regular invertible circulants with `n > 64(r - 1)`.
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
