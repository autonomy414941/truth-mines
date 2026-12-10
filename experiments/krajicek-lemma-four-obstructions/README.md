# Krajíček Lemma 4.4 Query-Retention and Lemma 5.1 Labeling-Universal Error Verifier

Companion exact finite-model verifier for `TruthMines/PvsNPBarriers/KrajicekLemmaFourObstructions.lean`
and `TruthMines/PvsNPBarriers/KrajicekLemmaFourQuestions.lean`:

- **`verify_matched_fiber_and_labeling_universal_error`**: exhaustively checks the conditional
  matched-fiber double-counting identity on `PhpRestriction n m` and verifies tightness of the
  labeling-universal actual Lemma 5.1 error lower bound
  `((n - m) / n) * (1 - m * (m + 1) / (n * (n - 1)))` on `readOnceColumnTree`.
- **`verify_selective_design_and_unprunability`**: verifies across characteristics `p in {2, 3, 5}`
  that the 4-hole `selectiveDegreeTwoPhpDesign` vanishes on `V(n, 2)^rho`, witnesses
  `(phpHoleSum h0, phpHoleSum h1)` as a genuine conflict pair (including in characteristic `2`),
  and enforces the tight `n - 3 <= q^{e'}` mandatory leaf/depth lower bound on Lemma 4.4 trees.
- **`verify_lemma_four_binary_search_tree`**: simulates the unpadded `(2, 2k + 1)` Lemma 4.4
  binary-search tree `lemmaFourHoleSumTree` across all restrictions and verifies 100% Lemma 4.4
  live-variable output on conflict pairs, Lemma 5.1 error `>= (n - m) / n`, and scalar query
  collapse (`<= 1` surviving path) whenever `j0, j1 not in R^rho`.

## Run

```bash
python3 -B -m unittest discover -s experiments/krajicek-lemma-four-obstructions -v
python3 -B -O -m unittest discover -s experiments/krajicek-lemma-four-obstructions -v
```
