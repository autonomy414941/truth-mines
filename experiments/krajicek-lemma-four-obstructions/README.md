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
- **`verify_lemma_four_binary_search_tree`**: verifies both the unpadded `(2, 2k + 1)` Lemma 4.4
  binary-search tree `lemmaFourHoleSumTree` and the single-query shifted depth-`(k + 1)` tree
  `compressedLemmaFourHoleSumTree` (within an additive constant of `n - 3 <= q^e` at `q = 2`)
  across `p in {2, 3}`:
  - 100% Lemma 4.4 live-variable output and exact leaf equivalence on pure and affine-mixture
    designs (`v_1 != 0`);
  - exhaustive transcript enumeration of actual restricted query polynomials `(g_t)^rho` and path
    equations `(g_t)^rho - P_t` on the nontrivial `(n = 6, m = 4, d = 2)` scalar-collapse witness
    `rho(0) = 0, rho(1) = 1` (plus all `42` dead-`{0, 1}` restrictions in `Res(6, 4)`), confirming
    syntactic scalar collapse and a unique (`== 1`) surviving transcript in each tree;
  - exact `GF(p)` RREF evaluation of `1 not in Span(V(n, d)^rho union A(P)^rho)` (`krajicekChiEvent`)
    across all restrictions at `(n = 5, m = 4, d = 2)`, `(n = 6, m = 4, d = 2)`, and the sub-unit
    global Equation (3) probability regime `(n = 5, m = 2, d = 1, p = 2)` (`69 / 80 < 1`).

## Run

```bash
python3 -B -m unittest discover -s experiments/krajicek-lemma-four-obstructions -v
python3 -B -O -m unittest discover -s experiments/krajicek-lemma-four-obstructions -v
```
