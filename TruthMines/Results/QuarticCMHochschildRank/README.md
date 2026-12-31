# Codimension-Two Chern–Hankel Identities Force Maximal Hochschild Contraction Rank `112`

This package proves three theorems directly on Mathlib's exterior algebra `DolbeaultCohomology K 8 = ExteriorAlgebra K (CotangentSpace K 8)` and its canonical degree-2 Hochschild–Kostant–Rosenberg contraction rank `hochschildContractionRank2` (extending `TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ExteriorPolyvectorAction`):

1. **`hochschildContractionRank2_eq_contractionNumber`:** Over any characteristic-zero field `K`, for all `u ≠ 0`, `v ≠ 0`, and `e : Entry K`, `hochschildContractionRank2 (quarticCMCharacter u v e)` equals the rescaled block-rank sum `contractionNumber u v e = 72 + 16 μ + 4(rk H₁ + rk H₂) + rk K₁ + rk K₂` (matching Bhattacharjee–Bhattacharya, *Secant Objects for Weil Classes on Abelian Varieties*, `https://doi.org/10.20944/preprints202611.0672.v1`, Theorem 41).
2. **`quartic_cm_lci_forces_hochschild_rank_112`:** Over any characteristic-zero field `K` with ring equivalence `σ : K ≃+* K`, parameter `u : K` satisfying `∀ x : K, x ^ 2 + u ≠ 0`, and `σ`-Hermitian `e : Entry K`, any Chern series `c` satisfying Newton's recursion `IsChernSeriesThrough K 6 (quarticCMCharDeg u (σ u) e) c` together with the Hankel identities `HasChernMinor c 3 3`, `HasChernMinor c 3 4`, and `e 1 0 = 0 → HasChernMinor c 4 4` forces `hochschildContractionRank2 (quarticCMCharacter u (σ u) e) = 112`.
3. **`qSqrt6_quartic_cm_lci_rank_112_witness`:** Explicit algebraic sharpness and non-vacuity witness over `QSqrt6` (`ℚ(√6)`) with Galois involution `qSqrt6Conj`, `qSqrt6ParamU = 1 / 12`, and `qSqrt6WitnessEntry` (`e 0 0 = 1`), satisfying all hypotheses of `quartic_cm_lci_forces_hochschild_rank_112`, all four Hankel identities `(3, 3)`, `(3, 4)`, `(3, 5)`, and `(4, 4)`, and achieving `hochschildContractionRank2 = 112`.

## Scope note

All formal theorems in this package are proved strictly on the exterior-algebra cohomology and polyvector model `DolbeaultCohomology K 8`. Passing from a geometric codimension-two regular immersion `Z ↪ A` and twisted ideal sheaf `E = I_Z ⊗ L` on an eight-dimensional quartic-CM abelian variety `A` to these Chern–Hankel hypotheses and to `dim Ext²(E, E) ≥ 112` is external geometric motivation outside the formal statements, and `qSqrt6_quartic_cm_lci_rank_112_witness` establishes algebraic non-vacuity and sharpness on `DolbeaultCohomology QSqrt6 8` rather than geometric realizability by a smooth subvariety.

## Modules

- `Statement/Basic.lean`, `Statement/MatrixModel.lean`, `Statement/WitnessDefs.lean`: pure definitions and `QSqrt6` field instances referenced by `Statement.lean`.
- `Statement.lean` / `Solution.lean`: declare and prove the three `Claim.*` propositions matching `Main.lean`.
- `Basic.lean`, `GrassmannBridge.lean`, `MatrixModel.lean`, `PlaceRelations.lean`, `TwoPlaceBridge.lean`, `WeightBridge.lean`, `Elimination.lean`, `Witness.lean`, `Main.lean`: proof modules in namespace `TruthMines.QuarticCMHochschildRank`.

## Verification

```bash
lake build TruthMines.Results.QuarticCMHochschildRank.Statement TruthMines.Results.QuarticCMHochschildRank.Solution
python3 -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/QuarticCMHochschildRank/*.lean TruthMines/Results/QuarticCMHochschildRank/Statement/*.lean
```
