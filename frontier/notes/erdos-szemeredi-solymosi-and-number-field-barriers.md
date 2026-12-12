# Erdős–Szemerédi Sum-Product Bounds and Number-Field Barriers

## Target Frontier

This note documents the pure-kernel Lean 4 formalization `TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers`, built around the `SumProductWith`, `ThreeSets`, and `ManyFoldWith` predicates from Levent Alpöge's `ErdosSzemeredi.lean` and the May 2026 disproof of the real Erdős–Szemerédi conjecture by Bloom, Sawin, Schildkraut, and Zhelezov (`arXiv:2605.28781`).

## Formalized Results

1. **Unconditional Solymosi `4 / 3` Bounds Across Real and Odd-Degree Number Fields**:
   - `orderedField_asymmetric_sum_product_bound` and `orderedField_solymosi_threeSets_max_cube` establish Solymosi's `|A|^4 ≤ 16 · |A + B| · |A * C|^2` bound over every linearly ordered field.
   - `totallyReal_numberField_solymosi_four_thirds_bound` and `odd_finrank_numberField_solymosi_four_thirds_bound` transfer this unconditionally to all totally real number fields and all odd-degree number fields via real embeddings.

2. **Totally Real Lattice & Unit-Box Constructions (`arXiv:2605.28781` Lemmas 3.4, 4.1, 4.2)**:
   - `zLattice_measure_toReal_le_card_sub_mul_covolume` proves the multi-point Blichfeldt difference-set theorem on any `ℤ`-lattice.
   - `totallyReal_unit_eq_one_or_neg_one_of_two_thirds_three_halves` gives a degree-free rational `[2/3, 3/2]` unit-separation theorem in `𝓞 K`.
   - `balogWooleyFieldSet_bounds` and `realBalogWooleyImage_bounds` establish the simultaneous `#A, #(A + A), #(A * A)` bounds for `A = B^×(K, Y) · (10 M + B^+(K, M))` embedded in `ℝ`.
   - `realUnitImage_manyFold_bounds` establishes `k`-fold sumset and product-set bounds for the unit box `unitFieldBox K Y` embedded in `ℝ`.

3. **Degree-Uniform Barriers and Unit-Sum Multiplicity**:
   - `sumProductWith_real_barrier_of_totallyReal` and `manyFoldWith_real_barrier_of_totallyReal` quantify the obstruction that any subquadratic `SumProductWith` or `ManyFoldWith` schedule over `ℝ` must exceed the cardinality of fixed-degree totally real boxes.
   - `unitFieldBox_manySums_high_multiplicity` derives an unconditional exponential lower bound on the maximum `k`-fold sum representation count inside `unitFieldBox K Y`.

## Remaining Open Frontier

- `ComplexNumberFieldSolymosiFourThirds`: whether Solymosi's `4 / 3` bound extends unconditionally to `ℂ` (and even-degree non-real number fields).
- `RealSumProductSharpThreshold`: locating the exact sharp real sum-product exponent `c* ∈ [4/3, 2 - c_BSSZ]`.
