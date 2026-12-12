# Erdős–Szemerédi Sum-Product Bounds and Number-Field Barriers

Pure-kernel Lean 4 formalization (`TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers`) of Solymosi's `4 / 3` multiplicative-energy sum-product bound over linearly ordered fields, totally real number fields, and odd-degree number fields, paired with the high-dimensional totally real number-field lattice and unit-box barriers of Bloom–Sawin–Schildkraut–Zhelezov (`arXiv:2605.28781`, May 2026) targeting Levent Alpöge's `ErdosSzemeredi.lean` (`SumProductWith`, `ThreeSets`, `ManyFoldWith`).

## Modules

1. **`SolymosiMultiplicativeEnergyAndRealFields.lean`**:
   - Proves Solymosi's (2009) asymmetric multiplicative energy bound on positive cones (`positive_cone_mulEnergy_le_sumset_mul`) and over arbitrary linearly ordered fields (`orderedField_asymmetric_sum_product_bound`, `orderedField_solymosi_four_thirds_bound`).
   - Transfers the `4 / 3` bound unconditionally to every totally real number field (`totallyReal_numberField_solymosi_four_thirds_bound`) and every odd-degree number field (`odd_finrank_numberField_asymmetric_sum_product_bound`, `odd_finrank_numberField_solymosi_four_thirds_bound`) via real embeddings.

2. **`TotallyRealUnitLatticeAndBalogWooleyBoxes.lean`**:
   - Proves the general multi-point Blichfeldt difference-set theorem on any `ℤ`-lattice (`zLattice_measure_toReal_le_card_sub_mul_covolume`), integer-floor `δ`-separated box packing (`card_separated_real_box_le`), and Fubini hyperplane-sum-bounded cube volume lower bound (`volume_sumBoundedPiCube_ge`).
   - Constructs the additive Minkowski box `additiveIntegerBox K X` with two-sided bounds (`card_additiveIntegerBox_le`, `card_additiveIntegerBox_mul_sqrt_discr_ge`), proves the degree-free rational `[2 / 3, 3 / 2]` unit separation lemma (`totallyReal_unit_eq_one_or_neg_one_of_two_thirds_three_halves`), and establishes two-sided bounds on `multiplicativeUnitBox K Y` and `positiveUnitBox K σ Y`.
   - Constructs the high-dimensional Balog–Wooley set `balogWooleyFieldSet K M Y` (`A = B^×(K, Y) · (10 M + B^+(K, M))`), proves exact direct-product cardinality (`card_balogWooleyFieldSet_eq_mul`) and simultaneous `#A, #(A + A), #(A * A)` bounds (`balogWooleyFieldSet_bounds`), and proves `k`-fold sum/product bounds on `unitFieldBox K Y` (`manySums_unitFieldBox_card_le`, `manyProds_unitFieldBox_card_le`).

3. **`DegreeUniformBarriersAndBalogWooleyEnergy.lean`**:
   - Defines `SumProductWith`, `ThreeSetsSumProductWith`, and `ManyFoldWith` matching `ErdosSzemeredi.lean` and proves Solymosi `4 / 3` three-sets bounds (`orderedField_solymosi_threeSets_max_cube`, `totallyReal_solymosi_threeSets_max_cube`, `odd_finrank_solymosi_threeSets_max_cube`).
   - Transfers `balogWooleyFieldSet` and `unitFieldBox` into `ℝ` via any real embedding `σ : K →+* ℝ` (`realBalogWooleyImage_bounds`, `realUnitImage_manyFold_bounds`), proving degree-uniform barriers on `SumProductWith` and `ManyFoldWith` (`sumProductWith_real_barrier_of_totallyReal`, `manyFoldWith_real_barrier_of_totallyReal`).
   - Proves the pigeonhole `k`-fold sum multiplicity lower bound (`exists_manySums_fiber_card_ge`, `unitFieldBox_manySums_high_multiplicity`) and Cauchy–Schwarz energy–sumset/product-set duality (`card_pow_four_le_card_add_mul_addEnergy`, `card_pow_four_le_card_mul_mul_mulEnergy`).

4. **`Questions.lean`**:
   - Registers the settled theorems and open frontier questions (`ComplexNumberFieldSolymosiFourThirds`, `RealSumProductSharpThreshold`) under `@[open_question]`.

## References

- T. F. Bloom, W. Sawin, C. Schildkraut, and D. Zhelezov, *The sum-product conjecture is false for real numbers*, `arXiv:2605.28781` (May 2026).
- J. Solymosi, *Bounding multiplicative energy by the sumset*, Adv. Math. 222 (2009), 402–408 (`arXiv:0809.3085`).
- A. Balog and T. D. Wooley, *A low-energy decomposition theorem*, Q. J. Math. 68 (2017), 207–226.
