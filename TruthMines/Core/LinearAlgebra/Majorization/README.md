# Majorization, Schur–Horn, Lidskii–Wielandt, and Hoffman–Wielandt

Reusable graduate-level majorization theory and matrix eigenvalue majorization / perturbation
theorems over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), built directly on Mathlib's Birkhoff–von Neumann
theorem and Hermitian spectral theory together with
`TruthMines.Core.LinearAlgebra.HermitianVariational`.

## Mathlib and `TruthMines/Core` Reuse and Gap

* **Reused from Mathlib v4.35.0**:
  * `Mathlib.Analysis.Convex.Birkhoff` (`doublyStochastic`, `doublyStochastic_eq_convexHull_permMatrix`,
    `exists_eq_sum_perm_of_mem_doublyStochastic`) — this package fills the majorization–doubly-stochastic
    equivalence TODO noted in `Mathlib/Analysis/Convex/Birkhoff.lean:27`.
  * `Mathlib.Analysis.Matrix.Spectrum` (`Matrix.IsHermitian.spectral_theorem`, `eigenvalues`,
    `eigenvalues₀`, `eigenvectorUnitary`) — establishes the Schur–Horn theorem cited as motivation
    for eigenvalue ordering in `Mathlib/Analysis/InnerProductSpace/Spectrum.lean`.
  * `Mathlib.Data.Fin.Tuple.Sort` (`Tuple.sort`, `Tuple.monotone_sort`),
    `Mathlib.Analysis.Convex.Function` / `Jensen`, and `Module.End.exists_eigenvalue` over `ℂ`.
* **Reused from `TruthMines.Core.LinearAlgebra.HermitianVariational`**:
  * `SortedSpectrum` (`sortedEigenvalues`, `matrixSortedEigenvalues`, `sortedEigenvalues_add_smul_id`,
    `sortedEigenvalues_eq_of_orthonormalBasis`, `sortedEigenvalues_eq_of_charpoly_eq`,
    `trace_eq_sum_sortedEigenvalues`),
  * `InterlacingWeyl` (`weyl_monotone`),
  * `KyFan` (`kyFan_sum_top_subadditive`; cf. `matrix_schur_diag_sum_bounds`, which proves the
    ordered top-`k` diagonal-sum inequality directly, whereas `schur_diag_isMajorizedBy_eigenvalues`
    here establishes full `IsMajorizedBy` via `unitaryStochastic` and bridges into Horn's converse).
* **Reused from `TruthMines.Core.LinearAlgebra.PlaneRotations`**:
  * `Plane` (`planeRotation`, `planeRotation_mem_SO`) — directly reused for the 2×2 real Givens
    rotations in the constructive inductive proof of Horn's theorem (`SchurHorn.lean`).
* **Related `TruthMines/Core` modules**:
  * `TruthMines.Core.LinearAlgebra.UnitarySpectrum` (`unitary_spectral_diagonalization`,
    `permUnitary`) — `normal_exists_unitary_diagonalization` in `LidskiiWielandt.lean` extends
    unitary diagonalization from unitary matrices to arbitrary normal complex matrices.
* **Missing from Mathlib v4.35.0 and `TruthMines/Core`**:
  vector majorization and weak submajorization (`x ≺ y`, `x ≺_w y`), Hardy–Littlewood–Pólya
  equivalence, Rado's permutohedron characterization, Karamata's inequality, Schur–Horn theorem,
  Ky Fan and Lidskii–Wielandt eigenvalue majorization, symmetric convex / Schatten `p`-norm
  perturbation bounds, finite-dimensional spectral theorem for normal complex matrices, and the
  Hermitian and normal Hoffman–Wielandt inequalities.

## Modules and Main Declarations

| Module | Key Declarations | Mathematical Content & Textbook Citations |
|---|---|---|
| [`Basic.lean`](Basic.lean) | `sortDesc`, `IsWeaklyMajorizedBy`, `IsMajorizedBy`, `isWeaklyMajorizedBy_iff_subset_sums`, `isMajorizedBy_iff_subset_sums`, `tTransform`, `tTransform_mem_doublyStochastic`, `isMajorizedBy_iff_exists_doublyStochastic`, `isMajorizedBy_iff_mem_convexHull_perm`, `exists_le_isMajorizedBy_of_isWeaklyMajorizedBy`, `sum_convex_le_of_isMajorizedBy`, `sum_monotone_convex_le_of_isWeaklyMajorizedBy`, `isWeaklyMajorizedBy_iff_forall_monotone_convexOn`, `isMajorizedBy_iff_forall_convexOn` | Decreasing rearrangement, weak/strong majorization, subset-sum characterizations, T-transforms, **Hardy–Littlewood–Pólya theorem** (`x ≺ y ↔ ∃ M ∈ doublyStochastic, M *ᵥ y = x`), **Rado permutohedron theorem**, weak-to-strong lift, and **Karamata's inequality** (convex and monotone-convex characterizations). Marshall–Olkin–Arnold, *Inequalities: Theory of Majorization and Its Applications* (2nd ed., 2011), Defs. 1.A.1–1.A.2, Lemma 2.B.1, Thm. 2.B.2, §4.C, Props. 4.B.1–4.B.2, Prop. 5.A.9; Bhatia, *Matrix Analysis* (GTM 169, 1997), Thms. II.1.10 and II.3.3. |
| [`SchurHorn.lean`](SchurHorn.lean) | `unitaryStochastic`, `unitaryStochastic_mem_doublyStochastic`, `schur_diag_eq_unitaryStochastic_mulVec`, `schur_diag_isMajorizedBy_eigenvalues`, `schur_diag_isMajorizedBy_matrixSortedEigenvalues`, `horn_real_symmetric`, `horn_hermitian`, `schurHorn_iff`, `schurHorn_real_symmetric_iff`, `schurHorn_convexHull_perm_iff` | Unitary-stochastic matrices, **Schur's theorem** (`diag(A) ≺ λ(A)`), constructive inductive 2×2 real Givens-rotation proof of **Horn's theorem** (real symmetric and `[RCLike 𝕜]` Hermitian), full **Schur–Horn equivalence**, and permutohedron characterization of Hermitian diagonals with prescribed spectrum. Schur (1923); Horn (1954); Horn–Johnson, *Matrix Analysis* (2nd ed., 2012), Thms. 4.3.45 and 4.3.48; Bhatia §II.1 and Ex. II.1.12. |
| [`LidskiiWielandt.lean`](LidskiiWielandt.lean) | `kyFan_majorization`, `matrix_kyFan_majorization`, `lidskii_wielandt_subset_sum`, `lidskii_majorization`, `lidskii_sub_majorization`, `matrix_lidskii_wielandt_subset_sum`, `matrix_lidskii_majorization`, `matrix_lidskii_sub_majorization`, `lidskii_convex_perturbation_le`, `schatten_p_perturbation_le`, `matrix_lidskii_convex_perturbation_le`, `matrix_schatten_p_perturbation_le`, `hoffman_wielandt_hermitian`, `matrix_hoffman_wielandt_hermitian`, `hoffman_wielandt_unitarily_diagonalizable`, `normal_exists_unitary_diagonalization`, `hoffman_wielandt_normal` | **Ky Fan majorization** (`λ(A + B) ≺ λ(A) + λ(B)`), **Lidskii–Wielandt eigenvalue majorization** (`λ(A + B) - λ(A) ≺ λ(B)` and `λ(A) - λ(B) ≺ λ(A - B)`) via Bhatia's positive/negative spectral split, symmetric convex and **Schatten `p`-norm (`1 ≤ p`) perturbation inequalities**, **Hermitian Hoffman–Wielandt** (operator and Frobenius-norm forms), **finite-dimensional normal spectral theorem over `ℂ`**, and **Normal Hoffman–Wielandt theorem** via Birkhoff–von Neumann on `unitaryStochastic (star U * V)`. Lidskii (1950); Wielandt (1955); Hoffman–Wielandt (1953); Bhatia Thms. III.4.1, III.4.4, and VI.4.1; Horn–Johnson Thms. 4.3.47 and 6.3.5. |

## Verification & Licensing

* **License**: Pure MIT files (`/- SPDX-License-Identifier: MIT -/`) with zero Apache-2.0
  `TruthMines/Core/` imports (all external imports are standard Mathlib modules and pure-MIT
  `TruthMines/Core/LinearAlgebra/{HermitianVariational,PlaneRotations}`).
* **Axioms**: Every theorem is kernel-checked in Lean 4.35 with `0 sorry`, `0` custom axioms,
  `0 native_decide`, `0 set_option maxHeartbeats`, and `0` warnings, depending only on the
  standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
