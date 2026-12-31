# Hermitian Variational Spectral Theory

This package formalizes the classical variational theory of eigenvalues for symmetric linear
operators on finite-dimensional inner product spaces over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`) and for
Hermitian matrices `A : Matrix n n 𝕜` (`A.IsHermitian`).

## Eigenvalue Ordering Convention and Mathlib Reuse

Mathlib already provides the finite-dimensional spectral theorem and Rayleigh quotient:

* `Mathlib.Analysis.InnerProductSpace.Spectrum` (`LinearMap.IsSymmetric.eigenvalues`,
  `LinearMap.IsSymmetric.eigenvectorBasis`), where eigenvalues are indexed by `Fin n` in
  **nonincreasing** order `λ₀ ≥ λ₁ ≥ ⋯ ≥ λ_{n-1}`.
* `Mathlib.Analysis.InnerProductSpace.Rayleigh` (`ContinuousLinearMap.rayleighQuotient`).
* `Mathlib.Analysis.Matrix.Spectrum` (`Matrix.IsHermitian.eigenvalues₀`,
  `Matrix.IsHermitian.eigenvalues`, `Matrix.IsHermitian.eigenvectorBasis`).

This package builds directly on those definitions without duplicating them. Following the standard
convention of Horn & Johnson (Chapter 4), `sortedEigenvalues hT` and `matrixSortedEigenvalues hA`
reverse the index via `Fin.rev` to index the real eigenvalues in **nondecreasing** order:

```text
λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}.
```

The matching orthonormal eigenbasis `sortedEigenvectorBasis hT` is obtained by reindexing
`hT.eigenvectorBasis rfl` via `Fin.revPerm`, and `rayleighQuotient` is a thin abbreviation for
`T.toContinuousLinearMap.rayleighQuotient`.

## Modules and Main Theorems

| Module | Main declarations | Reference |
| --- | --- | --- |
| [SortedSpectrum.lean](SortedSpectrum.lean) | `sortedEigenvalues`, `sortedEigenvectorBasis`, `sortedEigenvalues_monotone`, `sortedEigenvalues_conj_isometry`, `sortedEigenvalues_neg`, `sortedEigenvalues_smul_nonneg`, `sortedEigenvalues_smul_nonpos`, `sortedEigenvalues_add_smul_id`, `re_inner_self_eq_sum_sortedEigenvalues`, `rayleighQuotient_eq_sum_sortedEigenvalues`, `trace_eq_sum_sortedEigenvalues`, `abs_sortedEigenvalues_le_opNorm`, `opNorm_le_of_abs_sortedEigenvalues_le`, `matrixSortedEigenvalues`, `matrixSortedEigenvalues_eq_sortedEigenvalues` | Horn–Johnson §4.1–4.2 |
| [CourantFischer.lean](CourantFischer.lean) | `courantFischer_minMax_isLeast`, `courantFischer_minMax`, `courantFischer_maxMin_isGreatest`, `courantFischer_maxMin`, `courantFischer_maxMin_orthogonal`, `courantFischer_minMax_orthogonal`, `exists_nonzero_le_rayleighQuotient_of_finrank`, `exists_submodule_rayleighQuotient_le`, `matrix_courantFischer_minMax`, `matrix_courantFischer_maxMin` | Horn–Johnson Thm. 4.2.6; Bhatia Cor. III.1.2 |
| [InterlacingWeyl.lean](InterlacingWeyl.lean) | `poincare_separation`, `poincare_separation_submodule`, `cauchy_interlacing`, `cauchy_interlacing_codim_one`, `weyl_lower`, `weyl_upper`, `weyl_monotone`, `weyl_perturbation_bounds`, `weyl_perturbation_spectral_radius`, `weyl_perturbation_opNorm`, `matrix_weyl_lower`, `matrix_weyl_upper`, `matrix_weyl_monotone`, `matrix_weyl_perturbation_opNorm` | Horn–Johnson Thms. 4.3.1, 4.3.17, 4.3.28, Cors. 4.3.12, 4.3.15, 4.3.37 |
| [KyFan.lean](KyFan.lean) | `kyFan_min_le`, `kyFan_min_isLeast`, `kyFan_min`, `le_kyFan_max`, `kyFan_max_isGreatest`, `kyFan_max`, `kyFan_sum_bottom_superadditive`, `kyFan_sum_top_subadditive`, `matrix_kyFan_min`, `matrix_kyFan_max`, `matrix_kyFan_sum_bottom_superadditive`, `matrix_kyFan_sum_top_subadditive`, `matrix_schur_diag_sum_bounds` | Horn–Johnson Cor. 4.3.39, Thm. 4.3.45; Bhatia Ch. III |

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  Chapter 4 (§§4.2–4.3: Theorems 4.2.6, 4.3.1, 4.3.17, 4.3.28, 4.3.45; Corollaries 4.3.12,
  4.3.15, 4.3.37, 4.3.39).
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997,
  Chapter III.
