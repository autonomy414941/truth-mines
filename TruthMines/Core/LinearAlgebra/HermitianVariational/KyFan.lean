/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.HermitianVariational.SortedSpectrum

import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Ky Fan Extremal Principle, Eigenvalue Sum Inequalities, and Schur's Diagonal Bound

This module proves **Ky Fan's Minimum and Maximum Principles**, **Ky Fan's Eigenvalue Sum
Superadditivity and Subadditivity Inequalities**, and **Schur's Diagonal Majorization Bounds**
for symmetric operators on finite-dimensional inner product spaces over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`)
and their Hermitian matrix specializations (R. A. Horn & C. R. Johnson, *Matrix Analysis*, 2nd ed.,
Cambridge Univ. Press, 2012, Corollary 4.3.39 and Theorem 4.3.45; R. Bhatia, *Matrix Analysis*,
GTM 169, Springer, 1997, Chapter III).

Under the nondecreasing convention `λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}` (`sortedEigenvalues hT`), for every
`k ≤ n`:

* **Ky Fan Minimum Principle** (`kyFan_min_le`, `kyFan_min_isLeast`, `kyFan_min`):
  `∑_{i < k} λ_i(T) = min_{u : Fin k → E, Orthonormal 𝕜 u} ∑_{i < k} RCLike.re ⟪u i, T (u i)⟫_𝕜`.
* **Ky Fan Maximum Principle** (`le_kyFan_max`, `kyFan_max_isGreatest`, `kyFan_max`):
  `∑_{i < k} λ_{n - 1 - i}(T) = max_{u : Fin k → E, Orthonormal 𝕜 u} ∑_{i < k} RCLike.re ⟪u i, T (u i)⟫_𝕜`.
* **Ky Fan Eigenvalue Sum Inequalities** (`kyFan_sum_bottom_superadditive`,
  `kyFan_sum_top_subadditive`):
  `∑_{i < k} λ_i(A) + ∑_{i < k} λ_i(B) ≤ ∑_{i < k} λ_i(A + B)` and
  `∑_{i < k} λ_{n - 1 - i}(A + B) ≤ ∑_{i < k} λ_{n - 1 - i}(A) + ∑_{i < k} λ_{n - 1 - i}(B)`.
* **Schur's Diagonal Majorization Bounds** (`matrix_schur_diag_sum_bounds`):
  for every Hermitian matrix `A : Matrix n n 𝕜` and every `s : Finset n`,
  `∑_{i < |s|} λ_i(A) ≤ ∑_{j ∈ s} RCLike.re (A j j) ≤ ∑_{i < |s|} λ_{|n| - 1 - i}(A)`.
-/

set_option autoImplicit false

open scoped InnerProductSpace Matrix

@[expose] public section

namespace TruthMines.Core.LinearAlgebra.HermitianVariational

section Operator

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **Ky Fan Minimum Inequality** (Horn–Johnson Corollary 4.3.39 / Bhatia Chapter III):
for any symmetric operator `T : E →ₗ[𝕜] E` and any orthonormal `k`-tuple `u : Fin k → E`
(`k ≤ finrank E`), the sum of the `k` smallest eigenvalues is at most `∑ i, re ⟪u i, T (u i)⟫`. -/
theorem kyFan_min_le {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {k : ℕ}
    (hk : k ≤ Module.finrank 𝕜 E) {u : Fin k → E} (hu : Orthonormal 𝕜 u) :
    ∑ i : Fin k, sortedEigenvalues hT ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ≤
      ∑ i : Fin k, RCLike.re ⟪u i, T (u i)⟫_𝕜 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  let b := sortedEigenvectorBasis hT
  let lam := sortedEigenvalues hT
  let klast : Fin (Module.finrank 𝕜 E) := ⟨k - 1, by omega⟩
  let μ : ℝ := lam klast
  let w : Fin (Module.finrank 𝕜 E) → ℝ := fun r => ∑ j : Fin k, ‖⟪u j, b r⟫_𝕜‖ ^ 2
  have hsum_eq : ∑ j : Fin k, RCLike.re ⟪u j, T (u j)⟫_𝕜 = ∑ r, lam r * w r := by
    have hterm :
        ∀ j : Fin k,
          RCLike.re ⟪u j, T (u j)⟫_𝕜 = ∑ r, lam r * ‖⟪u j, b r⟫_𝕜‖ ^ 2 := by
      intro j
      rw [re_inner_self_eq_sum_sortedEigenvalues hT (u j)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [b.repr_apply_apply, norm_inner_symm]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [w, Finset.mul_sum]
  have hw_nonneg : ∀ r, 0 ≤ w r :=
    fun r => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw_le_one : ∀ r, w r ≤ 1 := by
    intro r
    have hbessel := hu.sum_inner_products_le (s := Finset.univ) (x := b r)
    have hnorm : ‖b r‖ = 1 := b.orthonormal.1 r
    simpa [w, hnorm] using hbessel
  have hw_sum : ∑ r, w r = (k : ℝ) := by
    dsimp [w]
    rw [Finset.sum_comm]
    have hparseval : ∀ j : Fin k, ∑ r, ‖⟪u j, b r⟫_𝕜‖ ^ 2 = 1 := by
      intro j
      have hp := b.sum_sq_norm_inner_right (u j)
      have hnorm : ‖u j‖ = 1 := hu.1 j
      have hsym : (∑ r, ‖⟪u j, b r⟫_𝕜‖ ^ 2) = ∑ r, ‖⟪b r, u j⟫_𝕜‖ ^ 2 :=
        Finset.sum_congr rfl fun r _ => by rw [norm_inner_symm]
      rw [hsym, hp, hnorm, one_pow]
    simp [hparseval]
  have hprefix :
      (∑ i : Fin k, (lam ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ - μ)) =
        ∑ r : Fin (Module.finrank 𝕜 E), if r.val < k then (lam r - μ) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ?_ ?_ ?_ ?_
    · intro i _
      simp [i.isLt]
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (Fin.val (n := Module.finrank 𝕜 E)) h)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r.val, hr⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _
      rfl
  have hshift_rhs :
      (∑ r, (lam r - μ) * w r) = (∑ r, lam r * w r) - μ * (k : ℝ) := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum]
  have hshift_lhs :
      (∑ i : Fin k, (lam ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ - μ)) =
        (∑ i : Fin k, lam ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) - μ * (k : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_comm]
  have hdiff_nonneg :
      0 ≤ (∑ r, (lam r - μ) * w r) -
        ∑ i : Fin k, (lam ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ - μ) := by
    rw [hprefix, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun r _ => ?_
    by_cases hr : r.val < k
    · simp only [hr, ite_true]
      have hrle : r ≤ klast := Fin.le_def.mpr (by dsimp [klast]; omega)
      have hlam : lam r - μ ≤ 0 := sub_nonpos.mpr (sortedEigenvalues_monotone hT hrle)
      have hw1 : w r - 1 ≤ 0 := sub_nonpos.mpr (hw_le_one r)
      have hmul : 0 ≤ (lam r - μ) * (w r - 1) := mul_nonneg_of_nonpos_of_nonpos hlam hw1
      linarith
    · simp only [hr, ite_false, sub_zero]
      have hkle : klast ≤ r := Fin.le_def.mpr (by dsimp [klast]; omega)
      have hlam : 0 ≤ lam r - μ := sub_nonneg.mpr (sortedEigenvalues_monotone hT hkle)
      exact mul_nonneg hlam (hw_nonneg r)
  rw [hsum_eq]
  linarith

/-- The bottom `k` sorted eigenvectors form an orthonormal `k`-tuple achieving the Ky Fan
minimum. -/
theorem exists_orthonormal_kyFan_min {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {k : ℕ}
    (hk : k ≤ Module.finrank 𝕜 E) :
    ∃ u : Fin k → E, Orthonormal 𝕜 u ∧
      ∑ i : Fin k, RCLike.re ⟪u i, T (u i)⟫_𝕜 =
        ∑ i : Fin k, sortedEigenvalues hT ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
  let f : Fin k → Fin (Module.finrank 𝕜 E) := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (congrArg (Fin.val (n := Module.finrank 𝕜 E)) h)
  refine ⟨fun i => sortedEigenvectorBasis hT (f i),
    (sortedEigenvectorBasis hT).orthonormal.comp f hf, ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_sortedEigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (sortedEigenvectorBasis hT).orthonormal.1 (f i)]
  simp [f]

/-- **Ky Fan Minimum Principle** (`IsLeast` form, Horn–Johnson Corollary 4.3.39). -/
theorem kyFan_min_isLeast {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {k : ℕ}
    (hk : k ≤ Module.finrank 𝕜 E) :
    IsLeast
      { r : ℝ | ∃ u : Fin k → E, Orthonormal 𝕜 u ∧
        r = ∑ i : Fin k, RCLike.re ⟪u i, T (u i)⟫_𝕜 }
      (∑ i : Fin k, sortedEigenvalues hT ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
  constructor
  · obtain ⟨u, hu, heq⟩ := exists_orthonormal_kyFan_min hT hk
    exact ⟨u, hu, heq.symm⟩
  · rintro r ⟨u, hu, rfl⟩
    exact kyFan_min_le hT hk hu

/-- **Ky Fan Minimum Principle** (`sInf` equation, Horn–Johnson Corollary 4.3.39). -/
theorem kyFan_min {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {k : ℕ}
    (hk : k ≤ Module.finrank 𝕜 E) :
    ∑ i : Fin k, sortedEigenvalues hT ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ =
      sInf { r : ℝ | ∃ u : Fin k → E, Orthonormal 𝕜 u ∧
        r = ∑ i : Fin k, RCLike.re ⟪u i, T (u i)⟫_𝕜 } :=
  (kyFan_min_isLeast hT hk).csInf_eq.symm

/-- **Ky Fan Maximum Inequality** (Horn–Johnson Corollary 4.3.39 / Bhatia Chapter III):
for any symmetric operator `T : E →ₗ[𝕜] E` and any orthonormal `k`-tuple `u : Fin k → E`
(`k ≤ finrank E`), `∑ i, re ⟪u i, T (u i)⟫` is at most the sum of the `k` largest eigenvalues
`∑_{i < k} λ_{n - 1 - i}(T)`. -/
theorem le_kyFan_max {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {k : ℕ}
    (hk : k ≤ Module.finrank 𝕜 E) {u : Fin k → E} (hu : Orthonormal 𝕜 u) :
    ∑ i : Fin k, RCLike.re ⟪u i, T (u i)⟫_𝕜 ≤
      ∑ i : Fin k, sortedEigenvalues hT
        ⟨Module.finrank 𝕜 E - 1 - i.val, by have := i.isLt; omega⟩ := by
  have hneg : (-T).IsSymmetric := by intro x y; simp [hT x y]
  have hmin := kyFan_min_le hneg hk hu
  have hlhs :
      (∑ i : Fin k, sortedEigenvalues hneg ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
        -∑ i : Fin k, sortedEigenvalues hT
          ⟨Module.finrank 𝕜 E - 1 - i.val, by have := i.isLt; omega⟩ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sortedEigenvalues_neg hT]
    congr 2
    ext
    simp only [Fin.val_rev]
    have := i.isLt
    omega
  have hrhs :
      (∑ i : Fin k, RCLike.re ⟪u i, (-T) (u i)⟫_𝕜) =
        -∑ i : Fin k, RCLike.re ⟪u i, T (u i)⟫_𝕜 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [hlhs, hrhs] at hmin
  linarith

/-- The top `k` sorted eigenvectors form an orthonormal `k`-tuple achieving the Ky Fan maximum. -/
theorem exists_orthonormal_kyFan_max {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {k : ℕ}
    (hk : k ≤ Module.finrank 𝕜 E) :
    ∃ u : Fin k → E, Orthonormal 𝕜 u ∧
      ∑ i : Fin k, RCLike.re ⟪u i, T (u i)⟫_𝕜 =
        ∑ i : Fin k, sortedEigenvalues hT
          ⟨Module.finrank 𝕜 E - 1 - i.val, by have := i.isLt; omega⟩ := by
  let f : Fin k → Fin (Module.finrank 𝕜 E) :=
    fun i => ⟨Module.finrank 𝕜 E - 1 - i.val, by have := i.isLt; omega⟩
  have hf : Function.Injective f := by
    intro a b h
    have hv := congrArg Fin.val h
    dsimp [f] at hv
    have ha := a.isLt
    have hb := b.isLt
    exact Fin.ext (by omega)
  refine ⟨fun i => sortedEigenvectorBasis hT (f i),
    (sortedEigenvectorBasis hT).orthonormal.comp f hf, ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_sortedEigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (sortedEigenvectorBasis hT).orthonormal.1 (f i)]
  simp [f]

/-- **Ky Fan Maximum Principle** (`IsGreatest` form, Horn–Johnson Corollary 4.3.39 /
Bhatia Chapter III). -/
theorem kyFan_max_isGreatest {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {k : ℕ}
    (hk : k ≤ Module.finrank 𝕜 E) :
    IsGreatest
      { r : ℝ | ∃ u : Fin k → E, Orthonormal 𝕜 u ∧
        r = ∑ i : Fin k, RCLike.re ⟪u i, T (u i)⟫_𝕜 }
      (∑ i : Fin k, sortedEigenvalues hT
        ⟨Module.finrank 𝕜 E - 1 - i.val, by have := i.isLt; omega⟩) := by
  constructor
  · obtain ⟨u, hu, heq⟩ := exists_orthonormal_kyFan_max hT hk
    exact ⟨u, hu, heq.symm⟩
  · rintro r ⟨u, hu, rfl⟩
    exact le_kyFan_max hT hk hu

/-- **Ky Fan Maximum Principle** (`sSup` equation, Horn–Johnson Corollary 4.3.39 /
Bhatia Chapter III). -/
theorem kyFan_max {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {k : ℕ}
    (hk : k ≤ Module.finrank 𝕜 E) :
    ∑ i : Fin k, sortedEigenvalues hT
        ⟨Module.finrank 𝕜 E - 1 - i.val, by have := i.isLt; omega⟩ =
      sSup { r : ℝ | ∃ u : Fin k → E, Orthonormal 𝕜 u ∧
        r = ∑ i : Fin k, RCLike.re ⟪u i, T (u i)⟫_𝕜 } :=
  (kyFan_max_isGreatest hT hk).csSup_eq.symm

/-- **Ky Fan Superadditivity of Bottom-`k` Eigenvalue Sums** (Horn–Johnson Corollary 4.3.39):
for symmetric operators `A, B : E →ₗ[𝕜] E` and `k ≤ finrank E`,
`∑_{i < k} λ_i(A) + ∑_{i < k} λ_i(B) ≤ ∑_{i < k} λ_i(A + B)`. -/
theorem kyFan_sum_bottom_superadditive {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) {k : ℕ} (hk : k ≤ Module.finrank 𝕜 E) :
    (∑ i : Fin k, sortedEigenvalues hA ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) +
        (∑ i : Fin k, sortedEigenvalues hB ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ≤
      ∑ i : Fin k, sortedEigenvalues (hA.add hB) ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
  obtain ⟨u, hu, heq⟩ := exists_orthonormal_kyFan_min (hA.add hB) hk
  have h1 := kyFan_min_le hA hk hu
  have h2 := kyFan_min_le hB hk hu
  have hadd :
      (∑ i : Fin k, RCLike.re ⟪u i, (A + B) (u i)⟫_𝕜) =
        (∑ i : Fin k, RCLike.re ⟪u i, A (u i)⟫_𝕜) +
          (∑ i : Fin k, RCLike.re ⟪u i, B (u i)⟫_𝕜) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [LinearMap.add_apply, inner_add_right]
  linarith

/-- **Ky Fan Subadditivity of Top-`k` Eigenvalue Sums** (Horn–Johnson Corollary 4.3.39 /
Bhatia Chapter III):
for symmetric operators `A, B : E →ₗ[𝕜] E` and `k ≤ finrank E`,
`∑_{i < k} λ_{n - 1 - i}(A + B) ≤ ∑_{i < k} λ_{n - 1 - i}(A) + ∑_{i < k} λ_{n - 1 - i}(B)`. -/
theorem kyFan_sum_top_subadditive {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) {k : ℕ} (hk : k ≤ Module.finrank 𝕜 E) :
    (∑ i : Fin k, sortedEigenvalues (hA.add hB)
        ⟨Module.finrank 𝕜 E - 1 - i.val, by have := i.isLt; omega⟩) ≤
      (∑ i : Fin k, sortedEigenvalues hA
          ⟨Module.finrank 𝕜 E - 1 - i.val, by have := i.isLt; omega⟩) +
        (∑ i : Fin k, sortedEigenvalues hB
          ⟨Module.finrank 𝕜 E - 1 - i.val, by have := i.isLt; omega⟩) := by
  obtain ⟨u, hu, heq⟩ := exists_orthonormal_kyFan_max (hA.add hB) hk
  have h1 := le_kyFan_max hA hk hu
  have h2 := le_kyFan_max hB hk hu
  have hadd :
      (∑ i : Fin k, RCLike.re ⟪u i, (A + B) (u i)⟫_𝕜) =
        (∑ i : Fin k, RCLike.re ⟪u i, A (u i)⟫_𝕜) +
          (∑ i : Fin k, RCLike.re ⟪u i, B (u i)⟫_𝕜) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [LinearMap.add_apply, inner_add_right]
  linarith

end Operator

section Matrix

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Ky Fan Minimum Principle for Hermitian Matrices** (`IsLeast` form,
Horn–Johnson Corollary 4.3.39). -/
theorem matrix_kyFan_min_isLeast {A : Matrix n n 𝕜} (hA : A.IsHermitian) {k : ℕ}
    (hk : k ≤ Fintype.card n) :
    IsLeast
      { r : ℝ | ∃ u : Fin k → EuclideanSpace 𝕜 n, Orthonormal 𝕜 u ∧
        r = ∑ i : Fin k, RCLike.re ⟪u i, A.toEuclideanLin (u i)⟫_𝕜 }
      (∑ i : Fin k, matrixSortedEigenvalues hA ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
  have hk' : k ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by simpa [finrank_euclideanSpace] using hk
  have h := kyFan_min_isLeast (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) hk'
  have hsum :
      (∑ i : Fin k, sortedEigenvalues (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
          ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) =
        ∑ i : Fin k, matrixSortedEigenvalues hA ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sortedEigenvalues_toEuclideanLin_eq hA]
    rfl
  rwa [hsum] at h

/-- **Ky Fan Minimum Principle for Hermitian Matrices** (`sInf` equation). -/
theorem matrix_kyFan_min {A : Matrix n n 𝕜} (hA : A.IsHermitian) {k : ℕ}
    (hk : k ≤ Fintype.card n) :
    ∑ i : Fin k, matrixSortedEigenvalues hA ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ =
      sInf { r : ℝ | ∃ u : Fin k → EuclideanSpace 𝕜 n, Orthonormal 𝕜 u ∧
        r = ∑ i : Fin k, RCLike.re ⟪u i, A.toEuclideanLin (u i)⟫_𝕜 } :=
  (matrix_kyFan_min_isLeast hA hk).csInf_eq.symm

/-- **Ky Fan Maximum Principle for Hermitian Matrices** (`IsGreatest` form,
Horn–Johnson Corollary 4.3.39). -/
theorem matrix_kyFan_max_isGreatest {A : Matrix n n 𝕜} (hA : A.IsHermitian) {k : ℕ}
    (hk : k ≤ Fintype.card n) :
    IsGreatest
      { r : ℝ | ∃ u : Fin k → EuclideanSpace 𝕜 n, Orthonormal 𝕜 u ∧
        r = ∑ i : Fin k, RCLike.re ⟪u i, A.toEuclideanLin (u i)⟫_𝕜 }
      (∑ i : Fin k, matrixSortedEigenvalues hA
        ⟨Fintype.card n - 1 - i.val, by have := i.isLt; omega⟩) := by
  have hk' : k ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by simpa [finrank_euclideanSpace] using hk
  have h := kyFan_max_isGreatest (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) hk'
  have hsum :
      (∑ i : Fin k, sortedEigenvalues (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
          ⟨Module.finrank 𝕜 (EuclideanSpace 𝕜 n) - 1 - i.val, by have := i.isLt; omega⟩) =
        ∑ i : Fin k, matrixSortedEigenvalues hA
          ⟨Fintype.card n - 1 - i.val, by have := i.isLt; omega⟩ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sortedEigenvalues_toEuclideanLin_eq hA]
    congr 1
    ext
    simp [finrank_euclideanSpace]
  rwa [hsum] at h

/-- **Ky Fan Maximum Principle for Hermitian Matrices** (`sSup` equation). -/
theorem matrix_kyFan_max {A : Matrix n n 𝕜} (hA : A.IsHermitian) {k : ℕ}
    (hk : k ≤ Fintype.card n) :
    ∑ i : Fin k, matrixSortedEigenvalues hA
        ⟨Fintype.card n - 1 - i.val, by have := i.isLt; omega⟩ =
      sSup { r : ℝ | ∃ u : Fin k → EuclideanSpace 𝕜 n, Orthonormal 𝕜 u ∧
        r = ∑ i : Fin k, RCLike.re ⟪u i, A.toEuclideanLin (u i)⟫_𝕜 } :=
  (matrix_kyFan_max_isGreatest hA hk).csSup_eq.symm

/-- **Ky Fan Superadditivity of Bottom-`k` Eigenvalue Sums for Hermitian Matrices**. -/
theorem matrix_kyFan_sum_bottom_superadditive {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card n) :
    (∑ i : Fin k, matrixSortedEigenvalues hA ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) +
        (∑ i : Fin k, matrixSortedEigenvalues hB ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ≤
      ∑ i : Fin k, matrixSortedEigenvalues (hA.add hB) ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
  have hk' : k ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by simpa [finrank_euclideanSpace] using hk
  have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hsymB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have h := kyFan_sum_bottom_superadditive hsymA hsymB hk'
  have hEqSum :
      ∀ (C : Matrix n n 𝕜) (hC : C.IsHermitian) (hsymC : C.toEuclideanLin.IsSymmetric),
        (∑ i : Fin k, sortedEigenvalues hsymC ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) =
          ∑ i : Fin k, matrixSortedEigenvalues hC ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
    intro C hC hsymC
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matrixSortedEigenvalues_eq_sortedEigenvalues hC]
    refine sortedEigenvalues_eq_of_charpoly_eq _ _ rfl rfl _
  have hAB :
      (∑ i : Fin k, sortedEigenvalues (hsymA.add hsymB) ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) =
        ∑ i : Fin k, matrixSortedEigenvalues (hA.add hB) ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matrixSortedEigenvalues_eq_sortedEigenvalues (hA.add hB)]
    refine sortedEigenvalues_eq_of_charpoly_eq _ _ rfl ?_ _
    rw [map_add]
  rw [hEqSum A hA hsymA, hEqSum B hB hsymB, hAB] at h
  exact h

/-- **Ky Fan Subadditivity of Top-`k` Eigenvalue Sums for Hermitian Matrices**. -/
theorem matrix_kyFan_sum_top_subadditive {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card n) :
    (∑ i : Fin k, matrixSortedEigenvalues (hA.add hB)
        ⟨Fintype.card n - 1 - i.val, by have := i.isLt; omega⟩) ≤
      (∑ i : Fin k, matrixSortedEigenvalues hA
          ⟨Fintype.card n - 1 - i.val, by have := i.isLt; omega⟩) +
        (∑ i : Fin k, matrixSortedEigenvalues hB
          ⟨Fintype.card n - 1 - i.val, by have := i.isLt; omega⟩) := by
  have hk' : k ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by simpa [finrank_euclideanSpace] using hk
  have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hsymB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have h := kyFan_sum_top_subadditive hsymA hsymB hk'
  have hEqSum :
      ∀ (C : Matrix n n 𝕜) (hC : C.IsHermitian) (hsymC : C.toEuclideanLin.IsSymmetric),
        (∑ i : Fin k, sortedEigenvalues hsymC
            ⟨Module.finrank 𝕜 (EuclideanSpace 𝕜 n) - 1 - i.val, by have := i.isLt; omega⟩) =
          ∑ i : Fin k, matrixSortedEigenvalues hC
            ⟨Fintype.card n - 1 - i.val, by have := i.isLt; omega⟩ := by
    intro C hC hsymC
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matrixSortedEigenvalues_eq_sortedEigenvalues hC]
    have h1 := sortedEigenvalues_eq_of_charpoly_eq
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hC) hsymC rfl rfl
      ⟨Module.finrank 𝕜 (EuclideanSpace 𝕜 n) - 1 - i.val, by have := i.isLt; omega⟩
    rw [h1]
    congr 1
    ext
    simp [finrank_euclideanSpace]
  have hAB :
      (∑ i : Fin k, sortedEigenvalues (hsymA.add hsymB)
          ⟨Module.finrank 𝕜 (EuclideanSpace 𝕜 n) - 1 - i.val, by have := i.isLt; omega⟩) =
        ∑ i : Fin k, matrixSortedEigenvalues (hA.add hB)
          ⟨Fintype.card n - 1 - i.val, by have := i.isLt; omega⟩ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matrixSortedEigenvalues_eq_sortedEigenvalues (hA.add hB)]
    have h1 := sortedEigenvalues_eq_of_charpoly_eq
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB)) (hsymA.add hsymB) rfl
      (by rw [map_add])
      ⟨Module.finrank 𝕜 (EuclideanSpace 𝕜 n) - 1 - i.val, by have := i.isLt; omega⟩
    rw [h1]
    congr 1
    ext
    simp [finrank_euclideanSpace]
  rw [hEqSum A hA hsymA, hEqSum B hB hsymB, hAB] at h
  exact h

/-- **Schur's Diagonal Majorization Bounds** (Horn–Johnson Theorem 4.3.45):
for any Hermitian matrix `A : Matrix n n 𝕜` and any subset `s : Finset n` of diagonal indices,
the sum of diagonal entries `∑ j ∈ s, RCLike.re (A j j)` is bounded below by the sum of the
`s.card` smallest eigenvalues and above by the sum of the `s.card` largest eigenvalues. -/
theorem matrix_schur_diag_sum_bounds {A : Matrix n n 𝕜} (hA : A.IsHermitian) (s : Finset n) :
    (∑ i : Fin s.card, matrixSortedEigenvalues hA
        ⟨i.val, lt_of_lt_of_le i.isLt (Finset.card_le_univ s)⟩) ≤
        (∑ j ∈ s, RCLike.re (A j j)) ∧
      (∑ j ∈ s, RCLike.re (A j j)) ≤
        ∑ i : Fin s.card, matrixSortedEigenvalues hA
          ⟨Fintype.card n - 1 - i.val, by have := i.isLt; have := Finset.card_le_univ s; omega⟩ := by
  let e : Fin s.card ≃ {j : n // j ∈ s} := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let f : Fin s.card → n := fun i => (e i).val
  have hf : Function.Injective f := fun a b h => e.injective (Subtype.ext h)
  let u : Fin s.card → EuclideanSpace 𝕜 n := fun i => EuclideanSpace.basisFun n 𝕜 (f i)
  have hu : Orthonormal 𝕜 u := (EuclideanSpace.basisFun n 𝕜).orthonormal.comp f hf
  have hdiag : ∀ j : n,
      RCLike.re ⟪EuclideanSpace.basisFun n 𝕜 j,
        A.toEuclideanLin (EuclideanSpace.basisFun n 𝕜 j)⟫_𝕜 = RCLike.re (A j j) := by
    intro j
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (A *ᵥ (EuclideanSpace.basisFun n 𝕜 j).ofLp) ⬝ᵥ star (EuclideanSpace.basisFun n 𝕜 j).ofLp =
      A j j
    simp only [EuclideanSpace.basisFun_apply, dotProduct, Pi.star_apply, RCLike.star_def]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hx
      simp [hx]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hsum_diag :
      (∑ i : Fin s.card, RCLike.re ⟪u i, A.toEuclideanLin (u i)⟫_𝕜) =
        ∑ j ∈ s, RCLike.re (A j j) := by
    simp_rw [u, hdiag]
    rw [← Finset.sum_attach s (fun j => RCLike.re (A j j))]
    exact Fintype.sum_equiv e (fun i => RCLike.re (A (e i).val (e i).val))
      (fun x => RCLike.re (A x.val x.val)) (fun _ => rfl)
  have hmin := (matrix_kyFan_min_isLeast hA (Finset.card_le_univ s)).2 ⟨u, hu, hsum_diag.symm⟩
  have hmax := (matrix_kyFan_max_isGreatest hA (Finset.card_le_univ s)).2 ⟨u, hu, hsum_diag.symm⟩
  exact ⟨hmin, hmax⟩

end Matrix

end TruthMines.Core.LinearAlgebra.HermitianVariational
