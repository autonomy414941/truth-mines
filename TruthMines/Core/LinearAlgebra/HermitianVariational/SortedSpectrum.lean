/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.LinearAlgebra.Trace

/-!
# Sorted Eigenvalues and Rayleigh Quotients for Symmetric Operators and Hermitian Matrices

This module establishes the nondecreasing eigenvalue convention
`λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}` (Horn–Johnson, *Matrix Analysis*, 2nd ed., Chapter 4) on top of
Mathlib's spectral theorem (`LinearMap.IsSymmetric.eigenvalues`, which is sorted in nonincreasing
order) and Rayleigh quotient (`ContinuousLinearMap.rayleighQuotient`), without duplicating either.

## Main definitions

* `sortedEigenvalues hT`: the `Fin (Module.finrank 𝕜 E) → ℝ` sequence of real eigenvalues of a
  symmetric linear operator `T : E →ₗ[𝕜] E` in nondecreasing order, defined by reversing
  Mathlib's nonincreasing `hT.eigenvalues rfl`.
* `sortedEigenvectorBasis hT`: the matching orthonormal eigenbasis of `E`, obtained by reindexing
  Mathlib's `hT.eigenvectorBasis rfl` via `Fin.revPerm`.
* `rayleighQuotient T x`: thin abbreviation for `T.toContinuousLinearMap.rayleighQuotient x`.
* `matrixSortedEigenvalues hA`: the `Fin (Fintype.card n) → ℝ` sequence of real eigenvalues of a
  Hermitian matrix `A : Matrix n n 𝕜` in nondecreasing order, reversing `hA.eigenvalues₀`.

## Main results

* `sortedEigenvalues_monotone`: monotonicity `λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}`.
* `sortedEigenvalues_eq_of_charpoly_eq` and `sortedEigenvalues_conj_isometry`: characteristic
  polynomial characterization and invariance under `LinearIsometryEquiv` conjugation.
* `sortedEigenvalues_neg`, `sortedEigenvalues_smul_nonneg`, `sortedEigenvalues_smul_nonpos`,
  `sortedEigenvalues_add_smul_id`: affine and scaling transformation laws.
* `re_inner_self_eq_sum_sortedEigenvalues` and `rayleighQuotient_eq_sum_sortedEigenvalues`:
  quadratic-form and Rayleigh-quotient spectral expansions.
* `rayleighQuotient_le_of_mem_span_le` and `le_rayleighQuotient_of_mem_span_ge`: Rayleigh bounds
  on prefix and suffix eigenvector spans.
* `abs_sortedEigenvalues_le_opNorm` and `opNorm_le_of_abs_sortedEigenvalues_le`: operator-norm
  spectral radius characterization.
* `matrixSortedEigenvalues_eq_sortedEigenvalues`: bridge between Hermitian matrices and symmetric
  operators on `EuclideanSpace 𝕜 n`.
-/

set_option autoImplicit false

open scoped InnerProductSpace Matrix

@[expose] public section

namespace TruthMines.Core.LinearAlgebra.HermitianVariational

section Operator

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- The real eigenvalues of a symmetric linear map `T` on a finite-dimensional inner product space
`E`, sorted in **nondecreasing** order `λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}` (Horn–Johnson Ch. 4 convention),
defined by reversing Mathlib's nonincreasing `LinearMap.IsSymmetric.eigenvalues`. -/
noncomputable def sortedEigenvalues {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) :
    Fin (Module.finrank 𝕜 E) → ℝ :=
  fun i => hT.eigenvalues rfl i.rev

/-- An orthonormal eigenbasis of `E` for `T`, ordered to match `sortedEigenvalues hT`
(nondecreasing eigenvalues). -/
noncomputable def sortedEigenvectorBasis {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) :
    OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E :=
  (hT.eigenvectorBasis rfl).reindex Fin.revPerm

/-- The Rayleigh quotient `RCLike.re ⟪T x, x⟫_𝕜 / ‖x‖ ^ 2` of a linear map `T` on a
finite-dimensional inner product space, delegating directly to Mathlib's
`ContinuousLinearMap.rayleighQuotient`. -/
noncomputable abbrev rayleighQuotient (T : E →ₗ[𝕜] E) (x : E) : ℝ :=
  T.toContinuousLinearMap.rayleighQuotient x

theorem sortedEigenvalues_eq_eigenvalues_rev {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (i : Fin (Module.finrank 𝕜 E)) :
    sortedEigenvalues hT i = hT.eigenvalues rfl i.rev :=
  rfl

theorem eigenvalues_eq_sortedEigenvalues_rev {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (i : Fin (Module.finrank 𝕜 E)) :
    hT.eigenvalues rfl i = sortedEigenvalues hT i.rev := by
  simp [sortedEigenvalues]

/-- `sortedEigenvalues hT` is nondecreasing: `i ≤ j → λ_i ≤ λ_j`. -/
theorem sortedEigenvalues_monotone {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) :
    Monotone (sortedEigenvalues hT) := by
  intro i j hij
  exact hT.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr hij)

theorem sortedEigenvectorBasis_apply {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (i : Fin (Module.finrank 𝕜 E)) :
    sortedEigenvectorBasis hT i = hT.eigenvectorBasis rfl i.rev := by
  simp [sortedEigenvectorBasis]

theorem hasEigenvector_sortedEigenvectorBasis {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (i : Fin (Module.finrank 𝕜 E)) :
    Module.End.HasEigenvector T (sortedEigenvalues hT i) (sortedEigenvectorBasis hT i) := by
  rw [sortedEigenvalues_eq_eigenvalues_rev, sortedEigenvectorBasis_apply]
  exact hT.hasEigenvector_eigenvectorBasis rfl i.rev

theorem hasEigenvalue_sortedEigenvalues {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (i : Fin (Module.finrank 𝕜 E)) :
    Module.End.HasEigenvalue T (sortedEigenvalues hT i) :=
  Module.End.hasEigenvalue_of_hasEigenvector (hasEigenvector_sortedEigenvectorBasis hT i)

@[simp]
theorem apply_sortedEigenvectorBasis {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (i : Fin (Module.finrank 𝕜 E)) :
    T (sortedEigenvectorBasis hT i) =
      (sortedEigenvalues hT i : 𝕜) • sortedEigenvectorBasis hT i := by
  rw [sortedEigenvalues_eq_eigenvalues_rev, sortedEigenvectorBasis_apply]
  exact hT.apply_eigenvectorBasis rfl i.rev

theorem sortedEigenvectorBasis_repr_apply {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (x : E)
    (i : Fin (Module.finrank 𝕜 E)) :
    (sortedEigenvectorBasis hT).repr (T x) i =
      (sortedEigenvalues hT i : 𝕜) * (sortedEigenvectorBasis hT).repr x i := by
  rw [OrthonormalBasis.repr_apply_apply, sortedEigenvectorBasis_apply,
    ← OrthonormalBasis.repr_apply_apply, hT.eigenvectorBasis_apply_self_apply rfl x i.rev,
    OrthonormalBasis.repr_apply_apply, ← sortedEigenvectorBasis_apply,
    ← OrthonormalBasis.repr_apply_apply, sortedEigenvalues_eq_eigenvalues_rev]

/-- Transport of Mathlib's `hT.eigenvalues hm` across `hm : Module.finrank 𝕜 E = m`. -/
theorem eigenvalues_cast {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {m : ℕ}
    (hm : Module.finrank 𝕜 E = m) (j : Fin m) :
    hT.eigenvalues hm j = hT.eigenvalues rfl (j.cast hm.symm) := by
  have hl : List.ofFn (hT.eigenvalues hm) = List.ofFn (hT.eigenvalues rfl) :=
    (hT.sort_roots_charpoly_eq_eigenvalues hm).symm.trans
      (hT.sort_roots_charpoly_eq_eigenvalues rfl)
  have hget := congrArg (fun l => l[j.val]?) hl
  have hlt : j.val < Module.finrank 𝕜 E := hm ▸ j.isLt
  simp only [List.getElem?_ofFn, j.isLt, hlt, dite_true] at hget
  exact Option.some.inj hget

/-- The multiset of `sortedEigenvalues hT` agrees with the multiset of Mathlib's `hT.eigenvalues`. -/
theorem multiset_sortedEigenvalues_eq {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) :
    Multiset.ofList (List.ofFn (sortedEigenvalues hT)) =
      Multiset.ofList (List.ofFn (hT.eigenvalues rfl)) := by
  rw [← Fin.univ_val_map, ← Fin.univ_val_map]
  change Multiset.map (hT.eigenvalues rfl ∘ Fin.revPerm) Finset.univ.val =
    Multiset.map (hT.eigenvalues rfl) Finset.univ.val
  rw [← Multiset.map_map]
  congr 1
  exact Finset.map_univ_equiv Fin.revPerm |> congrArg Finset.val

open Polynomial in
theorem charpoly_eq_prod_sortedEigenvalues {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) :
    T.charpoly = ∏ i, (X - C (sortedEigenvalues hT i : 𝕜)) := by
  rw [hT.charpoly_eq rfl]
  exact (Equiv.prod_comp Fin.revPerm (fun i => X - C (hT.eigenvalues rfl i : 𝕜))).symm

/-- Two monotone real sequences on `Fin n` with the same multiset of values are equal. -/
theorem eq_of_monotone_of_multiset_eq {n : ℕ} {f g : Fin n → ℝ}
    (hf : Monotone f) (hg : Monotone g)
    (h : Multiset.ofList (List.ofFn f) = Multiset.ofList (List.ofFn g)) :
    f = g := by
  have hsort :
      (Multiset.ofList (List.ofFn f)).sort (· ≤ ·) =
        (Multiset.ofList (List.ofFn g)).sort (· ≤ ·) := by
    rw [h]
  have hf_sort : (Multiset.ofList (List.ofFn f)).sort (· ≤ ·) = List.ofFn f := by
    rw [Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedLE_iff_pairwise]
    exact hf.sortedLE_ofFn
  have hg_sort : (Multiset.ofList (List.ofFn g)).sort (· ≤ ·) = List.ofFn g := by
    rw [Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedLE_iff_pairwise]
    exact hg.sortedLE_ofFn
  rw [hf_sort, hg_sort] at hsort
  exact List.ofFn_inj.mp hsort

/-- Uniqueness of `sortedEigenvalues` from an orthonormal basis diagonalizing `T` with monotone
real eigenvalues. -/
theorem sortedEigenvalues_eq_of_orthonormalBasis {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (μ : Fin (Module.finrank 𝕜 E) → ℝ)
    (hμ : Monotone μ) (hdiag : ∀ i, T (b i) = (μ i : 𝕜) • b i) :
    sortedEigenvalues hT = μ := by
  have hchar : T.charpoly = ∏ i, (Polynomial.X - Polynomial.C (μ i : 𝕜)) := by
    rw [← T.charpoly_toMatrix b.toBasis]
    have hmat : T.toMatrix b.toBasis b.toBasis = Matrix.diagonal (fun i => (μ i : 𝕜)) := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hdiag, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, ← OrthonormalBasis.coe_toBasis, b.toBasis.repr_self,
        Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases h : j = i
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [hmat, Matrix.charpoly_diagonal]
  have hroots :
      Multiset.map (fun i => (sortedEigenvalues hT i : 𝕜)) Finset.univ.val =
        Multiset.map (fun i => (μ i : 𝕜)) Finset.univ.val := by
    have h1 := congrArg Polynomial.roots (charpoly_eq_prod_sortedEigenvalues hT)
    have h2 := congrArg Polynomial.roots hchar
    rw [Polynomial.roots_prod _ _ (by
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])] at h1 h2
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at h1 h2
    exact h1.symm.trans h2
  have hre := congrArg (Multiset.map RCLike.re) hroots
  rw [Multiset.map_map, Multiset.map_map] at hre
  simp only [Function.comp_def, RCLike.ofReal_re, Fin.univ_val_map] at hre
  exact eq_of_monotone_of_multiset_eq (sortedEigenvalues_monotone hT) hμ hre

/-- Equal characteristic polynomials imply identical sorted eigenvalues (even across different
finite-dimensional inner product spaces of the same dimension). -/
theorem sortedEigenvalues_eq_of_charpoly_eq {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
    {T : E →ₗ[𝕜] E} {T' : E' →ₗ[𝕜] E'}
    (hT : T.IsSymmetric) (hT' : T'.IsSymmetric)
    (hdim : Module.finrank 𝕜 E' = Module.finrank 𝕜 E)
    (hchar : T'.charpoly = T.charpoly) (i : Fin (Module.finrank 𝕜 E')) :
    sortedEigenvalues hT' i = sortedEigenvalues hT (i.cast hdim) := by
  have heq : hT'.eigenvalues hdim = hT.eigenvalues rfl :=
    (LinearMap.IsSymmetric.eigenvalues_eq_eigenvalues_iff hT' hdim hT rfl).mpr hchar
  have hcast : hT'.eigenvalues rfl i.rev = hT'.eigenvalues hdim (i.rev.cast hdim) := by
    simpa using (eigenvalues_cast hT' hdim (i.rev.cast hdim)).symm
  rw [sortedEigenvalues_eq_eigenvalues_rev, hcast, heq, sortedEigenvalues_eq_eigenvalues_rev]
  congr 1
  ext
  simp [Fin.val_rev, hdim]

/-- Sorted eigenvalues are invariant under unitary / isometric conjugation `V⁻¹ ∘ T ∘ V`. -/
theorem sortedEigenvalues_conj_isometry {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
    {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (V : E' ≃ₗᵢ[𝕜] E)
    (i : Fin (Module.finrank 𝕜 E')) :
    let T' : E' →ₗ[𝕜] E' := V.symm.toLinearMap ∘ₗ T ∘ₗ V.toLinearMap
    have hT' : T'.IsSymmetric := by
      intro x y
      change ⟪V.symm (T (V x)), y⟫_𝕜 = ⟪x, V.symm (T (V y))⟫_𝕜
      rw [← V.inner_map_map, ← V.inner_map_map]
      simp only [LinearIsometryEquiv.apply_symm_apply]
      exact hT (V x) (V y)
    sortedEigenvalues hT' i = sortedEigenvalues hT (i.cast V.toLinearEquiv.finrank_eq) := by
  intro T' hT'
  have hchar : T'.charpoly = T.charpoly := by
    have hc := LinearEquiv.charpoly_conj V.toLinearEquiv T'
    have hconj : V.toLinearEquiv.conj T' = T := by
      ext x
      simp [LinearEquiv.conj_apply, T']
    rw [hconj] at hc
    exact hc.symm
  exact sortedEigenvalues_eq_of_charpoly_eq hT hT' V.toLinearEquiv.finrank_eq hchar i

/-- Negation reverses the sorted eigenvalues and negates them: `λ_i(-T) = -λ_{n-1-i}(T)`. -/
theorem sortedEigenvalues_neg {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (i : Fin (Module.finrank 𝕜 E)) :
    have hneg : (-T).IsSymmetric := by
      intro x y; simp [hT x y]
    sortedEigenvalues hneg i = -sortedEigenvalues hT i.rev := by
  intro hneg
  have hmono : Monotone (fun j : Fin (Module.finrank 𝕜 E) => -sortedEigenvalues hT j.rev) := by
    intro a b hab
    exact neg_le_neg (sortedEigenvalues_monotone hT (Fin.rev_le_rev.mpr hab))
  have hdiag : ∀ j : Fin (Module.finrank 𝕜 E),
      (-T) ((sortedEigenvectorBasis hT).reindex Fin.revPerm j) =
        ((-sortedEigenvalues hT j.rev : ℝ) : 𝕜) •
          (sortedEigenvectorBasis hT).reindex Fin.revPerm j := by
    intro j
    simp [apply_sortedEigenvectorBasis]
  exact congrFun
    (sortedEigenvalues_eq_of_orthonormalBasis hneg
      ((sortedEigenvectorBasis hT).reindex Fin.revPerm)
      (fun j => -sortedEigenvalues hT j.rev) hmono hdiag) i

/-- Nonnegative real scaling preserves eigenvalue order: `λ_i(c • T) = c * λ_i(T)`. -/
theorem sortedEigenvalues_smul_nonneg {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    {c : ℝ} (hc : 0 ≤ c) (i : Fin (Module.finrank 𝕜 E)) :
    have hcT : ((c : 𝕜) • T).IsSymmetric := hT.smul (RCLike.conj_ofReal c)
    sortedEigenvalues hcT i = c * sortedEigenvalues hT i := by
  intro hcT
  have hmono : Monotone (fun j : Fin (Module.finrank 𝕜 E) => c * sortedEigenvalues hT j) :=
    fun a b hab => mul_le_mul_of_nonneg_left (sortedEigenvalues_monotone hT hab) hc
  have hdiag : ∀ j : Fin (Module.finrank 𝕜 E),
      ((c : 𝕜) • T) (sortedEigenvectorBasis hT j) =
        ((c * sortedEigenvalues hT j : ℝ) : 𝕜) • sortedEigenvectorBasis hT j := by
    intro j
    simp [apply_sortedEigenvectorBasis, smul_smul]
  exact congrFun
    (sortedEigenvalues_eq_of_orthonormalBasis hcT (sortedEigenvectorBasis hT)
      (fun j => c * sortedEigenvalues hT j) hmono hdiag) i

/-- Nonpositive real scaling reverses eigenvalue order: `λ_i(c • T) = c * λ_{n-1-i}(T)`. -/
theorem sortedEigenvalues_smul_nonpos {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    {c : ℝ} (hc : c ≤ 0) (i : Fin (Module.finrank 𝕜 E)) :
    have hcT : ((c : 𝕜) • T).IsSymmetric := hT.smul (RCLike.conj_ofReal c)
    sortedEigenvalues hcT i = c * sortedEigenvalues hT i.rev := by
  intro hcT
  have hmono : Monotone (fun j : Fin (Module.finrank 𝕜 E) => c * sortedEigenvalues hT j.rev) :=
    fun a b hab =>
      mul_le_mul_of_nonpos_left (sortedEigenvalues_monotone hT (Fin.rev_le_rev.mpr hab)) hc
  have hdiag : ∀ j : Fin (Module.finrank 𝕜 E),
      ((c : 𝕜) • T) ((sortedEigenvectorBasis hT).reindex Fin.revPerm j) =
        ((c * sortedEigenvalues hT j.rev : ℝ) : 𝕜) •
          (sortedEigenvectorBasis hT).reindex Fin.revPerm j := by
    intro j
    simp [apply_sortedEigenvectorBasis, smul_smul]
  exact congrFun
    (sortedEigenvalues_eq_of_orthonormalBasis hcT
      ((sortedEigenvectorBasis hT).reindex Fin.revPerm)
      (fun j => c * sortedEigenvalues hT j.rev) hmono hdiag) i

/-- Shifting by a real multiple of the identity shifts every sorted eigenvalue by `c`. -/
theorem sortedEigenvalues_add_smul_id {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (c : ℝ)
    (i : Fin (Module.finrank 𝕜 E)) :
    have hTc : (T + (c : 𝕜) • (LinearMap.id : E →ₗ[𝕜] E)).IsSymmetric := by
      refine hT.add ?_
      intro x y
      simp [inner_smul_left, inner_smul_right]
    sortedEigenvalues hTc i = sortedEigenvalues hT i + c := by
  intro hTc
  have hmono : Monotone (fun j : Fin (Module.finrank 𝕜 E) => sortedEigenvalues hT j + c) := by
    intro a b hab
    exact add_le_add_left (sortedEigenvalues_monotone hT hab) c
  have hdiag : ∀ j : Fin (Module.finrank 𝕜 E),
      (T + (c : 𝕜) • (LinearMap.id : E →ₗ[𝕜] E)) (sortedEigenvectorBasis hT j) =
        ((sortedEigenvalues hT j + c : ℝ) : 𝕜) • sortedEigenvectorBasis hT j := by
    intro j
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      apply_sortedEigenvectorBasis, RCLike.ofReal_add, add_smul]
  exact congrFun
    (sortedEigenvalues_eq_of_orthonormalBasis hTc (sortedEigenvectorBasis hT)
      (fun j => sortedEigenvalues hT j + c) hmono hdiag) i

theorem sortedEigenvalues_zero (i : Fin (Module.finrank 𝕜 E)) :
    sortedEigenvalues (LinearMap.IsSymmetric.zero (𝕜 := 𝕜) (E := E)) i = 0 := by
  have h := sortedEigenvalues_smul_nonneg (LinearMap.IsSymmetric.zero (𝕜 := 𝕜) (E := E))
    (le_refl (0 : ℝ)) i
  simpa using h

/-- Spectral quadratic-form expansion in the sorted orthonormal eigenbasis:
`RCLike.re ⟪x, T x⟫_𝕜 = ∑ i, λ_i * ‖c_i‖ ^ 2`. -/
theorem re_inner_self_eq_sum_sortedEigenvalues {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (x : E) :
    RCLike.re ⟪x, T x⟫_𝕜 =
      ∑ i, sortedEigenvalues hT i * ‖(sortedEigenvectorBasis hT).repr x i‖ ^ 2 := by
  let b := sortedEigenvectorBasis hT
  have hinner :
      ⟪x, T x⟫_𝕜 = ∑ i, (sortedEigenvalues hT i : 𝕜) *
        (b.repr x i * starRingEnd 𝕜 (b.repr x i)) := by
    rw [← b.repr.inner_map_map x (T x), EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    change b.repr (T x) i * starRingEnd 𝕜 (b.repr x i) = _
    rw [sortedEigenvectorBasis_repr_apply hT x i, mul_assoc]
  rw [hinner, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconj : b.repr x i * starRingEnd 𝕜 (b.repr x i) = ((‖b.repr x i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.mul_conj]
    norm_cast
  rw [hconj, ← RCLike.ofReal_mul, RCLike.ofReal_re]

theorem rayleighQuotient_eq_re_inner_div (T : E →ₗ[𝕜] E) (x : E) :
    rayleighQuotient T x = RCLike.re ⟪T x, x⟫_𝕜 / ‖x‖ ^ 2 :=
  rfl

theorem rayleighQuotient_eq_re_inner_right_div (T : E →ₗ[𝕜] E) (x : E) :
    rayleighQuotient T x = RCLike.re ⟪x, T x⟫_𝕜 / ‖x‖ ^ 2 := by
  rw [rayleighQuotient_eq_re_inner_div, inner_re_symm]

theorem rayleighQuotient_eq_sum_sortedEigenvalues {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (x : E) :
    rayleighQuotient T x =
      (∑ i, sortedEigenvalues hT i * ‖(sortedEigenvectorBasis hT).repr x i‖ ^ 2) /
        (∑ i, ‖(sortedEigenvectorBasis hT).repr x i‖ ^ 2) := by
  rw [rayleighQuotient_eq_re_inner_right_div T, re_inner_self_eq_sum_sortedEigenvalues hT]
  congr 1
  have hnorm := (sortedEigenvectorBasis hT).sum_sq_norm_inner_right x
  simpa only [OrthonormalBasis.repr_apply_apply] using hnorm.symm

@[simp]
theorem rayleighQuotient_sortedEigenvectorBasis {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (i : Fin (Module.finrank 𝕜 E)) :
    rayleighQuotient T (sortedEigenvectorBasis hT i) = sortedEigenvalues hT i := by
  rw [rayleighQuotient_eq_re_inner_right_div T, apply_sortedEigenvectorBasis, inner_smul_right,
    inner_self_eq_norm_sq_to_K, (sortedEigenvectorBasis hT).orthonormal.1 i]
  simp

theorem rayleighQuotient_add (A B : E →ₗ[𝕜] E) (x : E) :
    rayleighQuotient (A + B) x = rayleighQuotient A x + rayleighQuotient B x := by
  simpa only [rayleighQuotient, map_add] using
    A.toContinuousLinearMap.rayleighQuotient_add B.toContinuousLinearMap (x := x)

theorem rayleighQuotient_smul_vec (T : E →ₗ[𝕜] E) (x : E) {c : 𝕜} (hc : c ≠ 0) :
    rayleighQuotient T (c • x) = rayleighQuotient T x :=
  T.toContinuousLinearMap.rayleigh_smul x hc

/-- On the span of the first `k + 1` sorted eigenvectors `{e_j | j ≤ k}`, every nonzero vector
has Rayleigh quotient at most `λ_k`. -/
theorem rayleighQuotient_le_of_mem_span_le {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) {x : E}
    (hx : x ∈ Submodule.span 𝕜 ((sortedEigenvectorBasis hT) '' {j | j ≤ k}))
    (hx0 : x ≠ 0) :
    rayleighQuotient T x ≤ sortedEigenvalues hT k := by
  let b := sortedEigenvectorBasis hT
  have hzero : ∀ j, k < j → b.repr x j = 0 := by
    intro j hj
    rw [b.repr_apply_apply]
    have horth : ∀ y ∈ Submodule.span 𝕜 (b '' {i | i ≤ k}), ⟪b j, y⟫_𝕜 = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, hi, rfl⟩
        exact b.orthonormal.2 (ne_of_gt (lt_of_le_of_lt hi hj))
      · simp
      · intro u v _ _ hu hv; simp [inner_add_right, hu, hv]
      · intro a u _ hu; simp [inner_smul_right, hu]
    exact horth x hx
  have hnorm_pos : 0 < ‖x‖ ^ 2 := by positivity
  rw [rayleighQuotient_eq_re_inner_right_div T, div_le_iff₀ hnorm_pos,
    re_inner_self_eq_sum_sortedEigenvalues hT]
  have hnorm : ‖x‖ ^ 2 = ∑ j, ‖b.repr x j‖ ^ 2 := by
    simpa only [OrthonormalBasis.repr_apply_apply] using (b.sum_sq_norm_inner_right x).symm
  rw [hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j ≤ k
  · exact mul_le_mul_of_nonneg_right (sortedEigenvalues_monotone hT hj) (sq_nonneg _)
  · have hkj : k < j := lt_of_not_ge hj
    have hz : (sortedEigenvectorBasis hT).repr x j = 0 := hzero j hkj
    simp [b, hz]

/-- On the span of the trailing sorted eigenvectors `{e_j | k ≤ j}`, every nonzero vector
has Rayleigh quotient at least `λ_k`. -/
theorem le_rayleighQuotient_of_mem_span_ge {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) {x : E}
    (hx : x ∈ Submodule.span 𝕜 ((sortedEigenvectorBasis hT) '' {j | k ≤ j}))
    (hx0 : x ≠ 0) :
    sortedEigenvalues hT k ≤ rayleighQuotient T x := by
  let b := sortedEigenvectorBasis hT
  have hzero : ∀ j, j < k → b.repr x j = 0 := by
    intro j hj
    rw [b.repr_apply_apply]
    have horth : ∀ y ∈ Submodule.span 𝕜 (b '' {i | k ≤ i}), ⟪b j, y⟫_𝕜 = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, hi, rfl⟩
        exact b.orthonormal.2 (ne_of_lt (lt_of_lt_of_le hj hi))
      · simp
      · intro u v _ _ hu hv; simp [inner_add_right, hu, hv]
      · intro a u _ hu; simp [inner_smul_right, hu]
    exact horth x hx
  have hnorm_pos : 0 < ‖x‖ ^ 2 := by positivity
  rw [rayleighQuotient_eq_re_inner_right_div T, le_div_iff₀ hnorm_pos,
    re_inner_self_eq_sum_sortedEigenvalues hT]
  have hnorm : ‖x‖ ^ 2 = ∑ j, ‖b.repr x j‖ ^ 2 := by
    simpa only [OrthonormalBasis.repr_apply_apply] using (b.sum_sq_norm_inner_right x).symm
  rw [hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : k ≤ j
  · exact mul_le_mul_of_nonneg_right (sortedEigenvalues_monotone hT hj) (sq_nonneg _)
  · have hjk : j < k := lt_of_not_ge hj
    have hz : (sortedEigenvectorBasis hT).repr x j = 0 := hzero j hjk
    simp [b, hz]

/-- The trace of a symmetric operator equals the sum of its sorted eigenvalues. -/
theorem trace_eq_sum_sortedEigenvalues {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) :
    LinearMap.trace 𝕜 E T = ∑ i, (sortedEigenvalues hT i : 𝕜) := by
  rw [hT.trace_eq_sum_eigenvalues (hn := rfl)]
  push_cast
  simp_rw [eigenvalues_eq_sortedEigenvalues_rev]
  exact Equiv.sum_comp Fin.revPerm fun i => (sortedEigenvalues hT i : 𝕜)

/-- Every sorted eigenvalue of a symmetric operator is bounded in absolute value by the operator
norm `‖T.toContinuousLinearMap‖`. -/
theorem abs_sortedEigenvalues_le_opNorm {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (i : Fin (Module.finrank 𝕜 E)) :
    |sortedEigenvalues hT i| ≤ ‖T.toContinuousLinearMap‖ := by
  rw [← rayleighQuotient_sortedEigenvectorBasis hT i]
  exact T.toContinuousLinearMap.rayleighQuotient_le_norm (sortedEigenvectorBasis hT i)

/-- Conversely, if every sorted eigenvalue satisfies `|λ_i| ≤ M` (`0 ≤ M`), then
`‖T.toContinuousLinearMap‖ ≤ M`. -/
theorem opNorm_le_of_abs_sortedEigenvalues_le {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ i, |sortedEigenvalues hT i| ≤ M) :
    ‖T.toContinuousLinearMap‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  let b := sortedEigenvectorBasis hT
  have hTx_sq : ‖T x‖ ^ 2 = ∑ i, (sortedEigenvalues hT i) ^ 2 * ‖b.repr x i‖ ^ 2 := by
    have hnorm := b.sum_sq_norm_inner_right (T x)
    rw [← hnorm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← b.repr_apply_apply, sortedEigenvectorBasis_repr_apply hT x i, norm_mul, mul_pow,
      RCLike.norm_ofReal, sq_abs]
  have hx_sq : ‖x‖ ^ 2 = ∑ i, ‖b.repr x i‖ ^ 2 := by
    simpa only [OrthonormalBasis.repr_apply_apply] using (b.sum_sq_norm_inner_right x).symm
  have hle_sq : ‖T x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [mul_pow, hTx_sq, hx_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : (sortedEigenvalues hT i) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound i) 2
    exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hle_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hM (norm_nonneg _))] at hsqrt

end Operator

section Matrix

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real eigenvalues of a Hermitian matrix `A : Matrix n n 𝕜`, sorted in **nondecreasing**
order `λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{|n|-1}` (Horn–Johnson Ch. 4 convention), defined by reversing Mathlib's
nonincreasing `hA.eigenvalues₀`. -/
noncomputable def matrixSortedEigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Fin (Fintype.card n) → ℝ :=
  fun i => hA.eigenvalues₀ i.rev

theorem matrixSortedEigenvalues_eq_eigenvalues₀_rev {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) :
    matrixSortedEigenvalues hA i = hA.eigenvalues₀ i.rev :=
  rfl

theorem matrixSortedEigenvalues_monotone {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Monotone (matrixSortedEigenvalues hA) := by
  intro i j hij
  exact hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Bridge between `matrixSortedEigenvalues hA` and `sortedEigenvalues` of the induced symmetric
operator `A.toEuclideanLin` on `EuclideanSpace 𝕜 n`. -/
theorem matrixSortedEigenvalues_eq_sortedEigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) :
    matrixSortedEigenvalues hA i =
      sortedEigenvalues (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
        (i.cast finrank_euclideanSpace.symm) := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [matrixSortedEigenvalues_eq_eigenvalues₀_rev]
  change hsym.eigenvalues finrank_euclideanSpace i.rev = _
  rw [eigenvalues_cast hsym finrank_euclideanSpace i.rev, sortedEigenvalues_eq_eigenvalues_rev]
  congr 1
  ext
  simp [Fin.val_rev, finrank_euclideanSpace]

theorem sortedEigenvalues_toEuclideanLin_eq {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
    sortedEigenvalues (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) i =
      matrixSortedEigenvalues hA (i.cast finrank_euclideanSpace) := by
  have h := matrixSortedEigenvalues_eq_sortedEigenvalues hA (i.cast finrank_euclideanSpace)
  simpa using h.symm

/-- For `x : EuclideanSpace 𝕜 n`, `rayleighQuotient A.toEuclideanLin x` equals the matrix
Rayleigh quotient `RCLike.re (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) / ‖x‖ ^ 2`. -/
theorem rayleighQuotient_toEuclideanLin_eq (A : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    rayleighQuotient A.toEuclideanLin x =
      RCLike.re (star (WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x)) / ‖x‖ ^ 2 := by
  rw [rayleighQuotient_eq_re_inner_div]
  have hinner : ⟪A.toEuclideanLin x, x⟫_𝕜 =
      WithLp.ofLp x ⬝ᵥ star (A *ᵥ WithLp.ofLp x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  rw [hinner]
  have hconj : RCLike.re (WithLp.ofLp x ⬝ᵥ star (A *ᵥ WithLp.ofLp x)) =
      RCLike.re (star (WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x)) := by
    rw [← RCLike.conj_re]
    congr 1
    simp only [dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [hconj]

theorem matrixSortedEigenvalues_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) :
    matrixSortedEigenvalues hA.neg i = -matrixSortedEigenvalues hA i.rev := by
  rw [matrixSortedEigenvalues_eq_sortedEigenvalues hA.neg,
    matrixSortedEigenvalues_eq_sortedEigenvalues hA]
  have hlin : (-A).toEuclideanLin = -A.toEuclideanLin := map_neg Matrix.toEuclideanLin A
  have h := sortedEigenvalues_neg (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (i.cast finrank_euclideanSpace.symm)
  have heq :
      sortedEigenvalues (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.neg)
          (i.cast finrank_euclideanSpace.symm) =
        sortedEigenvalues (by
          intro x y
          simp [(Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) x y] :
            (-A.toEuclideanLin).IsSymmetric) (i.cast finrank_euclideanSpace.symm) := by
    refine sortedEigenvalues_eq_of_charpoly_eq _ _ rfl ?_ _
    rw [hlin]
  rw [heq, h]
  congr 2
  ext
  simp [Fin.val_rev, finrank_euclideanSpace]

end Matrix

end TruthMines.Core.LinearAlgebra.HermitianVariational
