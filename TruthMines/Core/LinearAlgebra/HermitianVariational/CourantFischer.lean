/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.HermitianVariational.SortedSpectrum

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Courant–Fischer–Weyl Min-Max and Max-Min Principles

This module proves the **Courant–Fischer–Weyl variational characterization** of all eigenvalues of
a symmetric linear operator `T : E →ₗ[𝕜] E` on a finite-dimensional inner product space over
`𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), together with its Hermitian matrix specialization
(R. A. Horn & C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge Univ. Press, 2012,
Theorem 4.2.6; R. Bhatia, *Matrix Analysis*, GTM 169, Springer, 1997, Corollary III.1.2).

Under the nondecreasing convention `λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}` (`sortedEigenvalues hT`), for every
`k : Fin (Module.finrank 𝕜 E)`:

* **Min-Max:**
  `λ_k(T) = min_{dim S = k + 1} max_{x ∈ S \ {0}} R(T, x)`
  (`courantFischer_minMax_isLeast`, `courantFischer_minMax`).
* **Max-Min:**
  `λ_k(T) = max_{dim S = n - k} min_{x ∈ S \ {0}} R(T, x)`
  (`courantFischer_maxMin_isGreatest`, `courantFischer_maxMin`).
* **Orthogonal-complement forms:**
  `λ_k(T) = max_{dim S = k} min_{x ∈ Sᗮ \ {0}} R(T, x)` and
  `λ_k(T) = min_{dim S = n - 1 - k} max_{x ∈ Sᗮ \ {0}} R(T, x)`
  (`courantFischer_maxMin_orthogonal`, `courantFischer_minMax_orthogonal`).
* **Hermitian matrix specializations:**
  `matrix_courantFischer_minMax_isLeast`, `matrix_courantFischer_minMax`,
  `matrix_courantFischer_maxMin_isGreatest`, `matrix_courantFischer_maxMin`.
-/

set_option autoImplicit false

open scoped InnerProductSpace Matrix

@[expose] public section

namespace TruthMines.Core.LinearAlgebra.HermitianVariational

section Operator

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- Grassmann dimension intersection lemma: if `finrank E < finrank S + finrank U`, then
`S ⊓ U` contains a nonzero vector. -/
theorem exists_nonzero_mem_inf_of_finrank_lt {S U : Submodule 𝕜 E}
    (h : Module.finrank 𝕜 E < Module.finrank 𝕜 S + Module.finrank 𝕜 U) :
    ∃ x ∈ S ⊓ U, x ≠ 0 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq S U
  have hsup : Module.finrank 𝕜 (S ⊔ U : Submodule 𝕜 E) ≤ Module.finrank 𝕜 E :=
    Submodule.finrank_le _
  have hpos : 0 < Module.finrank 𝕜 (S ⊓ U : Submodule 𝕜 E) := by omega
  have hne : (S ⊓ U : Submodule 𝕜 E) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

/-- Dimension of the prefix eigenvector span `span {e_j | j ≤ k}` is `k + 1`. -/
theorem finrank_span_sortedEigenvectorBasis_le {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) :
    Module.finrank 𝕜 (Submodule.span 𝕜 ((sortedEigenvectorBasis hT) '' {j | j ≤ k})) =
      k.val + 1 := by
  let b := sortedEigenvectorBasis hT
  let f : {j : Fin (Module.finrank 𝕜 E) // j ≤ k} → E := fun j => b j.val
  have hrange : Set.range f = b '' {j | j ≤ k} := by
    ext x
    simp [f]
  have hli : LinearIndependent 𝕜 f :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [← hrange, finrank_span_eq_card hli]
  have e : Fin (k.val + 1) ≃ {j : Fin (Module.finrank 𝕜 E) // j ≤ k} :=
    { toFun := fun i => ⟨⟨i.val, by omega⟩, Fin.le_def.mpr (by dsimp; omega)⟩
      invFun := fun j => ⟨j.val.val, by have := Fin.le_def.mp j.prop; omega⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun j => by ext; rfl }
  simpa using (Fintype.card_congr e).symm

/-- Dimension of the suffix eigenvector span `span {e_j | k ≤ j}` is `finrank E - k`. -/
theorem finrank_span_sortedEigenvectorBasis_ge {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) :
    Module.finrank 𝕜 (Submodule.span 𝕜 ((sortedEigenvectorBasis hT) '' {j | k ≤ j})) =
      Module.finrank 𝕜 E - k.val := by
  let b := sortedEigenvectorBasis hT
  let f : {j : Fin (Module.finrank 𝕜 E) // k ≤ j} → E := fun j => b j.val
  have hrange : Set.range f = b '' {j | k ≤ j} := by
    ext x
    simp [f]
  have hli : LinearIndependent 𝕜 f :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [← hrange, finrank_span_eq_card hli]
  have e : Fin (Module.finrank 𝕜 E - k.val) ≃ {j : Fin (Module.finrank 𝕜 E) // k ≤ j} :=
    { toFun := fun i => ⟨⟨k.val + i.val, by omega⟩, Fin.le_def.mpr (by dsimp; omega)⟩
      invFun := fun j => ⟨j.val.val - k.val, by have := Fin.le_def.mp j.prop; omega⟩
      left_inv := fun i => by ext; dsimp; omega
      right_inv := fun j => by ext; dsimp; have := Fin.le_def.mp j.prop; omega }
  simpa using (Fintype.card_congr e).symm

/-- Every subspace of dimension at least `k + 1` contains a nonzero vector with Rayleigh quotient
at least `λ_k(T)`. -/
theorem exists_nonzero_le_rayleighQuotient_of_finrank {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) {S : Submodule 𝕜 E}
    (hS : k.val + 1 ≤ Module.finrank 𝕜 S) :
    ∃ x ∈ S, x ≠ 0 ∧ sortedEigenvalues hT k ≤ rayleighQuotient T x := by
  let U := Submodule.span 𝕜 ((sortedEigenvectorBasis hT) '' {j | k ≤ j})
  have hU : Module.finrank 𝕜 U = Module.finrank 𝕜 E - k.val :=
    finrank_span_sortedEigenvectorBasis_ge hT k
  have hlt : Module.finrank 𝕜 E < Module.finrank 𝕜 S + Module.finrank 𝕜 U := by
    have hk := k.isLt
    omega
  obtain ⟨x, hx, hx0⟩ := exists_nonzero_mem_inf_of_finrank_lt hlt
  exact ⟨x, hx.1, hx0, le_rayleighQuotient_of_mem_span_ge hT k hx.2 hx0⟩

/-- There exists a subspace of dimension `k + 1` on which every nonzero vector has Rayleigh
quotient at most `λ_k(T)`. -/
theorem exists_submodule_rayleighQuotient_le {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) :
    ∃ S : Submodule 𝕜 E, Module.finrank 𝕜 S = k.val + 1 ∧
      ∀ x ∈ S, x ≠ 0 → rayleighQuotient T x ≤ sortedEigenvalues hT k :=
  ⟨Submodule.span 𝕜 ((sortedEigenvectorBasis hT) '' {j | j ≤ k}),
    finrank_span_sortedEigenvectorBasis_le hT k,
    fun _ hx hx0 => rayleighQuotient_le_of_mem_span_le hT k hx hx0⟩

/-- Every subspace of dimension at least `finrank E - k` contains a nonzero vector with Rayleigh
quotient at most `λ_k(T)`. -/
theorem exists_nonzero_rayleighQuotient_le_of_finrank {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) {S : Submodule 𝕜 E}
    (hS : Module.finrank 𝕜 E - k.val ≤ Module.finrank 𝕜 S) :
    ∃ x ∈ S, x ≠ 0 ∧ rayleighQuotient T x ≤ sortedEigenvalues hT k := by
  let U := Submodule.span 𝕜 ((sortedEigenvectorBasis hT) '' {j | j ≤ k})
  have hU : Module.finrank 𝕜 U = k.val + 1 := finrank_span_sortedEigenvectorBasis_le hT k
  have hlt : Module.finrank 𝕜 E < Module.finrank 𝕜 S + Module.finrank 𝕜 U := by
    have hk := k.isLt
    omega
  obtain ⟨x, hx, hx0⟩ := exists_nonzero_mem_inf_of_finrank_lt hlt
  exact ⟨x, hx.1, hx0, rayleighQuotient_le_of_mem_span_le hT k hx.2 hx0⟩

/-- There exists a subspace of dimension `finrank E - k` on which every nonzero vector has Rayleigh
quotient at least `λ_k(T)`. -/
theorem exists_submodule_le_rayleighQuotient {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) :
    ∃ S : Submodule 𝕜 E, Module.finrank 𝕜 S = Module.finrank 𝕜 E - k.val ∧
      ∀ x ∈ S, x ≠ 0 → sortedEigenvalues hT k ≤ rayleighQuotient T x :=
  ⟨Submodule.span 𝕜 ((sortedEigenvectorBasis hT) '' {j | k ≤ j}),
    finrank_span_sortedEigenvectorBasis_ge hT k,
    fun _ hx hx0 => le_rayleighQuotient_of_mem_span_ge hT k hx hx0⟩

/-- The set of Rayleigh quotients of `T` on nonzero vectors of a subspace `S`. -/
def subspaceRayleighSet (T : E →ₗ[𝕜] E) (S : Submodule 𝕜 E) : Set ℝ :=
  { r : ℝ | ∃ x ∈ S, x ≠ 0 ∧ r = rayleighQuotient T x }

/-- The supremum of Rayleigh quotients of `T` on nonzero vectors of `S`. -/
noncomputable def subspaceRayleighSup (T : E →ₗ[𝕜] E) (S : Submodule 𝕜 E) : ℝ :=
  sSup (subspaceRayleighSet T S)

/-- The infimum of Rayleigh quotients of `T` on nonzero vectors of `S`. -/
noncomputable def subspaceRayleighInf (T : E →ₗ[𝕜] E) (S : Submodule 𝕜 E) : ℝ :=
  sInf (subspaceRayleighSet T S)

theorem bddAbove_subspaceRayleighSet (T : E →ₗ[𝕜] E) (S : Submodule 𝕜 E) :
    BddAbove (subspaceRayleighSet T S) := by
  refine ⟨‖T.toContinuousLinearMap‖, ?_⟩
  rintro r ⟨x, -, -, rfl⟩
  exact le_trans (le_abs_self _) (T.toContinuousLinearMap.rayleighQuotient_le_norm x)

theorem bddBelow_subspaceRayleighSet (T : E →ₗ[𝕜] E) (S : Submodule 𝕜 E) :
    BddBelow (subspaceRayleighSet T S) := by
  refine ⟨-‖T.toContinuousLinearMap‖, ?_⟩
  rintro r ⟨x, -, -, rfl⟩
  exact (abs_le.mp (T.toContinuousLinearMap.rayleighQuotient_le_norm x)).1

theorem nonempty_subspaceRayleighSet_of_pos_finrank (T : E →ₗ[𝕜] E) {S : Submodule 𝕜 E}
    (hS : 0 < Module.finrank 𝕜 S) :
    (subspaceRayleighSet T S).Nonempty := by
  have hne : S ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hS
    exact lt_irrefl 0 hS
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨rayleighQuotient T x, x, hx, hx0, rfl⟩

/-- The set of Rayleigh quotients on `S \ {0}` equals the set of quadratic-form values
`RCLike.re ⟪T u, u⟫_𝕜` on unit vectors `u ∈ S` (`‖u‖ = 1`). -/
theorem subspaceRayleighSet_eq_unitSphere (T : E →ₗ[𝕜] E) (S : Submodule 𝕜 E) :
    subspaceRayleighSet T S =
      { r : ℝ | ∃ u ∈ S, ‖u‖ = 1 ∧ r = RCLike.re ⟪T u, u⟫_𝕜 } := by
  ext r
  constructor
  · rintro ⟨x, hx, hx0, rfl⟩
    let c : 𝕜 := ((‖x‖⁻¹ : ℝ) : 𝕜)
    have hc : c ≠ 0 := by
      simp [c, hx0]
    refine ⟨c • x, S.smul_mem c hx, ?_, ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    · rw [← rayleighQuotient_smul_vec T x hc, rayleighQuotient_eq_re_inner_div]
      have hnorm : ‖c • x‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      simp [hnorm]
  · rintro ⟨u, hu, hu1, rfl⟩
    have hu0 : u ≠ 0 := by
      intro h
      simp [h] at hu1
    refine ⟨u, hu, hu0, ?_⟩
    rw [rayleighQuotient_eq_re_inner_div, hu1]
    simp

/-- **Courant–Fischer–Weyl Min-Max Theorem** (`IsLeast` form, Horn–Johnson Theorem 4.2.6):
`λ_k(T)` is the minimum over all `(k + 1)`-dimensional subspaces `S` of
`sup_{x ∈ S \ {0}} R(T, x)`. -/
theorem courantFischer_minMax_isLeast {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) :
    IsLeast
      { r : ℝ | ∃ S : Submodule 𝕜 E, Module.finrank 𝕜 S = k.val + 1 ∧
        r = subspaceRayleighSup T S }
      (sortedEigenvalues hT k) := by
  constructor
  · let S₀ := Submodule.span 𝕜 ((sortedEigenvectorBasis hT) '' {j | j ≤ k})
    refine ⟨S₀, finrank_span_sortedEigenvectorBasis_le hT k, ?_⟩
    apply le_antisymm
    · have hmem : sortedEigenvalues hT k ∈ subspaceRayleighSet T S₀ := by
        refine ⟨sortedEigenvectorBasis hT k, ?_,
          (sortedEigenvectorBasis hT).toBasis.ne_zero k,
          (rayleighQuotient_sortedEigenvectorBasis hT k).symm⟩
        exact Submodule.subset_span ⟨k, Set.mem_ofPred.mpr le_rfl, rfl⟩
      exact le_csSup (bddAbove_subspaceRayleighSet T S₀) hmem
    · refine csSup_le (nonempty_subspaceRayleighSet_of_pos_finrank T
        (by rw [finrank_span_sortedEigenvectorBasis_le hT k]; omega)) ?_
      rintro r ⟨x, hx, hx0, rfl⟩
      exact rayleighQuotient_le_of_mem_span_le hT k hx hx0
  · rintro r ⟨S, hS, rfl⟩
    obtain ⟨x, hx, hx0, hle⟩ := exists_nonzero_le_rayleighQuotient_of_finrank hT k hS.ge
    exact le_trans hle (le_csSup (bddAbove_subspaceRayleighSet T S) ⟨x, hx, hx0, rfl⟩)

/-- **Courant–Fischer–Weyl Min-Max Theorem** (`sInf` equation, Horn–Johnson Theorem 4.2.6). -/
theorem courantFischer_minMax {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) :
    sortedEigenvalues hT k =
      sInf { r : ℝ | ∃ S : Submodule 𝕜 E, Module.finrank 𝕜 S = k.val + 1 ∧
        r = subspaceRayleighSup T S } :=
  (courantFischer_minMax_isLeast hT k).csInf_eq.symm

/-- **Courant–Fischer–Weyl Max-Min Theorem** (`IsGreatest` form, Horn–Johnson Theorem 4.2.6):
`λ_k(T)` is the maximum over all `(n - k)`-dimensional subspaces `S` of
`inf_{x ∈ S \ {0}} R(T, x)`. -/
theorem courantFischer_maxMin_isGreatest {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) :
    IsGreatest
      { r : ℝ | ∃ S : Submodule 𝕜 E, Module.finrank 𝕜 S = Module.finrank 𝕜 E - k.val ∧
        r = subspaceRayleighInf T S }
      (sortedEigenvalues hT k) := by
  constructor
  · let S₀ := Submodule.span 𝕜 ((sortedEigenvectorBasis hT) '' {j | k ≤ j})
    refine ⟨S₀, finrank_span_sortedEigenvectorBasis_ge hT k, ?_⟩
    apply le_antisymm
    · refine le_csInf (nonempty_subspaceRayleighSet_of_pos_finrank T
        (by rw [finrank_span_sortedEigenvectorBasis_ge hT k]; have := k.isLt; omega)) ?_
      rintro r ⟨x, hx, hx0, rfl⟩
      exact le_rayleighQuotient_of_mem_span_ge hT k hx hx0
    · have hmem : sortedEigenvalues hT k ∈ subspaceRayleighSet T S₀ := by
        refine ⟨sortedEigenvectorBasis hT k, ?_,
          (sortedEigenvectorBasis hT).toBasis.ne_zero k,
          (rayleighQuotient_sortedEigenvectorBasis hT k).symm⟩
        exact Submodule.subset_span ⟨k, Set.mem_ofPred.mpr le_rfl, rfl⟩
      exact csInf_le (bddBelow_subspaceRayleighSet T S₀) hmem
  · rintro r ⟨S, hS, rfl⟩
    obtain ⟨x, hx, hx0, hle⟩ := exists_nonzero_rayleighQuotient_le_of_finrank hT k hS.ge
    exact le_trans (csInf_le (bddBelow_subspaceRayleighSet T S) ⟨x, hx, hx0, rfl⟩) hle

/-- **Courant–Fischer–Weyl Max-Min Theorem** (`sSup` equation, Horn–Johnson Theorem 4.2.6). -/
theorem courantFischer_maxMin {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) :
    sortedEigenvalues hT k =
      sSup { r : ℝ | ∃ S : Submodule 𝕜 E, Module.finrank 𝕜 S = Module.finrank 𝕜 E - k.val ∧
        r = subspaceRayleighInf T S } :=
  (courantFischer_maxMin_isGreatest hT k).csSup_eq.symm

/-- **Courant–Fischer–Weyl Max-Min Theorem (orthogonal-complement form)**:
`λ_k(T) = max_{dim S = k} inf_{x ∈ Sᗮ \ {0}} R(T, x)`. -/
theorem courantFischer_maxMin_orthogonal {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) :
    sortedEigenvalues hT k =
      sSup { r : ℝ | ∃ S : Submodule 𝕜 E, Module.finrank 𝕜 S = k.val ∧
        r = subspaceRayleighInf T Sᗮ } := by
  have hset :
      { r : ℝ | ∃ S : Submodule 𝕜 E, Module.finrank 𝕜 S = k.val ∧
          r = subspaceRayleighInf T Sᗮ } =
        { r : ℝ | ∃ U : Submodule 𝕜 E, Module.finrank 𝕜 U = Module.finrank 𝕜 E - k.val ∧
          r = subspaceRayleighInf T U } := by
    ext r
    constructor
    · rintro ⟨S, hS, rfl⟩
      have horth := Submodule.finrank_add_finrank_orthogonal S
      exact ⟨Sᗮ, by omega, rfl⟩
    · rintro ⟨U, hU, rfl⟩
      have horth := Submodule.finrank_add_finrank_orthogonal U
      refine ⟨Uᗮ, by have := k.isLt; omega, ?_⟩
      rw [Submodule.orthogonal_orthogonal]
  rw [hset]
  exact courantFischer_maxMin hT k

/-- **Courant–Fischer–Weyl Min-Max Theorem (orthogonal-complement form)**:
`λ_k(T) = min_{dim S = n - 1 - k} sup_{x ∈ Sᗮ \ {0}} R(T, x)`. -/
theorem courantFischer_minMax_orthogonal {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) :
    sortedEigenvalues hT k =
      sInf { r : ℝ | ∃ S : Submodule 𝕜 E,
        Module.finrank 𝕜 S = Module.finrank 𝕜 E - 1 - k.val ∧
        r = subspaceRayleighSup T Sᗮ } := by
  have hset :
      { r : ℝ | ∃ S : Submodule 𝕜 E,
          Module.finrank 𝕜 S = Module.finrank 𝕜 E - 1 - k.val ∧
          r = subspaceRayleighSup T Sᗮ } =
        { r : ℝ | ∃ U : Submodule 𝕜 E, Module.finrank 𝕜 U = k.val + 1 ∧
          r = subspaceRayleighSup T U } := by
    ext r
    constructor
    · rintro ⟨S, hS, rfl⟩
      have horth := Submodule.finrank_add_finrank_orthogonal S
      have hk := k.isLt
      exact ⟨Sᗮ, by omega, rfl⟩
    · rintro ⟨U, hU, rfl⟩
      have horth := Submodule.finrank_add_finrank_orthogonal U
      have hk := k.isLt
      refine ⟨Uᗮ, by omega, ?_⟩
      rw [Submodule.orthogonal_orthogonal]
  rw [hset]
  exact courantFischer_minMax hT k

end Operator

section Matrix

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Courant–Fischer–Weyl Min-Max Theorem for Hermitian matrices** (`IsLeast` form,
Horn–Johnson Theorem 4.2.6). -/
theorem matrix_courantFischer_minMax_isLeast {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) :
    IsLeast
      { r : ℝ | ∃ S : Submodule 𝕜 (EuclideanSpace 𝕜 n), Module.finrank 𝕜 S = k.val + 1 ∧
        r = subspaceRayleighSup A.toEuclideanLin S }
      (matrixSortedEigenvalues hA k) := by
  rw [matrixSortedEigenvalues_eq_sortedEigenvalues hA k]
  exact courantFischer_minMax_isLeast (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (k.cast finrank_euclideanSpace.symm)

/-- **Courant–Fischer–Weyl Min-Max Theorem for Hermitian matrices** (`sInf` equation). -/
theorem matrix_courantFischer_minMax {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) :
    matrixSortedEigenvalues hA k =
      sInf { r : ℝ | ∃ S : Submodule 𝕜 (EuclideanSpace 𝕜 n), Module.finrank 𝕜 S = k.val + 1 ∧
        r = subspaceRayleighSup A.toEuclideanLin S } :=
  (matrix_courantFischer_minMax_isLeast hA k).csInf_eq.symm

/-- **Courant–Fischer–Weyl Max-Min Theorem for Hermitian matrices** (`IsGreatest` form,
Horn–Johnson Theorem 4.2.6). -/
theorem matrix_courantFischer_maxMin_isGreatest {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) :
    IsGreatest
      { r : ℝ | ∃ S : Submodule 𝕜 (EuclideanSpace 𝕜 n),
        Module.finrank 𝕜 S = Fintype.card n - k.val ∧
        r = subspaceRayleighInf A.toEuclideanLin S }
      (matrixSortedEigenvalues hA k) := by
  rw [matrixSortedEigenvalues_eq_sortedEigenvalues hA k]
  simpa only [finrank_euclideanSpace, Fin.val_cast] using
    courantFischer_maxMin_isGreatest (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
      (k.cast finrank_euclideanSpace.symm)

/-- **Courant–Fischer–Weyl Max-Min Theorem for Hermitian matrices** (`sSup` equation). -/
theorem matrix_courantFischer_maxMin {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) :
    matrixSortedEigenvalues hA k =
      sSup { r : ℝ | ∃ S : Submodule 𝕜 (EuclideanSpace 𝕜 n),
        Module.finrank 𝕜 S = Fintype.card n - k.val ∧
        r = subspaceRayleighInf A.toEuclideanLin S } :=
  (matrix_courantFischer_maxMin_isGreatest hA k).csSup_eq.symm

end Matrix

end TruthMines.Core.LinearAlgebra.HermitianVariational
