/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.LocalHamiltonian
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Rayleigh minimization in an invariant charge sector orthogonal to an eigenvector. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.Core.OperatorTheory.ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- A unit trial vector for a symmetric finite-dimensional operator has
some unit eigenvector of no larger energy. -/
theorem exists_unit_eigenvector_le_rayleigh (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric)
    (z : E) (hz : ‖z‖ = 1) :
    ∃ (e : ℝ) (x : E), ‖x‖ = 1 ∧ A x = (e : ℂ) • x ∧ e ≤ (inner ℂ z (A z)).re := by
  have := FiniteDimensional.proper_rclike ℂ E
  let T := hA.toSelfAdjoint
  have hzS : z ∈ Metric.sphere (0 : E) 1 := by simpa using hz
  obtain ⟨x, hxS, hxMin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    ⟨z, hzS⟩ T.val.reApplyInnerSelf_continuous.continuousOn
  have hx : ‖x‖ = 1 := by simpa using hxS
  have hx' : IsMinOn T.val.reApplyInnerSelf (Metric.sphere (0 : E) ‖x‖) x := by
    simpa only [hx] using hxMin
  have he := T.prop.eq_smul_self_of_isLocalExtrOn (Or.inl hx'.isLocalMinOn)
  have hE : T.val.rayleighQuotient x = T.val.reApplyInnerSelf x := by
    simp [ContinuousLinearMap.rayleighQuotient, hx]
  rw [hE] at he
  refine ⟨T.val.reApplyInnerSelf x, x, hx, he, ?_⟩
  have hm := hxMin hzS
  exact hm.trans_eq (congrArg Complex.re (hA z z))

variable {L : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The charge sector, intersected with a reference vector's orthogonal complement. -/
def chargePerp (q : σ → ℤ) (M : ℤ) (ψ : SpinSpace L σ) : Submodule ℂ (SpinSpace L σ) where
  carrier := {φ | InChargeSector q M φ ∧ inner ℂ ψ φ = 0}
  zero_mem' := by simp [InChargeSector]
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨?_, by simp [inner_add_right, hx', hy']⟩
    intro c hc
    change x c + y c = _
    rw [hx c hc, hy c hc, add_zero]
  smul_mem' := by
    rintro s x ⟨hx, hx'⟩
    refine ⟨?_, by simp [inner_smul_right, hx']⟩
    intro c hc
    change s * x c = _
    rw [hx c hc, mul_zero]

theorem matrix_isSymmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : H.toEuclideanLin.IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint]
  change H.toEuclideanLin.adjoint = H.toEuclideanLin
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]

theorem exists_sector_eigenvector_le_energy
    (q : σ → ℤ) (M : ℤ) (H : Matrix (Configuration L σ) (Configuration L σ) ℂ)
    (hH : H.IsHermitian)
    (hinv : ∀ z, InChargeSector q M z → InChargeSector q M (H.toEuclideanLin z))
    (ψ : SpinSpace L σ) (e₀ : ℝ) (hψ : H.toEuclideanLin ψ = (e₀ : ℂ) • ψ)
    (z : SpinSpace L σ) (hz : ‖z‖ = 1) (hsec : InChargeSector q M z)
    (horth : inner ℂ ψ z = 0) :
    ∃ (e : ℝ) (x : SpinSpace L σ), ‖x‖ = 1 ∧ InChargeSector q M x ∧
      inner ℂ ψ x = 0 ∧ H.toEuclideanLin x = (e : ℂ) • x ∧ e ≤ energy H z := by
  let U := chargePerp q M ψ
  let A := H.toEuclideanLin
  have hA := matrix_isSymmetric hH
  have hU : ∀ x ∈ U, A x ∈ U := by
    intro x hx
    change InChargeSector q M x ∧ inner ℂ ψ x = 0 at hx
    change InChargeSector q M (A x) ∧ inner ℂ ψ (A x) = 0
    exact ⟨hinv x hx.1, by rw [← hA ψ x, hψ, inner_smul_left, hx.2, mul_zero]⟩
  let AU : U →ₗ[ℂ] U := A.restrict hU
  have hAU : LinearMap.IsSymmetric (𝕜 := ℂ) (E := U) AU := by
    intro x y
    change inner ℂ (A x.val) y.val = inner ℂ x.val (A y.val)
    exact hA _ _
  let zu : U := ⟨z, hsec, horth⟩
  obtain ⟨e, x, hxN, hxA, he⟩ := exists_unit_eigenvector_le_rayleigh AU hAU zu hz
  have hx : InChargeSector q M (x : SpinSpace L σ) ∧ inner ℂ ψ (x : SpinSpace L σ) = 0 := x.prop
  exact ⟨e, x, hxN, hx.1, hx.2, congrArg Subtype.val hxA, he⟩

end TruthMines.Core.OperatorTheory.ManyBody
