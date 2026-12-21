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
  have hz₀ : z ≠ 0 := by
    intro he
    simp [he] at hz
  have : Nontrivial E := ⟨⟨z, 0, hz₀⟩⟩
  have := FiniteDimensional.proper_rclike ℂ E
  let T := hA.toSelfAdjoint
  let f : {x : E // x ≠ 0} → ℝ :=
    fun x => RCLike.re (inner ℂ (A x.val) x.val) / ‖x.val‖ ^ 2
  let e : ℝ := ⨅ x, f x
  have he : Module.End.HasEigenvalue A (e : ℂ) := hA.hasEigenvalue_iInf_of_finiteDimensional
  have hvExists : ∃ v ∈ Module.End.eigenspace A (e : ℂ), v ≠ 0 := by
    by_contra! hvNone
    exact he (bot_unique (fun v hv => by
      simpa only [hvNone v hv] using (⊥ : Submodule ℂ E).zero_mem))
  obtain ⟨v, hv, hv₀⟩ := hvExists
  have hvA := Module.End.mem_eigenspace_iff.mp hv
  let c : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ)
  have hc : ‖c‖ = ‖v‖⁻¹ := by simp [c, Complex.norm_real]
  have hxN : ‖c • v‖ = 1 := by
    rw [norm_smul, hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hxA : A (c • v) = (e : ℂ) • (c • v) := by
    rw [map_smul, hvA, smul_comm c (e : ℂ)]
  have hf : BddBelow (Set.range f) := by
    refine ⟨-‖T.val‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (T.val.rayleighQuotient_le_norm x)).1
  have hel : e ≤ f ⟨z, hz₀⟩ := ciInf_le hf _
  change e ≤ T.val.reApplyInnerSelf z / ‖z‖ ^ 2 at hel
  rw [hz, one_pow, div_one] at hel
  exact ⟨e, c • v, hxN, hxA, hel.trans_eq (congrArg Complex.re (hA z z))⟩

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
  have hA : LinearMap.IsSymmetric (𝕜 := ℂ) (E := SpinSpace L σ) A := by
    rw [LinearMap.isSymmetric_iff_isSelfAdjoint]
    change H.toEuclideanLin.adjoint = H.toEuclideanLin
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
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
