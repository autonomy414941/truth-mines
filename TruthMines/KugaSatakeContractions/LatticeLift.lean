module

public import TruthMines.KugaSatakeContractions.TorusHom

/-!
# Realizing weight-one maps on the quotient tori

A rational linear map commuting with the complex structures induces an
analytic group homomorphism on the chosen complex tori after multiplying by
a nonzero integer. Its induced rational action is exactly that multiple.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace Tori

open TruthMines.Core.Geometry.Hodge
open scoped TensorProduct Manifold ContDiff

variable {H : Type*} [AddCommGroup H] [Module ℚ H]
  {K : Type*} [AddCommGroup K] [Module ℚ K]

variable {J : Module.End ℝ (RealSpace H)} {J' : Module.End ℝ (RealSpace K)}

namespace Model

variable (M : Model J) (N : Model J')

theorem complex_lift (L : H →ₗ[ℚ] K) (h : ∀ z, L.baseChange ℝ (J z) = J' (L.baseChange ℝ z)) :
    ∃ A : Coordinates M.n →L[ℂ] Coordinates N.n, ∀ v, A (M.mark v) = N.mark (L v) := by
  let R := N.chart.toLinearMap.comp ((L.baseChange ℝ).comp M.chart.symm.toLinearMap)
  have hr (v : RealSpace H) : R (M.chart v) = N.chart (L.baseChange ℝ v) := by
    change N.chart (L.baseChange ℝ (M.chart.symm (M.chart v))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hi (x : Coordinates M.n) : R (Complex.I • x) = Complex.I • R x := by
    obtain ⟨v, rfl⟩ := M.chart.surjective x
    rw [← M.complex, hr, h, N.complex, hr]
  let B : Coordinates M.n →ₗ[ℂ] Coordinates N.n := {
    toFun := R
    map_add' := map_add R
    map_smul' := by
      intro a x
      change R (a • x) = a • R x
      rw [← Complex.re_add_im a, add_smul, mul_smul, add_smul, mul_smul,
        Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul,
        map_add, map_smul, map_smul, hi] }
  refine ⟨B.toContinuousLinearMap, fun v => ?_⟩
  change R (M.chart (1 ⊗ₜ[ℚ] v)) = N.chart (1 ⊗ₜ[ℚ] L v)
  rw [hr, LinearMap.baseChange_tmul]

theorem descends (A : Coordinates M.n →L[ℂ] Coordinates N.n)
    (ha : ∀ x ∈ M.lattice, A x ∈ N.lattice) :
    ∃ f : M.Hom N, f.lift = A := by
  let p := QuotientAddGroup.mk' N.lattice.toAddSubgroup
  let g := p.comp A.toAddMonoidHom
  have hg : M.lattice.toAddSubgroup ≤ g.ker :=
    fun x hx => (QuotientAddGroup.eq_zero_iff _).2 (ha x hx)
  let F := QuotientAddGroup.lift M.lattice.toAddSubgroup g hg
  let f : M.Hom N := ⟨F, torus_contMDiff_of_lift M.lattice N.lattice F A (fun _ => rfl)⟩
  refine ⟨f, f.lift_exists.unique f.lift_exists.exists.choose_spec ⟨ha, fun x => ?_⟩⟩
  rw [map_zero, zero_add]
  rfl

theorem realize_uniform (L : H →ₗ[ℚ] K)
    (h : ∀ z, L.baseChange ℝ (J z) = J' (L.baseChange ℝ z)) :
    ∃ f : M.Hom N, f.action = multiplier M.basis N.basis L • L := by
  obtain ⟨A, ha⟩ := M.complex_lift N L h
  let n := multiplier M.basis N.basis L
  have hl (x : Coordinates M.n) (hx : x ∈ M.lattice) : (n • A) x ∈ N.lattice := by
    unfold lattice at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [M.basis_mark, smul_apply, ha]
      exact M.clear N L i
    | zero => rw [map_zero]; exact N.lattice.zero_mem
    | add _ _ _ _ ix iy => rw [map_add]; exact N.lattice.add_mem ix iy
    | smul a _ _ ix => rw [map_zsmul]; exact N.lattice.smul_mem a ix
  obtain ⟨f, hf⟩ := M.descends N (n • A) hl
  refine ⟨f, LinearMap.ext fun v => N.mark_injective ?_⟩
  rw [f.action_mark, hf, smul_apply, ha,
    LinearMap.smul_apply, map_nsmul]

theorem realize_multiple (L : H →ₗ[ℚ] K)
    (h : ∀ z, L.baseChange ℝ (J z) = J' (L.baseChange ℝ z)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ f : M.Hom N, f.action = n • L :=
  ⟨_, multiplier_ne _ _ _, M.realize_uniform N L h⟩

end Model

end Tori

end TruthMines.KugaSatakeContractions
