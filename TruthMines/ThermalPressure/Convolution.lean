module

public import TruthMines.ThermalPressure.Link

/-!
# Composition, adjoint and gauge compatibility of central convolutions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

theorem convolve_turn (e f : Edge L) {q : LinkFn} (hq : Central q) (x : Spin) (v : All L) :
    turn f x (convolve e q v) = convolve e q (turn f x v) := by
  rw [convolve_apply, ← (turn f x).integral_comp_comm (turn_integrable e q v), convolve_apply]
  by_cases h : f = e
  · subst f
    conv_rhs => rw [← integral_conjugate x (fun y => q y • turn e y (turn e x v))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [map_smul, hq x y, turn_mul, inv_mul_cancel_right]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [map_smul, turn_pair h]

theorem linkOp_commute (e f : Edge L) {q d : LinkFn} (hq : Central q) (hd : Central d) :
    Commute (linkOp e hq) (linkOp f hd) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  change convolve e q (convolve f d v.1) = convolve f d (convolve e q v.1)
  rw [convolve_apply f, ← (convolve e q).integral_comp_comm (turn_integrable f d v.1),
    convolve_apply f]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [map_smul, convolve_turn e f hq]

def flipLink (q : LinkFn) : LinkFn :=
  ⟨fun x => conj (q x⁻¹), Complex.continuous_conj.comp (q.continuous.comp continuous_inv)⟩

theorem Central.flip {q : LinkFn} (hq : Central q) : Central (flipLink q) := by
  intro g x
  simp only [flipLink, ContinuousMap.coe_mk, mul_inv_rev, inv_inv, ← mul_assoc, hq g x⁻¹]

theorem linkOp_star (e : Edge L) {q : LinkFn} (hq : Central q) :
    star (linkOp e hq) = linkOp e hq.flip := by
  apply ContinuousLinearMap.ext
  intro v
  refine ext_inner_right ℂ fun w => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  change ⟪v.1, convolve e q w.1⟫_ℂ = ⟪convolve e (flipLink q) v.1, w.1⟫_ℂ
  rw [← inner_conj_symm (convolve e (flipLink q) v.1) w.1, convolve_apply, convolve_apply,
    ← integral_inner (turn_integrable e q w.1), ← integral_inner (turn_integrable e _ v.1),
    ← integral_conj]
  conv_rhs => rw [← integral_inv_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [flipLink, ContinuousMap.coe_mk, inv_inv, inner_smul_right, map_mul,
    starRingEnd_self_apply, inner_conj_symm, turn_inner e x v.1]

theorem linkOp_smooth (e : Edge L) (β : ℝ) {q : LinkFn} (hq : Central q) :
    linkOp e (stepK_central β) * linkOp e hq = linkOp e (hq.smooth β) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  change convolve e (stepK β) (convolve e q v.1) = convolve e (smooth β q) v.1
  have h1 : convolve e (stepK β) (convolve e q v.1) =
      ∫ x, ∫ y, (stepK β x * q y) • turn e (x*y) v.1 ∂linkHaar ∂linkHaar := by
    rw [convolve_apply, convolve_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← (turn e x).integral_comp_comm (turn_integrable e q v.1), ← integral_smul]
    simp only [map_smul, smul_smul, turn_mul]
  have h2 : convolve e (smooth β q) v.1 =
      ∫ z, ∫ y, (stepK β (z*y⁻¹) * q y) • turn e z v.1 ∂linkHaar ∂linkHaar := by
    rw [convolve_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [smooth_apply, integral_smul_const]
  have hi : Continuous (Function.uncurry (fun x y =>
      (stepK β x * q y) • turn e (x*y) v.1)) :=
    (((stepK β).continuous.comp continuous_fst).mul (q.continuous.comp continuous_snd)).smul
      ((turn_continuous e v.1).comp (continuous_fst.mul continuous_snd))
  have hj : Continuous (Function.uncurry (fun z y =>
      (stepK β (z*y⁻¹) * q y) • turn e z v.1)) :=
    (((stepK β).continuous.comp (continuous_fst.mul continuous_snd.inv)).mul
      (q.continuous.comp continuous_snd)).smul ((turn_continuous e v.1).comp continuous_fst)
  rw [h1, h2, integral_integral_swap (compact_int hi), integral_integral_swap (compact_int hj)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  conv_rhs => rw [← integral_mul_right_eq_self (fun z =>
    (stepK β (z*y⁻¹) * q y) • turn e z v.1) y]
  simp only [mul_inv_cancel_right]

end TruthMines.ThermalPressure
