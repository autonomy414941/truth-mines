module

public import TruthMines.ThermalPressure.Concentrate
public import TruthMines.ThermalPressure.Variance

/-!
# Local oscillation on the time cylinder
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- Lower bound after paying for the change of one link in the two
positive factors touching the selected slice. -/
def fluctuation (β : ℝ) : ℝ := spread * Real.exp (-(4 * rate β))

theorem fluctuation_pos (β : ℝ) : 0 < fluctuation β :=
  mul_pos spread_pos (Real.exp_pos _)

theorem weight_move {β : ℝ} (hβ : 0 ≤ β) {v : State L} {g : C(Slice L, ℝ)}
    (hg : Regular β v g) (e : Edge L) (x : Spin) (U V : Slice L) :
    Real.exp (-(4 * rate β)) * (bareKernel β U V * g V) ≤
      bareKernel β U (move e x V) * g (move e x V) := by
  let W := move e x V
  let a := rate β * chord x⁻¹ 1
  have h := mul_le_mul (bare_move_right hβ e x⁻¹ U W) (hg.ratio e x⁻¹ W)
    (hg.pos _) (mul_nonneg (Real.exp_pos _).le (bare_positive _ _ _).le)
  have hb : a+a ≤ 4 * rate β := by
    unfold a
    linarith [mul_le_mul_of_nonneg_left (chord_le_two x⁻¹ 1) (rate_nonneg β)]
  rw [show move e x⁻¹ W = V from move_inverse e x V,
    mul_mul_mul_comm (Real.exp a), ← Real.exp_add] at h
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb)
    (mul_nonneg (bare_positive _ _ _).le (hg.pos _)))

theorem variance_weighted {β : ℝ} (hβ : 0 ≤ β) (hL : 2 ≤ L) (f : Face L)
    {v : State L} {g : C(Slice L, ℝ)} (hg : Regular β v g) (U : Slice L) (a : ℝ) :
    fluctuation β * (∫ V, bareKernel β U V * g V ∂law L) ≤
      ∫ V, (a - magnetic f V)^2 * (bareKernel β U V * g V) ∂law L := by
  let e := first f
  let w (V : Slice L) := bareKernel β U V * g V
  let F (V : Slice L) := (a - magnetic f V)^2 * w V
  have hw : Continuous w := (bare_row_cont β U).mul g.continuous
  have hf : Continuous F := ((continuous_const.sub (magnetic f).continuous).pow 2).mul hw
  have hi : Integrable (Function.uncurry (fun x V => F (move e x V)))
      (linkHaar.prod (law L)) := compact_int (hf.comp (continuous_move e))
  have he : ∫ V, F V ∂law L = ∫ x, ∫ V, F (move e x V) ∂law L ∂linkHaar := by
    unfold move
    simp only [integral_mul_right_eq_self F, integral_const, probReal_univ, one_smul]
  change fluctuation β * (∫ V, w V ∂law L) ≤ ∫ V, F V ∂law L
  rw [he, integral_integral_swap hi, ← integral_const_mul]
  refine integral_mono ((compact_int hw).const_mul _) hi.integral_prod_right fun V => ?_
  have hc : Continuous (fun x => (a - magnetic f (move e x V))^2) :=
    (continuous_const.sub ((magnetic f).continuous.comp
      ((continuous_move e).comp (continuous_id.prodMk continuous_const)))).pow _
  have h0 : 0 ≤ w V := mul_nonneg (bare_positive _ _ _).le (hg.pos V)
  rw [fluctuation, mul_assoc]
  refine (mul_le_mul_of_nonneg_right (magnetic_variance hL f V a)
    (mul_nonneg (Real.exp_pos _).le h0)).trans ?_
  rw [← integral_mul_const]
  refine integral_mono ((compact_int hc).mul_const _)
    (compact_int (hf.comp ((continuous_move e).comp
      (continuous_id.prodMk continuous_const)))) fun x => ?_
  exact mul_le_mul_of_nonneg_left (weight_move hβ hg e x U V) (sq_nonneg _)

end TruthMines.ThermalPressure
