module

public import TruthMines.ThermalPressure.Data
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Top
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Period

/-!
# Changing the thermal period without losing an exponential rate
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p t : ℕ}

private theorem vacuum_cost (ht : 0 < t) {i : T.Index} (hi : 0 < T.value i)
    (hm : ∀ j, T.value j ≤ T.value i) :
    0 ≤ Real.log (T.Z t) - t * Real.log (T.value i) ∧
      Real.log (T.Z t) - t * Real.log (T.value i) ≤ thermalCost T t (2*t) := by
  have ht' : (0:ℝ) < t := by positivity
  have h1 := T.pos _ ht
  have h2 := T.pos (2*t) (by omega)
  have h3 := T.excess_le_defect hi hm ht
  rw [ThermalTransfer.excess, ThermalTransfer.defect, sub_le_sub_iff_right] at h3
  have h4 := Real.log_le_log (div_pos h1 (pow_pos hi t)) h3
  rw [Real.log_div h1.ne' (pow_pos hi _).ne', Real.log_pow, Real.log_div (pow_pos h1 _).ne' h2.ne',
    Real.log_pow] at h4
  have h5 := T.excess_nonneg hi ht
  rw [ThermalTransfer.excess, sub_nonneg] at h5
  have h6 := Real.log_nonneg h5
  rw [Real.log_div h1.ne' (pow_pos hi _).ne', Real.log_pow] at h6
  refine ⟨h6, h4.trans_eq ?_⟩
  unfold thermalCost
  push_cast
  rw [show 2*(t:ℝ) - t = t by ring]
  field_simp

/-- Keep the full exponential rate by using the first even period
strictly above t. The price for the change of period is only linear. -/
theorem short_cost (ht : 0 < t) (hp : t < p) (h : p ≤ t + 2) :
    thermalCost T t p ≤ ((t:ℝ)+2) * thermalCost T t (2*t) := by
  obtain ⟨i,hi,hm⟩ := T.exists_top
  obtain ⟨h0,h1⟩ := vacuum_cost T ht hi hm
  have h2 : T.value i ^ p ≤ T.Z p :=
    le_hasSum (T.powers p (by omega)) i (fun j _ => pow_nonneg (T.nonneg j) _)
  have h3 := Real.log_le_log (pow_pos hi p) h2
  rw [Real.log_pow] at h3
  have h4 : (t:ℝ)+1 ≤ p := by exact_mod_cast hp
  have h5 : (p:ℝ) ≤ t+2 := by exact_mod_cast h
  refine le_trans ?_ (mul_le_mul h5 h1 h0 (by positivity))
  unfold thermalCost
  rw [div_le_iff₀ (by linarith : (0:ℝ) < (p:ℝ)-t)]
  refine le_trans ?_ (le_mul_of_one_le_right
    (mul_nonneg (Nat.cast_nonneg p) h0) (by linarith))
  linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg t)]

end TruthMines.ThermalPressure
