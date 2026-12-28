module

public import TruthMines.Results.WilsonWeakCoupling.Bare

/-!
# Row localization from the exact time-link integral
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel
open WilsonTransfer WilsonThermal

variable {L : ℕ} [NeZero L]

open Real

/-- Haar integral of all time links at a fixed input configuration.
No temporal vertex fields have been integrated here. -/
private theorem time_integral (s : ℝ) (U : Slice L) :
    (∫ V, exp (-(s^2) * moving U V) ∂law L) =
      wilsonCharacterCoeff 0 (s^2) ^ (3 * L^3) := by
  let K (e : SliceLink (cube L)) (g : SUN 2) :=
    wilsonPlaquetteKernel (s^2) (g * (U e)⁻¹)
  have he (V : Slice L) : exp (-(s^2) * moving U V) = ∏ e, K e (V e) := by
    rw [moving, Finset.mul_sum, Real.exp_sum]
    rfl
  have ht (e) : (∫ g, K e g ∂sunHaar 2) = wilsonCharacterCoeff 0 (s^2) := by
    unfold K
    rw [integral_mul_right_eq_self (wilsonPlaquetteKernel (s^2)), integral_plaquette]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod K (μ := fun _ => sunHaar 2)]
  simp only [ht, Finset.prod_const, Finset.card_univ, link_count]

def massBox (L : ℕ) (s : ℝ) : ℝ := volume s ^ (3 * L^3)

def overhead (L : ℕ) : ℝ := 6144 * (L:ℝ)^3

theorem overhead_one (L : ℕ) [NeZero L] : 1 ≤ overhead L := by
  have h : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le (n := L)
  unfold overhead
  linarith only [one_le_pow₀ h (n := 3)]

theorem box_lower {s : ℝ} (hs : 1 ≤ s) (L : ℕ) :
    exp (-(overhead L * s)) ≤ massBox L s := by
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le (volume_lower hs) (3*L^3))
  rw [← exp_nat_mul, exp_le_exp]
  unfold overhead
  push_cast
  linarith only [mul_nonneg (by positivity : 0 ≤ (L:ℝ)^3) (by linarith : 0 ≤ s)]

omit [NeZero L] in
private theorem time_upper {s : ℝ} (hs : 1 ≤ s) :
    wilsonCharacterCoeff 0 (s^2) ^ (3 * L^3) ≤ massBox L s * exp (overhead L) := by
  have h : 0 < s := by linarith
  apply (pow_le_pow_left₀ (wilsonCharacterCoeff_pos _ (by positivity : 0 < s^2)).le
    (temporal_integral_le hs) _).trans
  rw [mul_comm (2:ℝ), mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg
    (show 0 ≤ volume s from measureReal_nonneg) _)
  have h₁ : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  apply (pow_le_pow_left₀ (by norm_num) h₁ _).trans
  rw [← exp_nat_mul, exp_le_exp]
  unfold overhead
  push_cast
  linarith only [show 0 ≤ (L:ℝ)^3 by positivity]

theorem row_upper {s : ℝ} (hs : 1 ≤ s) (U : Slice L) :
    (bare L s).step (law L) 1 U ≤
      massBox L s * exp (overhead L - spatialActionOnSlice (s^2) (sliceLift U)/2) := by
  let c := exp (-(spatialActionOnSlice (s^2) (sliceLift U)/2))
  have ht : Continuous (fun V : Slice L => moving U V) := by
    unfold moving
    refine continuous_finsetSum _ fun e _ => continuous_const.sub (continuous_halfTrace.comp ?_)
    exact (continuous_apply e).mul continuous_const
  have hcont : Continuous (fun V => exp (-(s^2) * moving U V) * c) :=
    (continuous_exp.comp (continuous_const.mul ht)).mul continuous_const
  rw [Weight.step_apply]
  simp only [ContinuousMap.one_apply, mul_one]
  apply le_trans (b := ∫ V, exp (-(s^2) * moving U V) * c ∂law L)
  · apply integral_mono (intC _ ((bare L s).continuous_right U)) (intC _ hcont)
    intro V
    dsimp only [c]
    rw [bare_eq, ← exp_add, exp_le_exp]
    linarith only [space_nonneg V (sq_nonneg s)]
  · rw [integral_mul_const, time_integral]
    apply (mul_le_mul_of_nonneg_right (time_upper hs) (exp_pos _).le).trans_eq
    rw [mul_assoc, ← exp_add, sub_eq_add_neg]

theorem row_bound {s : ℝ} (hs : 1 ≤ s) (U : Slice L) :
    (bare L s).step (law L) 1 U ≤ massBox L s * exp (overhead L) := by
  apply (row_upper hs U).trans
  have he := (exp_pos _).trans_le (box_lower hs L)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_self _
    (div_nonneg (space_nonneg U (sq_nonneg s)) (by norm_num)))) he.le

theorem localization {s : ℝ} (hs : 1 ≤ s) (U : Slice L)
    (h : massBox L s * exp (-(overhead L)) / 4 < (bare L s).step (law L) 1 U) :
    spatialActionOnSlice (s^2) (sliceLift U) ≤ 30000 * (L:ℝ)^3 := by
  have hb := (exp_pos _).trans_le (box_lower hs L)
  have he : exp (-overhead L - 4) ≤ exp (-overhead L) / 4 := by
    rw [exp_sub]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num)
      (by linarith only [add_one_le_exp 4])
  rw [mul_div_assoc] at h
  have ht := exp_lt_exp.mp (he.trans_lt (lt_of_mul_lt_mul_left
    (h.trans_le (row_upper hs U)) hb.le))
  have h₁ : 1 ≤ (L:ℝ)^3 := one_le_pow₀ (by exact_mod_cast NeZero.one_le (n := L))
  unfold overhead at ht
  linarith only [ht,h₁]

end TruthMines.WilsonWeakCoupling
