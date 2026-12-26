module

public import TruthMines.Results.WilsonElectricTail.Peak

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

open Filter Topology

private theorem adjacent_limit (j : ℕ) :
    Tendsto (fun t => adjacentRatio j t) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => (2*((j+1 : ℕ) : ℝ))/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun t => (adjacentRatio_lt_one j t).le)
  filter_upwards [eventually_gt_atTop 0] with t ht
  let a : ℝ := 2*((j+1 : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  change 1-a/t ≤ adjacentRatio j t
  rw [adjacentRatio_eq_cf j]
  apply le_trans _ (div_le_div_of_nonneg_left ht.le _ (show
    a + t * adjacentRatio (j+1) t ≤ a+t from add_le_add_right
    (mul_le_of_le_one_right ht.le (adjacentRatio_lt_one _ _).le) _))
  · field_simp
    nlinarith [sq_nonneg a]
  · exact add_pos_of_pos_of_nonneg ha (mul_nonneg ht.le (adjacentRatio_nonneg _ ht.le))

theorem ratio_limit (m : ℕ) : Tendsto (normalizedRatio m) atTop (𝓝 1) := by
  induction m with
  | zero =>
    rw [show normalizedRatio 0 = (fun _ => (1 : ℝ)) from funext normalizedRatio_spin_zero]
    exact tendsto_const_nhds
  | succ m ih =>
    have e : normalizedRatio (m+1) =
        fun t => normalizedRatio m t * adjacentRatio (m+1) t := by
      funext t
      exact Finset.prod_range_succ _ _
    rw [e]
    simpa using ih.mul (adjacent_limit (m+1))

def smooth (t : ℝ) := wilsonNormalizedKernelContinuous t

theorem smooth_pos {t : ℝ} (ht : 0 < t) (x : G) : 0 < smooth t x :=
  mul_pos (inv_pos.mpr (wilsonCharacterCoeff_pos 0 ht)) (W_pos t x)

theorem smooth_unit {t : ℝ} (ht : 0 < t) : (∫ x, smooth t x ∂dg) = 1 := by
  change (∫ x, (wilsonCharacterCoeff 0 t)⁻¹ * W t x ∂dg) = 1
  have he : (∫ x, W t x ∂dg) = wilsonCharacterCoeff 0 t := by
    simp only [wilsonCharacterCoeff, spinCharacter_zero, mul_one, W, dg]
  rw [integral_const_mul, he, inv_mul_cancel₀ (wilsonCharacterCoeff_pos 0 ht).ne']

theorem smooth_mean {t : ℝ} (ht : 0 < t) :
    (∫ x, smooth t x * halfTrace x ∂dg) = normalizedRatio 1 t := by
  have he (x : G) : smooth t x * halfTrace x =
      (wilsonCharacterCoeff 0 t * 2)⁻¹ * (W t x * χ 1 x) := by
    change (wilsonCharacterCoeff 0 t)⁻¹ * W t x * (x.val.trace.re / 2) = _
    unfold χ
    rw [spinCharacter_one]
    ring
  simp_rw [he, integral_const_mul]
  rw [← wilsonNormalizedCoeff_eq_normalizedRatio 1 ht.le, wilsonNormalizedCoeff]
  change _ * wilsonCharacterCoeff 1 t = _
  norm_num
  ring

end TruthMines.Results.WilsonElectricTail
