module

public import TruthMines.ReciprocalCapacity.Shadow

/-!
# Comparing reciprocal integrals with critical potentials of shadows
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "V" => (volume : Measure E)
local notation "S" => sphere (0 : E) 1
local notation "d" => Module.finrank ℝ E

variable (μ : Measure (sphere (0 : E) 1))

/-- The gap to the incident hyperplane. -/
def gap (x : E) (a : S) : ℝ := |⟪(a : E), x⟫|

/-- The absolute reciprocal integral, assigning infinity to division by zero. -/
def reciprocal (x : E) : ℝ≥0∞ := ∫⁻ a, inverse (gap x a) ∂μ

omit [FiniteDimensional ℝ E] in
lemma measurable_gap (x : E) : Measurable (gap x) :=
  (show Continuous (gap x) by unfold gap; fun_prop).measurable

private lemma rescale (n : ℕ) (u v : ℝ≥0∞) :
    u * v = 2 ^ n * (u * (ENNReal.ofReal (radius n) * v)) := by
  have hr : (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (radius n) = 1 := by
    simpa [factor] using factor_radius 1 n
  rw [mul_left_comm, ← mul_assoc (2 ^ n : ℝ≥0∞), hr, one_mul]

theorem potential_upper (x : E) :
    potential d (shadow μ) x ≤ 4 * V (ball 0 2) * series μ (gap x) := by
  rw [potential, series, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hm : MeasurableSet {a | gap x a < radius n} :=
    measurableSet_lt (measurable_gap x) measurable_const
  have hC : 4 * V (ball 0 2) * 2 ^ n < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) measure_ball_lt_top) (by finiteness)
  rw [shadow_ball, ← lintegral_const_mul' (factor d n) _ (by unfold factor; finiteness),
    ← mul_assoc, ← lintegral_indicator_one hm, ← lintegral_const_mul' _ _ hC.ne]
  refine lintegral_mono fun a => ?_
  by_cases ha : gap x a < radius n
  · rw [indicator_of_mem (show a ∈ {a | gap x a < radius n} from ha), Pi.one_apply, mul_one,
      rescale n, mul_comm _ (2 ^ n : ℝ≥0∞)]
    apply mul_le_mul_right _ (2 ^ n)
    calc
      _ ≤ factor d n * (4 * V (ball 0 (2 * radius n))) :=
        mul_le_mul_right (tube_upper (unit_norm a) x (radius_le_one n)) _
      _ = 4 * V (ball 0 2) := by
        rw [mul_left_comm, scaled_ball n (by norm_num)]
  · rw [tube_empty (unit_norm a) (le_of_not_gt ha), measure_empty, mul_zero]
    exact zero_le

theorem potential_lower {x : E} (hx : ‖x‖ < 1) :
    V (ball 0 (1/4)) * series μ (fun a => 4 * gap x a) ≤ potential d (shadow μ) x := by
  rw [potential, series, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hm : MeasurableSet {a | 4 * gap x a < radius n} :=
    measurableSet_lt (measurable_const.mul (measurable_gap x)) measurable_const
  have hC : V (ball 0 (1/4)) * 2 ^ n < ∞ := ENNReal.mul_lt_top measure_ball_lt_top (by finiteness)
  rw [shadow_ball, ← lintegral_const_mul' (factor d n) _ (by unfold factor; finiteness),
    ← mul_assoc, ← lintegral_indicator_one hm, ← lintegral_const_mul' _ _ hC.ne]
  refine lintegral_mono fun a => ?_
  by_cases ha : 4 * gap x a < radius n
  · rw [indicator_of_mem (show a ∈ {a | 4 * gap x a < radius n} from ha), Pi.one_apply,
      mul_one, rescale n (factor d n), mul_comm _ (2 ^ n : ℝ≥0∞)]
    apply mul_le_mul_right _ (2 ^ n)
    rw [← scaled_ball n (by norm_num : (0 : ℝ) < 1/4)]
    exact mul_le_mul_right (tube_lower (unit_norm a) hx (radius_le_one n) ha) _
  · rw [indicator_of_notMem (show a ∉ {a | 4 * gap x a < radius n} from ha), mul_zero]
    exact zero_le

variable [IsFiniteMeasure μ]

lemma potential_finite {x : E} (h : reciprocal μ x < ∞) : potential d (shadow μ) x < ∞ :=
  (potential_upper μ x).trans_lt <| ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by norm_num) measure_ball_lt_top)
    ((integral_inverse_finite_iff μ (measurable_gap x) (fun _ => abs_nonneg _)).mp h)

lemma reciprocal_finite {x : E} (hx : ‖x‖ < 1) (h : potential d (shadow μ) x < ∞) :
    reciprocal μ x < ∞ := by
  have hs := ENNReal.lt_top_of_mul_ne_top_right ((potential_lower μ hx).trans_lt h).ne
    (measure_ball_pos _ _ (by norm_num)).ne'
  apply inverse_compare (a := 4) (by norm_num) (fun _ => le_rfl)
  exact (integral_inverse_finite_iff μ (measurable_const.mul (measurable_gap x))
    (fun _ => mul_nonneg (by norm_num) (abs_nonneg _))).mpr hs

end TruthMines.ReciprocalCapacity
