module

public import TruthMines.ReciprocalCapacity.ClusterCriterion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Absolute secant integrals on the projective circle

For the secant problem in Section 10 of Liu, arXiv:2609.00603.
The angle variable lives on the circle of circumference π. The kernel
uses the extended inverse so that a pole itself has value infinity.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace TruthMines.ReciprocalCapacity

local instance : Fact (0 < π) := ⟨pi_pos⟩
local notation "Tπ" => AddCircle π

private theorem circle_regular : Regular 1 (volume : Measure Tπ) (1 / 2) 8 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro x n
    have hr := radius_pos n
    have hπ : radius n ≤ π := (radius_le_one n).trans (by linarith [two_le_pi])
    have he : volume (closedBall x (radius n / 2)) = ENNReal.ofReal (radius n) := by
      rw [AddCircle.volume_closedBall, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        min_eq_right hπ]
    calc
      _ = 1 := ENNReal.add_halves _
      _ = factor 1 n * volume (closedBall x (radius n / 2)) := by
        simpa [he] using (factor_radius 1 n).symm
      _ ≤ _ := mul_le_mul_right (measure_mono
        (closedBall_subset_ball (by linarith))) _
  · intro x n
    calc
      _ ≤ factor 1 n * volume (closedBall x (4 * radius n)) :=
        mul_le_mul_right (measure_mono ball_subset_closedBall) _
      _ ≤ factor 1 n * ENNReal.ofReal (8 * radius n) := by
        rw [AddCircle.volume_closedBall]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
          ((min_le_right _ _).trans (by linarith))) _
      _ = 8 := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_left_comm]
        simpa using congrArg (fun z : ℝ≥0∞ => 8 * z) (factor_radius 1 n)

/-- The absolute secant of the difference on the projective circle. -/
def secant (φ α : Tπ) : ℝ≥0∞ :=
  inverse |sin (dist (φ - (↑(π/2) : Tπ)) α)|

/-- Agreement with the real formula, for any choice of representatives. -/
theorem secant_coe (φ α : ℝ) :
    secant (φ : Tπ) (α : Tπ) = (ENNReal.ofReal |cos (φ - α)|)⁻¹ := by
  have he (t : ℝ) : |sin (|t|)| = |sin t| := by
    rcases le_total t 0 with h|h
    · rw [abs_of_nonpos h, sin_neg, abs_neg]
    · rw [abs_of_nonneg h]
  rw [secant, dist_eq_norm, ← AddCircle.coe_sub, ← AddCircle.coe_sub, AddCircle.norm_eq, he,
    sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul, sub_right_comm,
    sin_sub_pi_div_two, abs_neg]
  rfl

private theorem secant_test (μ : Measure Tπ) [IsFiniteMeasure μ] (φ : Tπ) :
    (∫⁻ α, secant φ α ∂μ) < ∞ ↔ potential 1 μ (φ - (↑(π/2) : Tπ)) < ∞ := by
  let x := φ - (↑(π/2) : Tπ)
  let f (α : Tπ) := dist x α
  have he : potential 1 μ x = series μ f := by
    refine tsum_congr fun n => ?_
    have hb : ball x (radius n) = {α | f α < radius n} := by
      ext α
      simp [f, mem_ball, dist_comm]
    simp [factor, hb]
  change (∫⁻ α, inverse |sin (f α)| ∂μ) < ∞ ↔ potential 1 μ x < ∞
  rw [he, ← integral_inverse_finite_iff μ (by fun_prop) (fun _ => dist_nonneg)]
  constructor
  · exact inverse_compare (a := 1) zero_lt_one (fun α => by
      rw [one_mul]
      exact abs_sin_le_abs.trans_eq (abs_of_nonneg dist_nonneg))
  · apply inverse_compare (a := π / 2) (by positivity)
    intro α
    have hd : f α ≤ π / 2 := by
      simpa [f, dist_eq_norm, abs_of_pos pi_pos] using
        AddCircle.norm_le_half_period π (x := x - α) pi_ne_zero
    have hm := (mul_le_sin (show 0 ≤ f α from dist_nonneg) hd).trans (le_abs_self _)
    calc
      _ = π / 2 * (2 / π * f α) := by field_simp; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

/-- Closed-set characterization of absolute secant integrability.
There are no restrictions on the support or the presence of atoms. -/
theorem secant_iff_capacity (μ : Measure Tπ) [IsFiniteMeasure μ] :
    (∀ᵐ φ ∂volume, (∫⁻ α, secant φ α ∂μ) < ∞) ↔ Capacity μ volume := by
  rw [← finite_iff_capacity circle_regular (measure_lt_top _ _)]
  let t : Tπ := ↑(π/2)
  constructor
  · intro h
    filter_upwards [(measurePreserving_add_left volume t).quasiMeasurePreserving.ae h]
      with x hx
    simpa [t] using (secant_test μ (t+x)).mp hx
  · intro h
    filter_upwards [(measurePreserving_add_left volume (-t)).quasiMeasurePreserving.ae h]
      with x hx
    apply (secant_test μ x).mpr
    simpa [t,sub_eq_add_neg,add_comm] using hx

/-- Absolute secant integrability holds exactly when the mass admits
arbitrarily short countable arc covers with finite mean covering depth. -/
theorem secant_iff_coverable (μ : Measure Tπ) [IsFiniteMeasure μ] :
    (∀ᵐ φ ∂volume, (∫⁻ α, secant φ α ∂μ) < ∞) ↔ Coverable 1 μ :=
  (secant_iff_capacity μ).trans (capacity_iff_coverable circle_regular)

/-- A structural characterization of absolute secant integrability.
One partition into compact null pieces with summable diameters and
finite entropy of the piece masses is necessary and sufficient. -/
theorem secant_iff_clustered (μ : Measure Tπ) [IsFiniteMeasure μ] :
    (∀ᵐ φ ∂volume, (∫⁻ α, secant φ α ∂μ) < ∞) ↔ Clustered 1 μ volume := by
  apply (secant_iff_coverable μ).trans
  apply coverable_iff_clustered one_pos circle_regular (A := 2) (by norm_num)
  intro x b _
  apply (measure_mono ball_subset_closedBall).trans
  rw [AddCircle.volume_closedBall, pow_one]
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    using ENNReal.ofReal_le_ofReal (min_le_right π (2*b))

end TruthMines.ReciprocalCapacity
