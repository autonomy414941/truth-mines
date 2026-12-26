module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth transition of nearly minimal energy

The linear interpolation from `0` to `1` on the unit interval has energy one. A smooth
transition, constant outside the interval, comes arbitrarily close.
-/

open MeasureTheory Set
open scoped ContDiff

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannSlicing

/-- Smooth function which is `0` before `0`, `1` after `1`, and has derivative `g`
supported in the unit interval. -/
structure Transition where
  toFun : ℝ → ℝ
  slope : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  slope_cont : Continuous slope
  deriv : ∀ t, HasDerivAt toFun (slope t) t
  left : ∀ t ≤ 0, toFun t = 0
  right : ∀ t, 1 ≤ t → toFun t = 1
  slope_left : ∀ t ≤ 0, slope t = 0
  slope_right : ∀ t, 1 ≤ t → slope t = 0
  nonneg : ∀ t, 0 ≤ toFun t
  le_one : ∀ t, toFun t ≤ 1

theorem exists_transition {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : Transition, ∫ t in (0:ℝ)..1, θ.slope t ^ 2 ≤ 1 + ε := by
  let δ := min (1/4) (ε / (4 * (1 + ε)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1/4 := min_le_left _ _
  have hδ2 : 4 * δ * (1 + ε) ≤ ε := by
    have h := min_le_right (1/4) (ε / (4 * (1 + ε)))
    rw [le_div_iff₀ (by positivity)] at h
    change δ * (4 * (1 + ε)) ≤ ε at h
    linarith
  let f : ContDiffBump (1/2 : ℝ) := ⟨1/2 - δ, 1/2, by linarith, by linarith⟩
  have hfc : Continuous f := f.continuous
  have hf0 (t : ℝ) (h : t ≤ 0 ∨ 1 ≤ t) : f t = 0 := by
    refine f.zero_of_le_dist ?_
    change (1/2 : ℝ) ≤ _
    rw [Real.dist_eq]
    rcases h with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hint (a b : ℝ) : IntervalIntegrable f volume a b := hfc.intervalIntegrable _ _
  let I := ∫ t in (0:ℝ)..1, f t
  have hI : 1 - 2 * δ ≤ I := by
    have h1 : ∫ t in δ..(1-δ), f t = 1 - 2 * δ := by
      rw [intervalIntegral.integral_congr (g := fun _ => 1)]
      · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      · intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        refine f.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq]
        change _ ≤ 1/2 - δ
        exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← h1]
    exact intervalIntegral.integral_mono_interval hδ.le (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun t => f.nonneg) (hint 0 1)
  have hI0 : 0 < I := by linarith
  let F : ℝ → ℝ := fun t => I⁻¹ * ∫ s in (0:ℝ)..t, f s
  have hF (t : ℝ) : HasDerivAt F (I⁻¹ * f t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hint 0 t)
      (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt).const_mul _
  have hsm : ContDiff ℝ ∞ F := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun t => (hF t).differentiableAt, ?_⟩
    rw [show deriv F = fun t => I⁻¹ * f t from funext fun t => (hF t).deriv]
    exact contDiff_const.mul f.contDiff
  have hl (t : ℝ) (ht : t ≤ 0) : F t = 0 := by
    have : ∫ s in (0:ℝ)..t, f s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro s hs
      rw [uIcc_of_ge ht] at hs
      exact hf0 s (.inl hs.2)
    simp [F, this]
  have hr (t : ℝ) (ht : 1 ≤ t) : F t = 1 := by
    have h1 : ∫ s in (1:ℝ)..t, f s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact hf0 s (.inr hs.1)
    have h2 : ∫ s in (0:ℝ)..t, f s = I := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 t), h1, add_zero]
    simp only [F, h2]
    exact inv_mul_cancel₀ hI0.ne'
  have hmono : Monotone F := monotone_of_deriv_nonneg (fun t => (hF t).differentiableAt)
    fun t => by rw [(hF t).deriv]; exact mul_nonneg (inv_pos.mpr hI0).le f.nonneg
  refine ⟨⟨F, fun t => I⁻¹ * f t, hsm, continuous_const.mul hfc, hF, hl, hr,
    fun t ht => by simp [hf0 t (.inl ht)], fun t ht => by simp [hf0 t (.inr ht)],
    fun t => ?_, fun t => ?_⟩, ?_⟩
  · rw [← hl (min t 0) (min_le_right _ _)]
    exact hmono (min_le_left _ _)
  · rw [← hr (max t 1) (le_max_right _ _)]
    exact hmono (le_max_left _ _)
  · have h1 : ∫ t in (0:ℝ)..1, (I⁻¹ * f t)^2 ≤ ∫ t in (0:ℝ)..1, (I⁻¹)^2 * f t := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_const.mul hfc).pow 2 |>.intervalIntegrable _ _)
        ((continuous_const.mul hfc).intervalIntegrable _ _) fun t _ => ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith [f.nonneg (x := t), f.le_one (x := t)]
    refine h1.trans ?_
    rw [intervalIntegral.integral_const_mul]
    change I⁻¹^2 * I ≤ 1 + ε
    rw [show I⁻¹^2 * I = I⁻¹ by field_simp, inv_le_comm₀ hI0 (by positivity)]
    refine le_trans ?_ hI
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith

end TruthMines.Results.NeumannSlicing
