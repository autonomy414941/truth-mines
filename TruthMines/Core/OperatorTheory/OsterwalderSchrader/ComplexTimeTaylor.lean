module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTimeKernel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniform Taylor estimate for powers of a transfer coordinate

The damping in the open right half-plane compensates for the unbounded logarithm
near zero. The estimate is uniform in the complete spectral interval, not merely
pointwise for each spectral coordinate.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime

/-- The derivative multiplier; the spectral point zero has derivative zero at every time. -/
def slope (z : ℂ) (t : unitInterval) : ℂ := (Real.log (t : ℝ) : ℂ) * kernel z t

private theorem lin_damping {a E : ℝ} (ha : 0 < a) :
    E * Real.exp (-(a*E)) ≤ 1/a := by
  apply (le_div_iff₀ ha).2
  calc
    E * Real.exp (-(a*E)) * a = (a*E) * Real.exp (-(a*E)) := by ring
    _ ≤ Real.exp (a*E) * Real.exp (-(a*E)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (a*E)]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

private theorem sq_damping {r E : ℝ} (hr : 0 < r) (hE : 0 ≤ E) :
    E^2 * Real.exp (-(r*E/2)) ≤ (4/r)^2 := by
  have h := lin_damping (E := E) (show 0 < r/4 by positivity)
  have h' : (E * Real.exp (-(r/4*E)))^2 ≤ (1/(r/4))^2 :=
    pow_le_pow_left₀ (mul_nonneg hE (Real.exp_pos _).le) h 2
  calc
    _ = (E*Real.exp (-(r/4*E)))^2 := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
      congr 2; ring
    _ ≤ _ := by convert h' using 2; ring

private theorem kernel_norm_of_ne {z : ℂ} {t : unitInterval} (h : (t:ℝ) ≠ 0) :
    ‖kernel z t‖ = Real.exp (z.re * Real.log (t:ℝ)) := by
  simp [kernel, h, Complex.norm_exp, Complex.mul_re]

theorem norm_slope_le {z : ℂ} (hz : z ∈ openHalf) (t : unitInterval) :
    ‖slope z t‖ ≤ 1/z.re := by
  have hr : 0 < z.re := hz
  by_cases h : (t : ℝ) = 0
  · simp [slope, kernel, h, hr.le]
  · have hlog := Real.log_nonpos t.property.1 t.property.2
    rw [slope, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hlog,
      kernel_norm_of_ne h]
    simpa only [mul_neg, neg_neg] using lin_damping (E := -Real.log (t : ℝ)) hr

private theorem exp_taylor_bound (w : ℂ) :
    ‖Complex.exp w - (1+w)‖ ≤ ‖w‖^2 * Real.exp ‖w‖ := by
  simpa [Finset.sum_range_succ, Nat.factorial] using Complex.norm_exp_sub_sum_le_norm_mul_exp w 2

/-- Uniform second-order Taylor remainder on an interior disk. -/
theorem kernel_remainder {z h : ℂ} (hz : z ∈ openHalf) (hh : ‖h‖ < z.re/2)
    (t : unitInterval) :
    ‖kernel (z+h) t - kernel z t - h * slope z t‖ ≤ (4/z.re)^2 * ‖h‖^2 := by
  have hr : 0 < z.re := hz
  by_cases hzero : (t : ℝ) = 0
  · simp [kernel, slope, hzero]; positivity
  let E : ℝ := -Real.log (t : ℝ)
  have hE : 0 ≤ E := neg_nonneg.mpr (Real.log_nonpos t.property.1 t.property.2)
  let w : ℂ := h * (Real.log (t : ℝ) : ℂ)
  have hw : ‖w‖ = ‖h‖ * E := by
    simp [w, E, Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos t.property.1 t.property.2)]
  have hk : ‖kernel z t‖ = Real.exp (-z.re*E) := by
    rw [kernel_norm_of_ne hzero]; simp [E]
  have hsplit : kernel (z+h) t - kernel z t - h*slope z t =
      kernel z t * (Complex.exp w - (1+w)) := by
    rw [kernel_add]
    simp only [slope, w, kernel, ite_eq_right hzero]
    ring
  rw [hsplit, norm_mul, hk]
  calc
    _ ≤ Real.exp (-z.re*E) * (‖w‖^2 * Real.exp ‖w‖) :=
      mul_le_mul_of_nonneg_left (exp_taylor_bound w) (Real.exp_pos _).le
    _ = ‖h‖^2 * (E^2 * Real.exp (-z.re*E + ‖h‖*E)) := by
      rw [hw, Real.exp_add]; ring
    _ ≤ ‖h‖^2 * (E^2 * Real.exp (-(z.re*E/2))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hh.le hE]
    _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left (sq_damping hr hE) (sq_nonneg ‖h‖)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
