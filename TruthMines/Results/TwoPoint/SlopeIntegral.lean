module

public import TruthMines.Results.TwoPoint.Strips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Bounding the range of slopes that hit a given parameter -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.Results.TwoPoint

namespace Curve

variable {C : Curve} {S : Set Plane} {p : Plane} {r : ℝ}

variable {t m : ℝ}

theorem close_slope (ht : t ∈ C.strip p r m) (hx : C.x t - p.1 ≠ 0) :
    |C.slope p t - m| ≤ r / |C.x t - p.1| := by
  rw [slope, div_sub' hx, mul_comm (C.x t - p.1) m, abs_div]
  exact div_le_div_of_nonneg_right ht (abs_nonneg _)

theorem close_box (hr : 0 < r) (ht : t ∈ C.strip p r m) (hm : m ∈ Icc (-1 : ℝ) 1)
    (hx : |C.x t - p.1| < 8*r) : C.point t ∈ ball p (10*r) := by
  apply mem_box.mpr
  refine ⟨show |C.x t - p.1| < 10*r by linarith, ?_⟩
  have h := abs_sub_le (C.y t - p.2) (m * (C.x t - p.1)) 0
  rw [sub_zero, sub_zero, abs_mul] at h
  have h' := mul_le_mul_of_nonneg_right (abs_le.mpr hm) (abs_nonneg (C.x t - p.1))
  change |C.y t - p.2 - m * (C.x t - p.1)| ≤ r at ht
  change |C.y t - p.2| < 10*r
  linarith

theorem near_hit_bound (C : Curve) (p : Plane) (t r : ℝ) :
    (∫⁻ m in Icc (-1 : ℝ) 1, C.hit p r m t) ≤ 2 * ENNReal.ofReal (C.speed t) := by
  calc
    _ ≤ ∫⁻ _m in Icc (-1 : ℝ) 1, ENNReal.ofReal (C.speed t) := by
      apply setLIntegral_mono measurable_const
      intro m hm
      unfold hit weight
      by_cases ht : t ∈ C.strip p r m
      · rw [indicator_of_mem ht]
        apply ENNReal.ofReal_le_ofReal
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, speed, add_comm |C.dx t|]
        exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (abs_le.mpr hm)
          (abs_nonneg _)).trans (one_mul _).le)
      · rw [indicator_of_notMem ht]
        exact zero_le
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, mul_comm, show (1:ℝ) - -1 = 2 by norm_num,
        ENNReal.ofReal_ofNat]

theorem far_speed (ht : t ∈ C.strip p r m) (hx : C.x t - p.1 ≠ 0) :
    |C.dy t - m * C.dx t| ≤
      |C.dy t - C.slope p t * C.dx t| + r / |C.x t - p.1| * |C.dx t| := by
  refine (abs_sub_le _ (C.slope p t * C.dx t) _).trans (add_le_add le_rfl ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (close_slope ht hx) (abs_nonneg _)

theorem far_hit_bound (C : Curve) (p : Plane) (t : ℝ) (hr : 0 < r)
    (hx : C.x t - p.1 ≠ 0) :
    (∫⁻ m in Icc (-1 : ℝ) 1, C.hit p r m t) ≤
      ENNReal.ofReal (2*r) * ENNReal.ofReal |C.slopeD p t| +
      ENNReal.ofReal (2*r^2) * ENNReal.ofReal |C.inverseD p t| := by
  let d := r / |C.x t - p.1|
  let s := C.slope p t
  let K := |C.dy t - s * C.dx t| + d * |C.dx t|
  let I := Icc (s-d) (s+d)
  calc
    _ ≤ ∫⁻ m in Icc (-1 : ℝ) 1, I.indicator (fun _ => ENNReal.ofReal K) m := by
      apply lintegral_mono
      intro m
      dsimp only
      unfold hit weight
      by_cases ht : t ∈ C.strip p r m
      · have hm : m ∈ I := by
          have hh : |s-m| ≤ d := close_slope ht hx
          obtain ⟨h₁,h₂⟩ := abs_le.mp hh
          exact ⟨by linarith, by linarith⟩
        rw [indicator_of_mem ht, indicator_of_mem hm]
        exact ENNReal.ofReal_le_ofReal (far_speed ht hx)
      · rw [indicator_of_notMem ht]
        exact zero_le
    _ ≤ ∫⁻ _m in I, ENNReal.ofReal K := by
      rw [setLIntegral_indicator (show MeasurableSet I from measurableSet_Icc)]
      exact lintegral_mono_set inter_subset_left
    _ = _ := by
      have hd : 0 < d := div_pos hr (abs_pos.mpr hx)
      unfold I
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul' (by linarith : 0 ≤ s+d-(s-d)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r^2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      unfold K d s slopeD inverseD
      rw [abs_div, abs_div, abs_neg, abs_sq, ← sq_abs (C.x t - p.1)]
      have hp := abs_pos.mpr hx
      field_simp
      ring

end Curve

end TruthMines.Results.TwoPoint
