module

public import TruthMines.Results.MixedSlicing.Eligible

/-!
# Dependence on the angular exponent
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}

lemma tilt_lower (hd : 2 < d) (hr : 1 < r) (hs : r < 2) : 1/2 ≤ tilt d r := by
  have he : 3 ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d from hd)
  exact (le_div_iff₀ (by linarith : 0 < r)).mpr (by linarith)

lemma penalty_le {β : ℝ} (hb : 1/2 ≤ β) (ht : 0 < t) (hu : t ≤ 1) :
    TruthMines.Core.Analysis.GeometricBand.total (β*t) ≤ 6/t := by
  have : 0 < β := by linarith
  rw [TruthMines.Core.Analysis.GeometricBand.total,div_le_div_iff₀ (by positivity) ht,mul_assoc]
  nlinarith [mul_le_mul_of_nonneg_left hu this.le,
    mul_le_mul_of_nonneg_left (show 2*(1+β*t) ≤ 6*β by nlinarith) ht.le]

lemma penalty_root {β : ℝ} (hb : 1/2 ≤ β) (ht : 0 < t) (hu : t ≤ 1) :
    √(TruthMines.Core.Analysis.GeometricBand.total (β*t)) ≤ 6/√t := by
  refine (Real.sqrt_le_sqrt (penalty_le hb ht hu)).trans ?_
  rw [Real.sqrt_div (by norm_num)]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (by positivity)

def dependence (r : ℝ) := 1/(r-1) + 1/√(2-r)

lemma factor_le (hd : 2 < d) (hr : 1 < r) (hs : r < 2) :
    angularFactor d r ≤ 6 * (1 + √(allowance d)) * dependence r := by
  have hb := tilt_lower hd hr hs
  unfold angularFactor dependence
  refine (add_le_add (penalty_le hb (sub_pos.mpr hr) (by linarith))
    (mul_le_mul_of_nonneg_right (penalty_root hb (sub_pos.mpr hs) (by linarith))
      (Real.sqrt_nonneg (allowance d)))).trans ?_
  have h : 0 < r-1 := by linarith
  have ht : 0 < 2-r := by linarith
  rw [← sub_nonneg,show 6 * (1 + √(allowance d)) * (1/(r-1) + 1/√(2-r)) -
    (6/(r-1) + 6/√(2-r)*√(allowance d)) = 6*√(allowance d)/(r-1) + 6/√(2-r) by ring]
  positivity

end TruthMines.MixedSlicing
