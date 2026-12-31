module

public import TruthMines.Results.SobolevTransport.Dilation

/-!
# An integrable majorant for the cost of one mesh
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical
open TruthMines.SlicingSharpness hiding band level
open TruthMines.WeightedFourier

namespace Examples

variable {d : ℕ} {h s r c : ℝ}

def windowSize (s : ℝ) (r : ℝ) := min 1 (r^(⌈s⌉₊+1))

lemma windowSize_nn (s : ℝ) (hr : 0 ≤ r) : 0 ≤ windowSize s r :=
  le_min zero_le_one (by positivity)

lemma windowSize_le (s : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    windowSize s r ≤ r^s := by
  rcases hr.eq_or_lt with rfl|hr
  · exact (min_le_right ..).trans (by rw [zero_pow (by omega : ⌈s⌉₊+1 ≠ 0)]; positivity)
  refine (min_le_right ..).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hr hu ((Nat.le_ceil s).trans (by push_cast; linarith))

def majorant (h : ℝ) (ξ : Space d) :=
  windowSize (h + loss d) ‖ξ‖ ^ 2 / ‖ξ‖^(2*h+(d:ℝ))

lemma majorant_nn (h : ℝ) (ξ : Space d) : 0 ≤ majorant h ξ := by
  unfold majorant
  positivity

lemma square_power (h : ℝ) (d : ℕ) (hr : 0 ≤ r) :
    (r^(h+loss d))^2 = r^(2*h+(d:ℝ)) := by
  rw [← Real.rpow_mul_natCast hr]
  congr 1
  unfold TruthMines.Core.Analysis.FourierTransport.loss
  push_cast
  ring

lemma majorant_le (hh : 0 < h) (ξ : Space d) :
    majorant h ξ ≤ (2:ℝ)^(2*h+(d:ℝ)) * (1+‖ξ‖)^(-(2*h+(d:ℝ))) := by
  have hr := norm_nonneg ξ
  have hs : 0 ≤ 2*h+(d:ℝ) := by positivity
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv]
  rcases le_total ‖ξ‖ 1 with hu|hu
  · have he := pow_le_pow_left₀ (windowSize_nn (h+loss d) hr)
      (windowSize_le _ hr hu) 2
    rw [square_power h d hr] at he
    exact (div_le_one_of_le₀ he (by positivity)).trans
      ((one_le_div (by positivity)).mpr (Real.rpow_le_rpow (by positivity) (by linarith) hs))
  have hn := zero_lt_one.trans_le hu
  have he := pow_le_pow_left₀ (windowSize_nn (h+loss d) hr) (min_le_left ..) 2
  rw [one_pow] at he
  refine (div_le_div_of_nonneg_right he (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← Real.mul_rpow (by norm_num) hr]
  exact Real.rpow_le_rpow (by positivity) (by linarith) hs

lemma majorant_int (d : ℕ) (hh : 0 < h) : Integrable (majorant h (d := d)) := by
  have hi : Integrable (fun ξ : Space d => (1+‖ξ‖)^(-(2*h+(d:ℝ)))) := by
    refine integrable_one_add_norm ?_
    rw [finrank_euclideanSpace_fin]
    linarith
  refine (hi.const_mul ((2:ℝ)^(2*h+(d:ℝ)))).mono' ?_ (ae_of_all _ fun ξ => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold majorant windowSize
    fun_prop
  rw [Real.norm_of_nonneg (majorant_nn _ _)]
  exact majorant_le hh ξ

end Examples

end TruthMines.SobolevTransport
