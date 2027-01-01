module

public import TruthMines.Results.FourierCritical.Statement
public import TruthMines.Results.FourierTransport.Coupling
public import TruthMines.Results.MomentSlicing.PowerPlan

/-!
# Sum a bounded error over all geometric scales
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_decay scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport

open Finset

variable {s H x y K t : ℝ}

lemma interpolate_min (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (hu : t ≤ 1) :
    min x y ≤ x^t * y^(1-t) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h]
    refine le_trans (b := x^t * x^(1-t)) ?_
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le h (sub_nonneg.mpr hu)) (by positivity))
    rw [← Real.rpow_add hx,add_sub_cancel,Real.rpow_one]
  rw [min_eq_right h]
  refine le_trans (b := y^t * y^(1-t)) ?_
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy.le h ht.le) (by positivity))
  rw [← Real.rpow_add hy,add_sub_cancel,Real.rpow_one]

lemma scale_min_sum (hs : 1 < s) (hH : 1 ≤ H) (hy : 0 < y)
    (hlog : log (1/y) ≤ K * H) (N : ℕ) :
    (∑ i ∈ range N, min (scale (i+1)^s) y) ≤ exp K * H * y := by
  have hp := zero_lt_one.trans_le hH
  have hs' := zero_lt_one.trans hs
  have ht : 0 < H⁻¹ := by positivity
  have he : y^(1-H⁻¹) ≤ exp K * y := by
    rw [Real.rpow_sub hy,Real.rpow_one,div_eq_mul_inv,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hy.le
    rw [← Real.inv_rpow hy.le,Real.rpow_def_of_pos (by positivity),
      ← div_eq_mul_inv,Real.exp_le_exp,div_le_iff₀ hp]
    simpa only [one_div] using hlog
  let a := s*H⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hb (i : ℕ) : min (scale (i+1)^s) y ≤
      exp K * H * y * (scale i ^ a - scale (i+1)^a) := by
    have hr := scale_pos (i+1)
    have h := scale_decay ha i
    have hd : scale (i+1)^a ≤ H * (scale i ^ a - scale (i+1)^a) := by
      have hh : H⁻¹ ≤ a := le_mul_of_one_le_left ht.le hs.le
      rw [← inv_mul_le_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ scale (i+1)^a by positivity)]
    refine (interpolate_min (by positivity) hy ht (inv_le_one_of_one_le₀ hH)).trans ?_
    rw [← Real.rpow_mul hr.le]
    exact (mul_le_mul hd he (by positivity) (le_trans (by positivity) hd)).trans_eq (by ring)
  refine (sum_le_sum (s := range N) fun i _ => hb i).trans ?_
  rw [← Finset.mul_sum,Finset.sum_range_sub',show scale 0 = 1 by norm_num [scale],Real.one_rpow]
  exact mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (Real.rpow_nonneg (scale_pos _).le _))

end TruthMines.FourierCritical
