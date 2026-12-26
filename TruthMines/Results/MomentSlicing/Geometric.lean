module

public import TruthMines.Results.MomentSlicing.Statement
public import TruthMines.Results.MomentSlicing.Limited

/-!
# Summing the normalized prices of a distance threshold
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.Core.TransportDual TruthMines.WeakSlicing

open Finset

variable {k m : ℕ} {a s t r q : ℝ}

lemma target_compare (hk : 0 < k) (ht : 0 < t) (h0 : 0 ≤ a) (ha : a ≤ s-1) (hb : a ≤ (k:ℝ)+2-s)
    (hr : 0 < r) :
    (target hk ht).cost r / r^s ≤ t^(k+1)/t^s * min (t^a/r^a) (r^a/t^a) := by
  rw [← Real.div_rpow ht.le hr.le,← Real.div_rpow hr.le ht.le]
  rcases le_total t r with h|h
  · have hl := (div_le_one hr).mpr h
    have hu := (one_le_div ht).mpr h
    refine (target_large hk ht hr).trans (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity))
    · exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hl ha
    exact (Real.rpow_le_rpow_of_exponent_ge (by positivity) hl ha).trans
      (Real.rpow_le_rpow (by positivity) (hl.trans hu) h0)
  have hl := (div_le_one ht).mpr h
  have hu := (one_le_div hr).mpr h
  refine (target_small hk ht hr).trans (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_ge (by positivity) hl hb).trans
      (Real.rpow_le_rpow (by positivity) (hl.trans hu) h0)
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hl hb

lemma scale_decay (ha : 0 < a) (i : ℕ) :
    (1+a) * (scale (i+1))^a ≤ (scale i)^a := by
  have hi := scale_pos (i+1)
  have he : 1 ≤ log 256 := by
    rw [show (256:ℝ) = 2^8 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  rw [← scale_step i,Real.mul_rpow (by norm_num) hi.le, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 256)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (by linarith [mul_le_mul_of_nonneg_right he ha.le] :
    1+a ≤ log 256 * a + 1).trans (Real.add_one_le_exp _)

lemma loss_ge (hq : 1 < q) : 1 ≤ lossFactor q := (one_le_div (by linarith : 0 < q-1)).mpr (by linarith)

lemma target_funded (hq : 1 < q) (hs : (q-1)/(q+1) ≤ s-1) (hk : 0 < k) (hc : s ≤ k)
    (ht : 0 < t) : Funded s (t^(k+1)/t^s * (4 * lossFactor q)) (target hk ht).cost := by
  let a := (q-1)/(q+1)
  have ha : 0 < a := div_pos (by linarith) (by linarith)
  have hb : a ≤ 1 := (div_le_one (by linarith : 0 < q+1)).mpr (by linarith)
  change a ≤ s-1 at hs
  have hl : 2 * (1+a) / a = 4 * lossFactor q := by
    have := sub_pos.mpr hq
    unfold a lossFactor
    field_simp
    ring
  intro N
  refine (sum_le_sum (s := range (N+1)) (fun i _ =>
    target_compare hk ht ha.le hs (by linarith) (scale_pos (i+1)))).trans ?_
  rw [← Finset.mul_sum,← hl]
  exact mul_le_mul_of_nonneg_left (Profile.geometric_total (by positivity) ha
    (fun i => scale (i+1) ^ a) (fun i => Real.rpow_pos_of_pos (scale_pos _) _)
    (fun i => scale_decay ha (i+1)) N) (by positivity)

lemma critical_gap (hm : 0 < m) (hq : 1 < q) : (q-1)/(q+1) ≤ critical m q-1 := by
  have hq' : 0 < q := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold critical radiusPower
  have : 0 < q+(m:ℝ) := by linarith
  field_simp
  linarith [mul_nonneg (sub_nonneg.mpr hm') (mul_nonneg hq'.le (sub_nonneg.mpr hq.le))]

end TruthMines.MomentSlicing
