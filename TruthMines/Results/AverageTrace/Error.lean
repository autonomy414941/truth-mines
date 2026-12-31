module

public import TruthMines.Results.AverageTrace.Reduction

/-!
# Error estimates for the reduction
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real

variable {p : Parameter} {s n m : ℕ}

lemma power_exp (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    a ^ n ≤ exp (n*a) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ ha (by linarith [add_one_le_exp a]) _

lemma slack (hs : 32 ≤ (s:ℝ)) : 32 ≤ exp s := by linarith [add_one_le_exp s]

lemma precision_cost (hs : 32 ≤ (s:ℝ)) (hm : m ≤ s) :
    exp (-5*(s:ℝ)) ≤ gap m / 32 := by
  have he : (4:ℝ)^m ≤ exp (4*s) := by
    refine (power_exp _ (by norm_num) _).trans (exp_le_exp.mpr ?_)
    linarith [(Nat.cast_le (α := ℝ)).mpr hm]
  unfold gap
  rw [le_div_iff₀ (by norm_num),← one_div,le_div_iff₀ (by positivity)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (slack hs) (exp_pos _).le) he
    (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← exp_add,show -5*(s:ℝ)+s+4*s = 0 by ring,exp_zero]

lemma plus_two (hs : 32 ≤ (s:ℝ)) (hn : (n:ℝ) ≤ 2*exp s) :
    (n:ℝ)+2 ≤ exp (2*s) := by
  rw [two_mul,exp_add]
  nlinarith [slack hs]

lemma mask_factor (hs : 32 ≤ (s:ℝ)) :
    ((s:ℝ)^2+1)*2 ≤ exp (4*s) := by
  have h : (s:ℝ)^2 + 1 ≤ exp (2*s) := by
    rw [two_mul,exp_add]
    nlinarith [add_one_le_exp s]
  rw [show (4:ℝ)*s = 2*s+2*s by ring,exp_add]
  exact mul_le_mul h (by linarith [add_one_le_exp (2*s)]) (by norm_num) (exp_pos _).le

lemma add_exp {a b r : ℝ} (hs : 32 ≤ (s:ℝ)) (ha : a ≤ exp r) (hb : b ≤ exp r) :
    a + b ≤ exp (r+s) := by
  rw [exp_add]
  refine (add_le_add ha hb).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [slack hs]) (exp_pos _).le

namespace Scale

variable (q : Scale p)

lemma errors (hs : 32 ≤ (s:ℝ)) (hn : (↑(2*q.D+n:ℕ):ℝ) ≤ 2*exp s) (hm : q.m ≤ s)
    (hc : q.b.maskError q.k ≤ exp (-20*(s:ℝ)))
    (hf : q.b.scoreError q.k ≤ exp (-24*(s:ℝ)))
    {t : ℕ} (ht : q.testError n t ≤ exp (-4*(s:ℝ))) :
    q.error n t ≤ exp (-(s:ℝ)) := by
  have hu := plus_two hs hn
  have hp : q.b.missBound q.k (2*q.D+n) ≤ exp (-19*(s:ℝ)) := by
    unfold Marker.missBound
    rw [show -19*(s:ℝ) = -20*s+s by ring]
    apply add_exp hs hc
    refine (mul_le_mul hu hf (exp_pos _).le (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith
  have hq : q.b.missBound q.k (2*q.D+n) / q.eta ≤ exp (-14*(s:ℝ)) := by
    rw [div_le_iff₀ q.eta_pos]
    refine hp.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (precision_cost hs hm) (exp_pos _).le)
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  refine (add_exp hs (r := -4*(s:ℝ)) ?_ ht).trans (exp_le_exp.mpr (by linarith))
  have hr : 0 ≤ q.b.missBound q.k (2*q.D+n) / q.eta := by
    unfold Marker.missBound Marker.maskError Marker.scoreError eta gap
    positivity
  refine (mul_le_mul (by linarith : (↑(2*q.D+n:ℕ):ℝ)+1 ≤ exp (2*s)) hq hr (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

end Scale

end

end TruthMines.Results.AverageTrace
