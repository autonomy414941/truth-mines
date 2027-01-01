module

public import TruthMines.Results.SlicingSharpness.PlanLower

/-!
# Converting the number of radii into a logarithmic factor
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {S a q B : ℝ} {N : ℕ}

lemma level_decay (m : ℕ) (hq : 1 < q) (B : ℝ) :
    Tendsto (fun N : ℕ => B * (N:ℝ) * level m q N) atTop (𝓝 0) := by
  have ht := tendsto_self_mul_const_pow_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (by linarith : 1-q < 0))
  have he (N : ℕ) : B * (N:ℝ) * level m q N =
      B * fraction m^(m+1) * (N * ((2:ℝ)^(1-q))^N) := by
    rw [level,radius,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (N:ℝ) (1-q),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    ring
  simpa only [he,mul_zero] using ht.const_mul (B * fraction m^(m+1))

def upper (B q : ℝ) := B * (2:ℝ)^(q-1)

lemma upper_pos (q : ℝ) (hB : 0 < B) : 0 < upper B q := by unfold upper; positivity

lemma bracket (m : ℕ) (hq : 1 < q) (hB : 0 < B) (hS : 0 < S)
    (hu : S < B * level m q 1) :
    ∃ N : ℕ, 0 < N ∧ B * (N:ℝ) * level m q N ≤ S ∧ S ≤ upper B q * N * level m q N := by
  have he : ∃ n : ℕ, 0 < n ∧ B * (n:ℝ) * level m q n ≤ S :=
    ((eventually_gt_atTop (0:ℕ)).and
      ((level_decay m hq B).eventually (ge_mem_nhds hS))).exists
  obtain ⟨hn,hs⟩ := Nat.find_spec he
  refine ⟨Nat.find he,hn,hs,?_⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hk' : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hk,hz,Nat.cast_one,mul_one] at hs
    exact hu.not_ge hs
  have hl : S < B * (k:ℝ) * level m q k :=
    lt_of_not_ge (fun ha => Nat.find_min he (show k < Nat.find he by omega) ⟨hk',ha⟩)
  have hc : (2:ℝ)^(q-1) * level m q (k+1) = level m q k := by
    rw [level,level,radius,radius,pow_succ (2:ℝ) k,Real.mul_rpow (by positivity) (by norm_num),
      show 1-q = -(q-1) by ring,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  rw [hk,upper,mul_right_comm B, mul_assoc (B*_ : ℝ),hc]
  exact hl.le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by push_cast; linarith) hB.le) (level_pos ..).le)

def logSlope (m : ℕ) (q B : ℝ) :=
  1 + |log B| + |((m:ℝ)+1) * log (fraction m)| + |(1-q)*log 2|

lemma logSlope_pos (m : ℕ) (q B : ℝ) : 0 < logSlope m q B := by
  unfold logSlope
  positivity

private lemma level_log (m : ℕ) (q : ℝ) (hB : 0 < B) (hN : 0 < N) :
    -log (B * (N:ℝ) * level m q N) ≤ logSlope m q B * N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hf := fraction_pos m
  have hr := radius_pos' N
  rw [Real.log_mul (by positivity) (level_pos ..).ne',Real.log_mul hB.ne' (by positivity),
    level,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_rpow (radius_pos' _),radius,Real.log_pow,Nat.cast_succ,logSlope]
  have hw : 0 ≤ 1 + |log B| + |((m:ℝ)+1) * log (fraction m)| :=
    by positivity
  linarith [Real.log_nonneg hn,le_mul_of_one_le_right hw hn,neg_le_abs (log B),
    neg_le_abs (((m:ℝ)+1)*log (fraction m)),mul_le_mul_of_nonneg_right
      (neg_le_abs ((1-q)*log 2)) (by positivity : 0 ≤ (N:ℝ))]

theorem loss_bound (m : ℕ) (q : ℝ) (hB : 0 < B) (ha : 0 < a) (hu : a < 1)
    (hN : 0 < N) (hS : 0 < S) (ht : S ≤ 1)
    (hl : B*N*level m q N ≤ S) (hs : S ≤ upper B q * N * level m q N) :
    S ^ a * log (1/S) ^ (1-a) ≤
      upper B q ^ a * logSlope m q B ^ (1-a) * N * level m q N ^ a := by
  have hm := logSlope_pos m q B
  have hv := level_pos m q N
  have hp := upper_pos q hB
  have h : log (1/S) ≤ logSlope m q B * N := by
    rw [one_div,log_inv]
    exact (neg_le_neg (Real.log_le_log (by positivity) hl)).trans (level_log m q hB hN)
  have hh := Real.log_nonneg ((one_le_div hS).mpr ht)
  refine (mul_le_mul (Real.rpow_le_rpow hS.le hs ha.le)
    (Real.rpow_le_rpow hh h (sub_pos.mpr hu).le) (Real.rpow_nonneg hh _)
      (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hv.le,Real.mul_rpow hp.le (by positivity),
    Real.mul_rpow hm.le (by positivity)]
  have he : (N:ℝ)^a * (N:ℝ)^(1-a) = N := by
    rw [← Real.rpow_add (by positivity),add_sub_cancel,Real.rpow_one]
  conv_rhs => rw [← he]
  ring

end TruthMines.SlicingSharpness
