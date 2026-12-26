module

public import TruthMines.Results.MultiTrace.Order

/-!
# Exponential decay of the order loss
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

open Filter Topology

variable {t : ℕ}

namespace Parameter

variable (p : Parameter)

lemma base_gt : p.d < p.base := by
  unfold base
  nlinarith only [mul_pos p.pos (sub_pos.mpr p.lt)]

lemma base_pos : 0 < p.base := p.pos.trans p.base_gt

lemma base_lt : p.base < 1 := by
  unfold base
  nlinarith only [sq_pos_of_pos (sub_pos.mpr p.lt)]

lemma rem_pos : 0 < p.remainder :=
  add_pos p.pos (mul_pos (sub_pos.mpr p.lt) (pow_pos p.pos _))

lemma rem_lt : p.remainder < p.base := by
  unfold remainder base
  linarith only [mul_pos p.pos (sq_pos_of_pos (sub_pos.mpr p.lt))]

lemma adjacent_pos (ht : 2 ≤ t) : 0 < p.adjacent t := by
  have he (m : ℕ) (hm : 2 ≤ m) : 2 < (2-p.d)^m + p.d^m := by
    induction m, hm using Nat.le_induction with
    | base => linarith only [sq_pos_of_pos (sub_pos.mpr p.lt)]
    | succ k _ ih =>
      rw [pow_succ,pow_succ]
      have hh := pow_le_pow_left₀ p.pos.le (show p.d ≤ 2-p.d by linarith [p.lt]) k
      linarith only [ih,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr p.lt.le)]
  apply div_pos _ (p.survives (by omega))
  rw [base,mul_pow]
  linarith only [mul_lt_mul_of_pos_left (he t ht) (pow_pos p.pos t)]

theorem strict_loss (ht : 2 ≤ t) : -noise (p.d^t) < p.loss t :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (log_pos (by norm_num)) (p.adjacent_pos ht)))
    (p.loss_bounds (by omega : 0 < t)).1

lemma mask_small :
    Tendsto (fun t : ℕ => -noise (p.d^t) / p.base^t) atTop (𝓝 0) := by
  have hr := (div_pos p.pos p.base_pos).le
  have hl := (div_lt_one p.base_pos).mpr p.base_gt
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one hr hl
  have h₁ := tendsto_self_mul_const_pow_of_lt_one hr hl
  have hu := h₀.sub (h₁.mul_const (log p.d))
  rw [zero_mul,sub_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have ha := pow_pos p.pos n
    have hb := p.survives hn
    change 0 ≤ -noise _ / _
    apply div_nonneg _ (pow_pos p.base_pos n).le
    rw [noise,phi,phi]
    exact neg_nonneg.mpr (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos ha.le (log_nonpos ha.le (sub_pos.mp hb).le))
      (mul_nonpos_of_nonneg_of_nonpos hb.le (log_nonpos hb.le (sub_le_self _ ha.le))))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hb := p.survives hn
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hb)) hb.le
  rw [log_inv,mul_sub,mul_inv_cancel₀ hb.ne',mul_one] at hh
  rw [noise,phi,phi,log_pow,div_pow]
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right hh (inv_pos.mpr (pow_pos p.base_pos n)).le]

lemma adjacent_limit :
    Tendsto (fun t : ℕ => p.adjacent t / p.base^t) atTop (𝓝 1) := by
  have hd := tendsto_pow_atTop_nhds_zero_of_lt_one p.pos.le p.lt
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos p.pos p.base_pos).le
    ((div_lt_one p.base_pos).mpr p.base_gt)
  have he := (((tendsto_const_nhds (x := (1:ℝ))).sub (hr.const_mul 2)).add
    (hr.mul hd)).div ((tendsto_const_nhds (x := (1:ℝ))).sub hd) (by norm_num)
  norm_num at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hb := p.survives hn
  have hp := p.base_pos
  rw [Pi.div_apply,div_pow,adjacent]
  field_simp

theorem many_limit :
    Tendsto (fun t : ℕ => p.loss t / p.base^t) atTop (𝓝 (log 2)) := by
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos p.rem_pos p.base_pos).le
    ((div_lt_one p.base_pos).mpr p.rem_lt)
  have hl := p.mask_small.add (p.adjacent_limit.const_mul (log 2))
  have hu := p.mask_small.add ((p.adjacent_limit.add (hr.div_const (1-p.d))).const_mul (log 2))
  simp only [zero_div,add_zero,mul_one,zero_add] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hh := div_le_div_of_nonneg_right (p.loss_bounds hn).1 (pow_pos p.base_pos n).le
    simpa only [add_div,mul_div_assoc] using hh
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh := div_le_div_of_nonneg_right (p.loss_bounds hn).2 (pow_pos p.base_pos n).le
  rw [div_pow]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

end Parameter

end

end TruthMines.Results.MultiTrace
