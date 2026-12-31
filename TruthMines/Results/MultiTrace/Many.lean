module

public import TruthMines.Results.MultiTrace.Order

/-!
# Exponential decay of the order loss
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

open Filter Topology

variable {t : ℕ}

namespace Parameter

variable (p : Parameter)

lemma base_gt : p.d < (Parameter.base p) := by
  unfold base
  nlinarith only [mul_pos p.pos (sub_pos.mpr p.lt)]

lemma base_pos : 0 < (Parameter.base p) := p.pos.trans (Parameter.base_gt p)

lemma base_lt : (Parameter.base p) < 1 := by
  unfold base
  nlinarith only [sq_pos_of_pos (sub_pos.mpr p.lt)]

lemma rem_pos : 0 < (Parameter.remainder p) :=
  add_pos p.pos (mul_pos (sub_pos.mpr p.lt) (pow_pos p.pos _))

lemma rem_lt : (Parameter.remainder p) < (Parameter.base p) := by
  unfold remainder base
  linarith only [mul_pos p.pos (sq_pos_of_pos (sub_pos.mpr p.lt))]

lemma adjacent_pos (ht : 2 ≤ t) : 0 < (Parameter.adjacent p) t := by
  have he (m : ℕ) (hm : 2 ≤ m) : 2 < (2-p.d)^m + p.d^m := by
    induction m, hm using Nat.le_induction with
    | base => linarith only [sq_pos_of_pos (sub_pos.mpr p.lt)]
    | succ k _ ih =>
      rw [pow_succ,pow_succ]
      have hh := pow_le_pow_left₀ p.pos.le (show p.d ≤ 2-p.d by linarith [p.lt]) k
      linarith only [ih,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr p.lt.le)]
  apply div_pos _ ((Parameter.survives p) (by omega))
  rw [base,mul_pow]
  linarith only [mul_lt_mul_of_pos_left (he t ht) (pow_pos p.pos t)]

theorem strict_loss (ht : 2 ≤ t) : -noise (p.d^t) < (Parameter.loss p) t :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (log_pos (by norm_num)) ((Parameter.adjacent_pos p) ht)))
    ((Parameter.loss_bounds p) (by omega : 0 < t)).1

lemma mask_small :
    Tendsto (fun t : ℕ => -noise (p.d^t) / (Parameter.base p)^t) atTop (𝓝 0) := by
  have hr := (div_pos p.pos (Parameter.base_pos p)).le
  have hl := (div_lt_one (Parameter.base_pos p)).mpr (Parameter.base_gt p)
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one hr hl
  have h₁ := tendsto_self_mul_const_pow_of_lt_one hr hl
  have hu := h₀.sub (h₁.mul_const (log p.d))
  rw [zero_mul,sub_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have ha := pow_pos p.pos n
    have hb := (Parameter.survives p) hn
    change 0 ≤ -noise _ / _
    apply div_nonneg _ (pow_pos (Parameter.base_pos p) n).le
    rw [noise,phi,phi]
    exact neg_nonneg.mpr (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos ha.le (log_nonpos ha.le (sub_pos.mp hb).le))
      (mul_nonpos_of_nonneg_of_nonpos hb.le (log_nonpos hb.le (sub_le_self _ ha.le))))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hb := (Parameter.survives p) hn
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hb)) hb.le
  rw [log_inv,mul_sub,mul_inv_cancel₀ hb.ne',mul_one] at hh
  rw [noise,phi,phi,log_pow,div_pow]
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right hh (inv_pos.mpr (pow_pos (Parameter.base_pos p) n)).le]

lemma adjacent_limit :
    Tendsto (fun t : ℕ => (Parameter.adjacent p) t / (Parameter.base p)^t) atTop (𝓝 1) := by
  have hd := tendsto_pow_atTop_nhds_zero_of_lt_one p.pos.le p.lt
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos p.pos (Parameter.base_pos p)).le
    ((div_lt_one (Parameter.base_pos p)).mpr (Parameter.base_gt p))
  have he := (((tendsto_const_nhds (x := (1:ℝ))).sub (hr.const_mul 2)).add
    (hr.mul hd)).div ((tendsto_const_nhds (x := (1:ℝ))).sub hd) (by norm_num)
  norm_num at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hb := (Parameter.survives p) hn
  have hp := (Parameter.base_pos p)
  rw [Pi.div_apply,div_pow,adjacent]
  field_simp

theorem many_limit :
    Tendsto (fun t : ℕ => (Parameter.loss p) t / (Parameter.base p)^t) atTop (𝓝 (log 2)) := by
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos (Parameter.rem_pos p) (Parameter.base_pos p)).le
    ((div_lt_one (Parameter.base_pos p)).mpr (Parameter.rem_lt p))
  have hl := (Parameter.mask_small p).add ((Parameter.adjacent_limit p).const_mul (log 2))
  have hu := (Parameter.mask_small p).add (((Parameter.adjacent_limit p).add (hr.div_const (1-p.d))).const_mul (log 2))
  simp only [zero_div,add_zero,mul_one,zero_add] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hh := div_le_div_of_nonneg_right ((Parameter.loss_bounds p) hn).1 (pow_pos (Parameter.base_pos p) n).le
    simpa only [add_div,mul_div_assoc] using hh
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh := div_le_div_of_nonneg_right ((Parameter.loss_bounds p) hn).2 (pow_pos (Parameter.base_pos p) n).le
  rw [div_pow]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

end Parameter

end

end TruthMines.Results.MultiTrace
