module

public import TruthMines.Results.BlackwellPulse.Finite

/-!
# Choosing the number of columns and rows

Write d = exp(−u). Take L = 2^m with m the floor of cu / ln 2
for fixed c in (0,1). Then t=m+1 rows suffice. The tag width r
is at most log₂ u + 4 and its cost dominates the reverse deficit.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pulse

open Finset Filter Real
open scoped Classical
open scoped Topology

theorem logtwo : 1/2 ≤ log 2 := by
  have hh := log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
  rw [log_div one_ne_zero (by norm_num),log_one] at hh
  linarith

theorem lg : 0 < log 2 := log_pos (by norm_num)

theorem eventually_linear (a b c : ℝ) (ha : 0 < a) :
    ∀ᶠ u : ℝ in atTop, b*log u+c ≤ a*u := by
  have hh : Tendsto (fun u : ℝ ↦ b*(log u/u) + c/u) atTop (𝓝 0) := by
    simpa using (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul b).add
      ((tendsto_const_nhds (x := c)).div_atTop (tendsto_id (α := ℝ)))
  filter_upwards [hh.eventually (gt_mem_nhds ha),eventually_gt_atTop (0:ℝ)] with u hu hp
  rw [← mul_div_assoc,← add_div] at hu
  exact ((div_lt_iff₀ hp).mp hu).le

def columns (c u : ℝ) := ⌊c*u/log 2⌋₊
def tag (u : ℝ) := ⌈log u/log 2⌉₊ + 3

theorem tag_upper {u : ℝ} (hu : 1 ≤ u) : (tag u : ℝ) ≤ log u/log 2 + 4 := by
  have hh := Nat.ceil_lt_add_one (div_nonneg (log_nonneg hu) lg.le)
  unfold tag
  push_cast
  linarith

theorem position_range {c u : ℝ} (hc : 0 < c) (hu : 1 ≤ u) :
    c*u-log 2 ≤ log (↑(2^columns c u : ℕ) : ℝ) ∧
      (↑(2^columns c u : ℕ) : ℝ) ≤ exp (c*u) := by
  have hp := zero_lt_one.trans_le hu
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,← log_le_log_iff (by positivity) (exp_pos _),
    log_pow,log_exp]
  constructor
  · have hh := (div_lt_iff₀ lg).mp (Nat.lt_floor_add_one (c*u/log 2))
    unfold columns
    linarith
  exact (le_div_iff₀ lg).mp (Nat.floor_le (div_nonneg (by positivity) lg.le))

private theorem rows_upper {c u : ℝ} (hc : 0 < c) (hc' : c < 1) (hu : 1 ≤ u) :
    ((columns c u+1:ℕ):ℝ) ≤ 3*u := by
  have hp := zero_lt_one.trans_le hu
  have hh : (columns c u:ℝ) ≤ c*u/log 2 := Nat.floor_le (div_nonneg (by positivity) lg.le)
  have he : c*u/log 2 ≤ 2*u := by
    rw [div_le_iff₀ lg]
    linarith only [mul_le_mul_of_nonneg_left logtwo hp.le,mul_le_mul_of_nonneg_right hc'.le hp.le]
  push_cast
  linarith

theorem tags_fit {c u : ℝ} (hc : 0 < c) (hc' : c < 1) (hu : 1 ≤ u) :
    2*(columns c u+1) ≤ 2^tag u := by
  have hh : u ≤ (2:ℝ)^⌈log u/log 2⌉₊ := by
    rw [← log_le_log_iff (zero_lt_one.trans_le hu) (by positivity),log_pow]
    exact (div_le_iff₀ lg).mp (Nat.le_ceil _)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,tag,pow_add]
  linarith only [hu,hh,rows_upper hc hc' hu]

private theorem time_bound {c u : ℝ} (hc : 0 < c) (hc' : c < 1) (hu : 1 ≤ u) :
    (duration (2^columns c u) (tag u) (columns c u+1):ℝ) ≤ 30*u^2*exp (c*u) := by
  have hp := zero_lt_one.trans_le hu
  have hm := (position_range hc hu).2
  have he := one_le_exp (show 0 ≤ c*u by positivity)
  have ht : (tag u : ℝ) ≤ 6*u := by
    have hh : log u/log 2 ≤ 2*u := by
      rw [div_le_iff₀ lg]
      linarith only [log_le_sub_one_of_pos hp,mul_le_mul_of_nonneg_left logtwo hp.le]
    linarith [tag_upper hu]
  rw [duration,Nat.cast_add,Nat.cast_mul,Nat.cast_add (2^columns c u) (tag u)]
  refine le_trans (add_le_add (mul_le_mul (rows_upper hc hc' hu) (add_le_add hm ht)
    (by positivity) (by positivity)) ht) ?_
  have h₀ : u ≤ u^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h₀ (exp_pos (c*u)).le,
    mul_le_mul_of_nonneg_left he (sq_nonneg u),h₀,mul_pos (sq_pos_of_pos hp) (exp_pos (c*u))]

theorem time_fits {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ u : ℝ in atTop,
      duration (2^columns c u) (tag u) (columns c u+1) * exp (-u) ≤ (tag u:ℝ)+2 := by
  filter_upwards [eventually_linear (1-c) 2 (log 30) (by linarith),
    eventually_ge_atTop (1:ℝ)] with u hh hu
  have hp := zero_lt_one.trans_le hu
  refine le_trans (mul_le_mul_of_nonneg_right (time_bound hc hc' hu) (exp_pos _).le) ?_
  refine le_trans ?_ (show (1:ℝ) ≤ (tag u:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) (tag u)])
  rw [← log_le_log_iff (by positivity) one_pos,log_one,
    log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_pow]
  push_cast
  linarith


end TruthMines.BMC.Pulse
