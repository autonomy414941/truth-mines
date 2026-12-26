module

public import TruthMines.Results.AdderRate.Certificate
public import TruthMines.Results.AdderRate.Logarithms

/-!
# From the polynomial signs to differential inequalities
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

namespace Data

open Poly

theorem upper_log (x : ℝ) : log 2 ≤ upper.val x := by
  norm_num [upper, val_frac]
  linarith [log_two_lt_d9]

theorem lower_log (x : ℝ) : lower.val x ≤ log 2 := by
  norm_num [lower, val_frac]
  linarith [log_two_gt_d9]

namespace Path

variable (f : Path) (x : ℝ)

def beta := f.p.val x/(1-f.p.val x)
def t := -log (1-f.p.val x)
def rate := f.V.val x + f.t x
def cost := f.B.val x + log (1+f.beta x*f.q.val x)

theorem val_q : f.q.val x = (1-f.R.val x)/2 := by
  norm_num [q, val_mul, val_sub, val_nat, val_frac]
  ring

theorem val_D :
    f.D.val x = (1-f.p.val x)*f.slope.val x + f.p.val x*f.nu.val x := by
  norm_num [D, val_add, val_mul, val_sub, val_nat]

theorem val_tax :
    f.tax.val x = f.w.val x - f.D.val x * f.lengthScale.val x * f.w.deriv.val x := by
  rw [tax, val_sub, val_mul, val_mul]

end Path

namespace Bounds

variable {f : Path} {x : ℝ} (h : Bounds f x)

include h

theorem complement : 0 < 1-f.p.val x := by linarith [h.p1]

theorem beta_nonneg : 0 ≤ f.beta x := div_nonneg h.p0 h.complement.le

theorem beta_mark : (1+f.beta x)*f.p.val x = f.beta x := by
  have := h.complement
  unfold Path.beta
  field_simp
  ring

theorem exp_t : exp (f.t x) = 1+f.beta x := by
  have hp := h.complement
  rw [Path.t, exp_neg, exp_log hp, Path.beta]
  field_simp
  ring

theorem q_pos : 0 < f.q.val x := by rw [Path.val_q]; linarith [h.r1]

theorem allowance : 2*exp (-f.nu.val x) ≤ exp (f.B.val x)*f.q.val x := by
  have hp := sub_pos.mpr (by linarith [h.r1] : f.R.val x < 1)
  have he : f.nu.val x = 2*upper.val x + highLog (f.R.val x) - f.B.val x := by
    norm_num [Path.nu, val_sub, val_add, val_mul, val_nat, val_hi]
  rw [← log_le_log_iff (by positivity) (mul_pos (exp_pos _) h.q_pos),
    log_mul (by norm_num) (by positivity), log_exp, log_mul (by positivity) h.q_pos.ne',
    log_exp, Path.val_q, log_div hp.ne' (by norm_num)]
  linarith only [he, upper_log x, log_lower h.r0 h.r1]

theorem field_bound :
    f.tax.val x * (1+2*f.beta x*f.q.val x*f.C.val x) ≤
      f.C.val x*(1+f.beta x*f.q.val x) := by
  have hh := h.room
  simp only [Path.headroom, val_sub, val_mul, val_add, val_nat, Nat.cast_ofNat, Nat.cast_one] at hh
  have hp := h.complement
  unfold Path.beta
  apply le_of_mul_le_mul_left _ hp
  field_simp
  linarith

theorem differential :
    f.cost x + f.D.val x*(1+f.lengthScale.val x*f.V.deriv.val x) ≤ f.rate x := by
  have hp := h.complement
  have hq := h.q_pos
  have hq' : 1-f.q.val x ≤ 3/4 := by rw [Path.val_q]; linarith [h.r1]
  have hl : 0 ≤ 1-f.q.val x := by rw [Path.val_q]; linarith [h.r0]
  have hs : f.p.val x*(1-f.q.val x) ≤ 1/2 :=
    (mul_le_mul h.p1 hq' hl (by norm_num)).trans (by norm_num)
  have ht := log_upper (mul_nonneg h.p0 hl) hs
  have he : 1+f.beta x*f.q.val x = (1-f.p.val x*(1-f.q.val x))/(1-f.p.val x) := by
    unfold Path.beta
    field_simp
    ring
  have hh := h.gap
  simp only [Path.gap, val_sub, val_mul, val_add, val_lo, val_nat, Nat.cast_one] at hh
  rw [Path.cost, Path.rate, Path.t, he, log_div (by linarith) hp.ne']
  linarith only [hh,ht]

end Bounds

end Data

end TruthMines.Results.AdderRate
