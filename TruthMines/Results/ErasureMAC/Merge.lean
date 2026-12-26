module

public import TruthMines.Results.ErasureMAC.Powers

/-!
# Strict entropy improvement by merging the two lightest letters
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureMAC

open Finset Function Real
open scoped Classical

variable {x y R : ℝ} {s : ℕ}

def loss (s : ℕ) (x y : ℝ) :=
  s * (x^s * (log (x+y)-log x) + y^s * (log (x+y)-log y))

def Better (s : ℕ) (x y R : ℝ) : Prop :=
  negMulLog (R+((x+y)^s-x^s-y^s)) + negMulLog (x^s) + negMulLog (y^s) <
    negMulLog R + negMulLog ((x+y)^s)

theorem criterion (hx : 0 < x) (hy : 0 < y) (hr : 0 < R) (hs : 2 ≤ s)
    (hl : loss s x y < ((x+y)^s-x^s-y^s) * (1+log R-log ((x+y)^s))) :
    Better s x y R := by
  have hd : 0 ≤ (x+y)^s-x^s-y^s := by linarith [pow_add_pow_le hx.le hy.le (show s ≠ 0 by omega)]
  have he := tangent (add_nonneg hr.le hd) hr
  unfold Better
  refine lt_of_le_of_lt (add_le_add_left (add_le_add_left he _) _) ?_
  unfold loss at hl
  simp only [negMulLog_def,log_pow] at hl ⊢
  linarith

theorem loss_many (hx : 0 < x) (hy : 0 < y) (hs : 3 ≤ s) :
    loss s x y ≤ (x+y)^s-x^s-y^s := by
  have h {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
      u^s * (log (u+v)-log u) ≤ u^(s-1)*v := by
    have hh := scaled_linear hu (add_pos hu hv)
    rw [← show u^(s-1)*u=u^s by rw [← pow_succ,Nat.sub_add_cancel (by omega)],mul_assoc]
    simpa using mul_le_mul_of_nonneg_left hh (pow_nonneg hu.le (s-1))
  have hyx := h hy hx
  rw [add_comm y x] at hyx
  unfold loss
  refine (mul_le_mul_of_nonneg_left (add_le_add (h hx hy) hyx) (Nat.cast_nonneg _)).trans ?_
  linarith [minority hx.le hy.le hs]

theorem merge_many (hx : 0 < x) (hy : 0 < y) (hs : 3 ≤ s) (hr : (x+y)^s < R) :
    Better s x y R := by
  have hp := pow_pos (add_pos hx hy) s
  apply criterion hx hy (hp.trans hr) (by omega)
  refine (loss_many hx hy hs).trans_lt (lt_mul_of_one_lt_right ?_ ?_)
  · have hh : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
    linarith [minority hx.le hy.le hs, show 0 < (s:ℝ)*(x^(s-1)*y+y^(s-1)*x) by positivity]
  · linarith [log_lt_log hp hr]

theorem loss_two (hx : 0 < x) (hy : 0 < y) : loss 2 x y ≤ 3*x*y := by
  have h1 := mul_le_mul_of_nonneg_left (scaled_quadratic hx (le_add_of_nonneg_right hy.le)) hx.le
  have h2 := mul_le_mul_of_nonneg_left (scaled_quadratic hy (le_add_of_nonneg_left hx.le)) hy.le
  apply le_of_mul_le_mul_left _ (add_pos hx hy)
  unfold loss
  push_cast
  linarith

theorem merge_two (hx : 0 < x) (hy : 0 < y) (hr : 2*(x+y)^2 ≤ R) :
    Better 2 x y R := by
  have hp := sq_pos_of_pos (add_pos hx hy)
  have he := log_le_log (by positivity) hr
  rw [log_mul (by norm_num) hp.ne'] at he
  apply criterion hx hy (by linarith) le_rfl
  refine (loss_two hx hy).trans_lt ?_
  have hi := mul_lt_mul_of_pos_left
    (show (3:ℝ)/2 < 1+log R-log ((x+y)^2) by linarith [log_two_lower])
    (show 0 < 2*x*y by positivity)
  linarith

end TruthMines.Results.ErasureMAC
