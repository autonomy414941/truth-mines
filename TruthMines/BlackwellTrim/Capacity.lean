module

public import TruthMines.BlackwellTrim.Budget

/-!
# An improved symmetric zero-error rate for the binary multiplying channel

The unique root above one of x³ − 3x + 1 = 0 gives the rate
log₂ x, approximately 0.6154999996 bits per use in each direction.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Payload.Trim

open Finset Real Feedback
open scoped Classical BigOperators

open TruthMines.Sandglass.Grid

private theorem monotone {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x^3 - 3*x ≤ y^3 - 3*y := by
  have hh : 0 ≤ y^2+x*y+x^2-3 := by nlinarith
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) hh]

/-- Fixed-length, zero-error exchange with noiseless feedback.
The cubic is increasing for x at least one. -/
theorem early_disclosure_lower :
    let x := exp (zeroErrorCapacity * log 2)
    3*x ≤ x^3 + 1 := by
  have hx : 1 ≤ exp best := one_le_exp (by linarith only [best_lower,log_two])
  have he := (log_le_iff_le_exp (by positivity)).mp upgrade
  let p := exp best + (1 - exp (-best))
  have hp : 0 < p := by
    have hh := exp_le_one_iff.mpr (show -best ≤ 0 by linarith only [best_lower,log_two])
    unfold p
    linarith only [hx,hh]
  have hi : exp (-cost best) * p = 1 := by
    rw [exp_neg,cost,exp_log hp,inv_mul_cancel₀ hp.ne']
  have hh : p+1 ≤ exp best * p := by
    linarith only [mul_le_mul_of_nonneg_right he hp.le,hi]
  have hm := mul_le_mul_of_nonneg_left hh (exp_pos best).le
  have hg : exp best * p = (exp best)^2 + exp best - 1 := by
    unfold p
    have h : exp best * exp (-best) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    linarith only [h]
  rw [mul_add,mul_one,hg] at hm
  dsimp only
  linarith only [hm,monotone hx (exp_le_exp.mpr best_upper)]

theorem zero_error_lower : 0.6154999 ≤ zeroErrorCapacity := by
  have hx : 1 ≤ exp (zeroErrorCapacity * log 2) :=
    one_le_exp (by linarith only [best_lower,best_upper,log_two])
  have hh : 153208888/100000000 ≤ exp (zeroErrorCapacity * log 2) := by
    by_contra! h
    have hc := early_disclosure_lower
    dsimp only at hc
    linarith only [hc,monotone hx h.le]
  have hl := log_lower (n := 153208888) (d := 100000000) (x := 426632080) (by decide +kernel)
  have hu := log_upper (n := 2) (d := 1) (x := 693147190) (by decide +kernel)
  norm_num [Sandglass.Grid.val,scale] at hl hu
  have hg := (log_le_iff_le_exp (by norm_num)).mpr hh
  norm_num at hg
  apply le_of_mul_le_mul_right _ log_two
  linarith

end TruthMines.BMC.Payload.Trim
