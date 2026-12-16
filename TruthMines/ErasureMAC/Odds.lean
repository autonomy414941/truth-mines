module

public import TruthMines.ErasureMAC.Triangle

/-!
# A monotone logarithmic expression for the heavier binary probability
-/

@[expose] public section

noncomputable section

namespace TruthMines.ErasureMAC

open Finset Function Real
open scoped Classical

variable {x r : ℝ} {m : ℕ}

def middle (m : ℕ) (x : ℝ) :=
  log x + log (x/(1-x)) / ((x/(1-x))^m - 1)

theorem odds_gt (hx : 1/2 < x) (hu : x < 1) : 1 < x/(1-x) :=
  (one_lt_div (by linarith)).mpr (by linarith)

theorem odds_power (hx : 1/2 < x) (hu : x < 1) (hm : 1 ≤ m) :
    1 < (x/(1-x))^m := one_lt_pow₀ (odds_gt hx hu) (by omega)

theorem entropy_root (hr : 1 < r) :
    r * log r - r + 1 ≤ (√r-1)*(r-1) := by
  have hp := zero_lt_one.trans hr
  have hq := sqrt_pos.mpr hp
  have hh := scaled_quadratic zero_lt_one (one_le_sqrt.mpr hr.le)
  rw [log_one,log_sqrt hp.le,sq_sqrt hp.le] at hh
  have hi := mul_le_mul_of_nonneg_left hh hq.le
  linarith [sq_sqrt hp.le,congrArg (fun t ↦ t * log r) (sq_sqrt hp.le)]

theorem quotient_estimate (hx : 1/2 < x) (hu : x < 1) (hm : 2 ≤ m)
    (he : r = (x/(1-x))^m) :
    r * log r - r + 1 ≤ (1-x)*(r-1)^2 := by
  have hr : 1 < r := he.symm ▸ odds_power hx hu (show 1 ≤ m by omega)
  have hy : 0 < 1-x := by linarith
  have ht : x/(1-x) ≤ √r := by
    refine le_sqrt_of_sq_le ?_
    rw [he]
    exact pow_le_pow_right₀ (odds_gt hx hu).le hm
  have hv := (div_le_iff₀ hy).mp ht
  have ha : 1 ≤ (1-x)*(√r+1) := by linarith
  have hb : 0 ≤ √r-1 := sub_nonneg.mpr (le_sqrt_of_sq_le (by simpa using hr.le))
  have hi : √r-1 ≤ (1-x)*(r-1) := by
    have hk : (√r+1)*(√r-1) = r-1 := by linarith [sq_sqrt (zero_lt_one.trans hr).le]
    rw [← hk,← mul_assoc]
    exact le_mul_of_one_le_left hb ha
  exact (entropy_root hr).trans ((mul_le_mul_of_nonneg_right hi (by linarith :
    0 ≤ r-1)).trans_eq (by ring))

def midDeriv (m : ℕ) (x : ℝ) :=
  let r := (x/(1-x))^m
  ((1-x)*(r-1)^2 - (r*log r-r+1)) / (x*(1-x)*(r-1)^2)

theorem middle_deriv (hx : 1/2 < x) (hu : x < 1) (hm : 2 ≤ m) :
    HasDerivAt (middle m) (midDeriv m x) x := by
  have hp : 0 < x := by linarith
  have hy : 0 < 1-x := by linarith
  have hr : 1 < (x/(1-x))^m := odds_power hx hu (by omega)
  have hv : HasDerivAt (fun t ↦ t/(1-t)) (1/(1-x)^2) x := by
    convert (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_sub 1) hy.ne' using 1
    ring
  have he := ((hasDerivAt_id' x).log hp.ne').add ((hv.log (div_pos hp hy).ne').div
    ((hv.pow m).sub_const 1) (sub_ne_zero.mpr hr.ne'))
  convert he using 1
  · funext y
    simp [middle]
  unfold midDeriv
  simp only [Pi.pow_apply]
  rw [log_pow, show (x/(1-x))^(m-1) = (x/(1-x))^m / (x/(1-x)) by
    rw [eq_div_iff (div_pos hp hy).ne',← pow_succ,Nat.sub_add_cancel (by omega)]]
  have hn := sub_ne_zero.mpr hr.ne'
  field_simp
  ring

theorem middle_mono (hm : 2 ≤ m) : MonotoneOn (middle m) (Set.Ioo (1/2) 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
    (f' := midDeriv m) (fun x hx ↦ (middle_deriv hx.1 hx.2 hm).continuousAt.continuousWithinAt)
    ?_ ?_ <;> rw [isOpen_Ioo.interior_eq]
  · exact fun x hx ↦ (middle_deriv hx.1 hx.2 hm).hasDerivWithinAt
  intro x hx
  have hp : 0 < x := by linarith [hx.1]
  have hy : 0 < 1-x := by linarith [hx.2]
  exact div_nonneg (sub_nonneg.mpr (quotient_estimate hx.1 hx.2 hm rfl)) (by positivity)

end TruthMines.ErasureMAC
