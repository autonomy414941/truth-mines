module

public import TruthMines.Results.FractionalDP.Threshold

/-!
# Admissible rates and the guaranteed density
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.FractionalDP

open Real

variable {t d : ℕ} {X L : ℝ}

private theorem price (t : ℕ) (hx : 128 ≤ X) (L : ℝ) :
    2*cutoff t X*(2*L) ≤ 4*cutoff t X*L*X^t*((2/X)/2)^t := by
  have x : 0 < X := by linarith
  rw [mul_assoc (4*cutoff t X*L), ← mul_pow, show X*(2/X/2) = 1 by field_simp, one_pow]
  exact le_of_eq (by ring)

private theorem below_cap (hx : 128 ≤ X) (hd : 0 < d)
    (level : L = log d - ((2*t+6 : ℕ) : ℝ)*log X) (hl : 0 < L)
    (hlx : 2*L ≤ X) :
    L/(2*d) * exp ((1+2*cutoff t X)*L) ≤ cutoff t X := by
  have x : 0 < X := by linarith
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have extra : 2*cutoff t X * L ≤ log X := by
    refine le_trans ?_ (log_lb hx)
    calc
      _ ≤ 1/X^3 * X := by
        rw [mul_right_comm, mul_comm (1/X^3)]
        exact mul_le_mul hlx (small_cutoff _ hx) (cutoff_pos _ hx).le x.le
      _ ≤ 1/2 := by field_simp; nlinarith
  have arg : (1+2*cutoff t X)*L ≤ log d - ((2*t+5 : ℕ) : ℝ)*log X := by
    push_cast at level ⊢
    linarith
  calc
    _ ≤ L/(2*d) * exp (log d - ((2*t+5 : ℕ) : ℝ)*log X) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr arg) (by positivity)
    _ = L/(2*d) * (d / X^(2*t+5)) := by
      rw [exp_sub, exp_nat_mul, exp_log hd', exp_log x]
    _ ≤ _ := by
      rw [show 2*t+5 = 2*t+4+1 by omega, pow_succ, cutoff]
      field_simp
      linarith

theorem admissible (hd : 0 < d) (hx : 128 ≤ 2*log d) (hl : 16 < threshold t d) :
    ∃ A : Rates t d, (threshold t d - 16)/(4*d) < A.target := by
  let X := 2*log d
  let L := threshold t d
  have x : 0 < X := lt_of_lt_of_le (by norm_num) hx
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have lev : L = log d - ((2*t+6 : ℕ) : ℝ)*log X := rfl
  have hL : 0 < L := lt_trans (by norm_num) hl
  have hh : (t : ℝ)+3 ≤ ((2*t+6 : ℕ) : ℝ)*log X := by
    push_cast
    nlinarith [log_lb (show 128 ≤ X from hx), Nat.cast_nonneg (α := ℝ) t]
  have lt : 2*L < X := by
    change 2*L < 2*log d
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have ht : (t : ℝ) ≤ X := by
    change (t : ℝ) ≤ 2*log d
    linarith
  have hp : 0 < L/(2*d) := by positivity
  have hc := cutoff_pos t (show 128 ≤ X from hx)
  have he := below_cap hx hd lev hL lt.le
  let A : Rates t d := {
    L := L
    p := L/(2*d)
    c := cutoff t X
    a := 2/X
    b := 4*cutoff t X*L*X^t
    δ := 16/X
    log_pos := hL
    init_pos := hp
    init_le := le_trans (le_mul_of_one_le_right hp.le
      (one_le_exp_iff.mpr (by positivity))) he
    cap := cutoff_le _ hx
    small_pos := by positivity
    large_nn := by positivity
    err_pos := by positivity
    err_le := by rw [div_lt_iff₀ x]; linarith [show 128 ≤ X from hx]
    start := by field_simp; exact le_rfl
    safe := he
    discount := cutoff_discount hx ht
    large := price _ hx L
    budget := cutoff_budget hx ht hL lt.le }
  refine ⟨A, ?_⟩
  change (L-16)/(4*d) < L/(2*d)*(1/2-16/X)
  field_simp
  linarith

end TruthMines.Results.FractionalDP
