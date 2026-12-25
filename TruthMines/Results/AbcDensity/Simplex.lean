module

public import TruthMines.Results.AbcDensity.Density

/-!
# Discrete simplex and factorial estimates

The first estimate counts one more exponent by telescoping powers.
The second captures the exponential contribution of each factorial
with only a polynomial loss.
-/

@[expose] public section

open Filter Real Finset

noncomputable section

namespace TruthMines.Results.AbcDensity

private lemma power_step {x y h : ℝ} (hy : 0 ≤ y) (hle : y ≤ x) (hh : x-y ≤ h)
    (n : ℕ) : x^(n+1) - y^(n+1) ≤ (n+1:ℝ) * h * x^n := by
  have hx := hy.trans hle
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    rw [Nat.cast_succ]
    calc
      _ = (x^(n+1) - y^(n+1)) * x + (x-y) * y^(n+1) := by
        rw [pow_succ _ (n+1),pow_succ _ (n+1)]; ring
      _ ≤ (n+1:ℝ) * h * x^n * x + h * x^(n+1) :=
        add_le_add (mul_le_mul_of_nonneg_right ih hx)
          (mul_le_mul hh (pow_le_pow_left₀ hy hle _) (by positivity) ((sub_nonneg.mpr hle).trans hh))
      _ = _ := by rw [pow_succ]; ring

lemma budget_nonneg {Y h : ℝ} (hY : 0 ≤ Y) (hh : 0 < h) {j : ℕ}
    (hj : j ∈ range (⌊Y / h⌋₊+1)) : 0 ≤ Y - j*h := by
  have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have he := (Nat.cast_le.mpr hj').trans (Nat.floor_le (div_nonneg hY hh.le))
  exact sub_nonneg.mpr ((le_div_iff₀ hh).mp he)

lemma simplex {Y h : ℝ} (hY : 0 ≤ Y) (hh : 0 < h) (n : ℕ) :
    Y^(n+1) ≤ (n+1:ℝ) * h * ∑ j ∈ range (⌊Y / h⌋₊+1), (Y - j*h)^n := by
  let f (j : ℕ) := (max (Y-j*h) 0)^(n+1)
  have h₀ : f 0 = Y^(n+1) := by simp [f,max_eq_left hY]
  have h₁ : f (⌊Y / h⌋₊+1) = 0 := by
    have he := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (Y/h))
    dsimp [f]
    rw [Nat.cast_succ, max_eq_right (by linarith),zero_pow (by omega)]
  have he := sum_range_sub' f (⌊Y/h⌋₊+1)
  rw [h₀,h₁,sub_zero] at he
  rw [← he,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hn := budget_nonneg hY hh hj
  dsimp [f]
  rw [max_eq_left hn,Nat.cast_succ]
  apply power_step (le_max_right ..) (max_le (by linarith) hn)
  linarith only [le_max_left (Y - ((j:ℝ)+1)*h) 0]

private lemma exp_factor (n : ℕ) :
    (n:ℝ)^(n+1) * exp 1 ≤ (n+1:ℝ)^(n+1) := by
  have hp : (0:ℝ) < n+1 := by positivity
  have ha : (n:ℝ)/(n+1) ≤ exp (-(1/(n+1:ℝ))) :=
    (show (n:ℝ)/(n+1) = -(1/(n+1:ℝ)) + 1 by field_simp; ring).le.trans (add_one_le_exp _)
  have hb := pow_le_pow_left₀ (by positivity) ha (n+1)
  rw [div_pow, ← exp_nat_mul, Nat.cast_succ,
    show ((n:ℝ)+1) * -(1/(n+1:ℝ)) = -1 by field_simp,
    exp_neg, ← one_div] at hb
  exact (div_le_div_iff₀ (by positivity) (exp_pos _)).mp hb |>.trans_eq (one_mul _)

private lemma factorial_upper (n : ℕ) :
    (n.factorial:ℝ) * exp n ≤ (n+1:ℝ)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,exp_add,pow_succ _ (n+1)]
    calc
      _ = ((n.factorial:ℝ)*exp n) * exp 1 * (n+1:ℝ) := by ring
      _ ≤ ((n+1:ℝ)^(n+1) * exp 1) * (n+1:ℝ) := by gcongr
      _ ≤ _ := by
        have h := exp_factor (n+1)
        rw [Nat.cast_succ,pow_succ _ (n+1),pow_succ _ (n+1)] at h
        linarith only [h]

lemma factorial_exp (n : ℕ) :
    (n.factorial:ℝ) * exp ((n:ℝ)-1) ≤ (n+1:ℝ) * (n:ℝ)^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ, add_sub_cancel_right]
    calc
      _ = (n+1:ℝ) * ((n.factorial:ℝ) * exp n) := by ring
      _ ≤ (n+1:ℝ) * (n+1:ℝ)^(n+1) := by gcongr; exact factorial_upper n
      _ ≤ _ := by gcongr; linarith

end TruthMines.Results.AbcDensity
