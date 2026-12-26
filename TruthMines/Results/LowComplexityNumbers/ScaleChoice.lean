module

public import TruthMines.Results.DigitIndependence.Rational

/-!
# Rescaling an exceptionally small positive error

Once D is fixed, an error smaller than any exponential can be
placed at depth D in a much larger scale. The quadratic remainder
is then small enough for the noncancellation theorem.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LowComplexityNumbers

open Core.NumberTheory Arith MahlerPeriods Real

variable {D H C W e : ℝ} {m n : ℕ}

theorem choose_scale (hD : 0 < D) (hH : 0 < H) (hm : 1 ≤ (m:ℝ))
    (he : 0 < e) (ht : e ≤ scale (-(D*(H+1))) m) :
    ∃ n : ℕ, H*m < n ∧ scale (-D) (n+1) < e ∧ e ≤ scale (-D) n := by
  let t := -(log e)/D
  have hh : H*m + 1 ≤ t := by
    rw [scale,← log_le_iff_le_exp he] at ht
    apply (le_div_iff₀ hD).mpr
    linarith only [ht,mul_le_mul_of_nonneg_left hm hD.le]
  have hl := Nat.floor_le (show 0 ≤ t from le_trans (by positivity) hh)
  have hu := Nat.lt_floor_add_one t
  refine ⟨⌊t⌋₊,by linarith only [hu,hh],?_,?_⟩
  · rw [scale,← lt_log_iff_exp_lt he,Nat.cast_add,Nat.cast_one]
    linarith only [(div_lt_iff₀ hD).mp hu]
  · rw [scale,← log_le_iff_le_exp he]
    linarith only [(le_div_iff₀ hD).mp hl]

private theorem lower_bound {q : ℚ} (hq : q ≠ 0) (hh : height q ≤ n) :
    scale (-1) n ≤ |(q:ℝ)| := by
  rw [height_eq,Module.finrank_self,Nat.cast_one,div_one,Rat.logHeight₁_eq_log_max] at hh
  have hp := q.den_pos
  have hd := (log_le_iff_le_exp (by positivity : 0 < (q.den:ℝ))).mp
    ((log_le_log (by positivity) (Nat.cast_le.mpr (le_max_right q.num.natAbs q.den))).trans hh)
  have hq' := Int.one_le_abs (show q.num ≠ 0 by simpa)
  rw [scale,neg_one_mul,exp_neg,Rat.cast_def,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.den),← one_div]
  exact div_le_div₀ (by positivity) (by exact_mod_cast hq') (by positivity) hd

theorem weighted_large (hD : D ≤ n) (he : scale (-D) (n+1) < e)
    {q : ℚ} (hq : q ≠ 0) (hh : height q ≤ n) :
    scale (-D-2) n < |(q:ℝ)| * e := by
  have ht : scale (-D-2) n ≤ scale (-1) n * scale (-D) (n+1) := by
    rw [scale,scale,scale,← exp_add,exp_le_exp,Nat.cast_add,Nat.cast_one]
    linarith only [hD]
  exact (ht.trans_lt (mul_lt_mul_of_pos_left he (scale_pos _ _))).trans_le
    (mul_le_mul_of_nonneg_right (lower_bound hq hh) ((scale_pos _ _).trans he).le)

theorem quadratic_small (hD : W+1 ≤ D) (hC : 0 < C) (hC' : log C ≤ n)
    (he : 0 ≤ e) (ht : e ≤ scale (-D) n) :
    C * e^2 ≤ scale (-D-W) n := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he ht 2) hC.le).trans ?_
  rw [scale,scale,← exp_log hC,sq,← exp_add,← exp_add,exp_le_exp]
  linarith only [hC',mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α := ℝ) n)]

end TruthMines.LowComplexityNumbers
