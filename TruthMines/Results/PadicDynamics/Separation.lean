module

public import TruthMines.Results.PadicDynamics.EscapeTime
import TruthMines.Core.NumberTheory.Arith.AlgHeight.Int

/-!
# Separation of small rational states

After clearing the denominator, identical blocks of m symbols force
congruence of the two states modulo p^m. A long common block cannot
start at two different positions of small height.
-/

public section
noncomputable section

namespace TruthMines.PadicDynamics.Lattice

open Core.NumberTheory Arith MahlerPeriods Core.Combinatorics.Words Real Finset

variable {p : ℕ} [hp : Fact p.Prime] {r t : ℤ → ℚ} {d u : ℕ → ℤ}
  {i j m : ℕ}

theorem congruent (H : Lattice p r t d u) (h : block d m i = block d m j) :
    (p : ℤ)^m ∣ (u i - u j) := by
  let v := primePlace p
  have he : (u i : ℚ) - u j = ratio r d j m * ((u (i+m) : ℚ) - u (j+m)) := by
    conv_lhs => rw [H.orbit.read i m,H.orbit.read j m,part_eq r t h,ratio_eq r h]
    ring
  have hr : v.abv (ratio r d j m) = (p : ℝ) ^ (-(m : ℤ)) := by
    simp only [v,ratio,map_prod,H.norm,prod_const,card_range,inv_pow,zpow_neg,zpow_natCast]
  rw [← Padic.norm_int_le_pow_iff_dvd]
  rw [show ((u i - u j : ℤ) : ℚ_[p]) = (((u i : ℚ) - u j : ℚ) : ℚ_[p]) by norm_cast,
    ← at_prime,he,map_mul,hr]
  apply mul_le_of_le_one_right (hr ▸ v.abv.nonneg (ratio r d j m) : 0 ≤ (p : ℝ)^(-(m : ℤ)))
  rw [at_prime,Rat.cast_sub,Rat.cast_intCast,Rat.cast_intCast,
    ← Int.cast_sub]
  exact Padic.norm_int_le_one _

private theorem abs_le (i : ℕ) {x : ℝ} (hi : height (u i : ℚ) ≤ x) : ‖u i‖ ≤ exp x := by
  rw [height_intCast,log_le_iff_le_exp (by positivity)] at hi
  exact (le_max_right ..).trans hi

theorem separation (H : Lattice p r t d u) (C : ℝ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ (s i j : ℕ), 0 < s →
      height (u i : ℚ) ≤ C*s → height (u j : ℚ) ≤ C*s →
      block d (B*s) i = block d (B*s) j → i = j := by
  have hp₁ : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlog := log_pos hp₁
  obtain ⟨B,hB⟩ := exists_nat_gt ((C+1) / log p)
  refine ⟨B+2,by omega,fun s i j hs hi hj he => ?_⟩
  by_contra hn
  have hz : u i - u j ≠ 0 := sub_ne_zero.mpr (H.distinct.ne hn)
  have hd : (p : ℤ)^((B+2)*s) ∣ |u i - u j| := by
    rcases le_total 0 (u i - u j) with hh | hh
    · rw [abs_of_nonneg hh]; exact H.congruent he
    · rw [abs_of_nonpos hh]; exact dvd_neg.mpr (H.congruent he)
  have hl := Int.le_of_dvd (abs_pos.mpr hz) hd
  have hl' : (p : ℝ)^((B+2)*s) ≤ ‖u i - u j‖ := by
    rw [Int.norm_eq_abs]
    exact_mod_cast hl
  have hu := hl'.trans ((norm_sub_le (u i) (u j)).trans
    (add_le_add (abs_le i hi) (abs_le j hj)))
  apply hu.not_gt
  rw [← two_mul,← exp_log (by norm_num : (0 : ℝ) < 2),← exp_add]
  rw [← exp_log (pow_pos (zero_lt_one.trans hp₁) ((B+2)*s)),log_pow,exp_lt_exp]
  have hb : C + 1 < ((B+2 : ℕ) : ℝ) * log p := ((div_lt_iff₀ hlog).mp hB).trans_le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right B 2) hlog.le)
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  rw [Nat.cast_mul]
  linarith only [hs',log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num),mul_lt_mul_of_pos_right hb (Nat.cast_pos.mpr hs)]

end TruthMines.PadicDynamics.Lattice
