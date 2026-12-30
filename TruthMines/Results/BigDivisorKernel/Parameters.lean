module

public import TruthMines.Results.BigDivisorKernel.Statement
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational parameter values on either side of the pole. -/

public section

namespace TruthMines.Results.BigDivisorKernel

open Finset


lemma value_two (n : ℕ) : value n 2 = 2 ^ (n+2) := by
  norm_num [value]

lemma value_small (n : ℕ) {m : ℕ} (hm : 1 < m) :
    value n (1/m) = -1 / ((m : ℚ) ^ (n+1) * (m-1)) := by
  have hi : (1 : ℚ) < m := by exact_mod_cast hm
  have h0 : (m : ℚ) ≠ 0 := by positivity
  have h1 : (m : ℚ)-1 ≠ 0 := sub_ne_zero.mpr hi.ne'
  have hh : (1 : ℚ)/m - 1 = -((m : ℚ)-1) / m := by
    field_simp
    ring
  unfold value
  rw [hh, div_pow, one_pow, div_div_div_comm, pow_succ (m : ℚ) (n+1)]
  field_simp

/-- Use a denominator twice as large as that of the prescribed magnitude. -/
lemma small_multiple (n : ℕ) {r : ℚ} (hr : 0 < r) :
    ∃ (b : ℕ) (a : ℚ), 0 < a ∧ a < 1 ∧ b * value n a = -r := by
  let m := 2*r.den
  have hm : 1 < m := by
    have := r.den_pos
    unfold m
    omega
  have hi : (1 : ℚ) < m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℚ) := lt_trans zero_lt_one hi
  have hc : ((r.num.toNat : ℕ) : ℚ) = (r.den : ℚ) * r := by
    rw [Rat.den_mul_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_pos.mpr hr).le]
  refine ⟨2*r.num.toNat*m^n*(m-1), 1/m, by positivity, (div_lt_one hm0).mpr hi, ?_⟩
  rw [value_small n hm, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pred (by omega : 0 < m), hc]
  have h2 : (m : ℚ) = 2*r.den := by simp [m]
  have hn : (m : ℚ)-1 ≠ 0 := sub_ne_zero.mpr hi.ne'
  rw [show (2 : ℚ) * (r.den * r) = m*r by rw [h2]; ring]
  rw [pow_succ]
  field_simp

lemma binary_sum (n : ℕ) (q : ℚ) :
    ∃ (a b : ℕ) (t : ℚ), 0 < t ∧ t < 1 ∧
      a * value n 2 + b * value n t = q := by
  have hp : 0 < value n 2 := by rw [value_two]; positivity
  obtain ⟨a, ha⟩ := exists_nat_gt (q / value n 2)
  have hr := sub_pos.mpr ((div_lt_iff₀ hp).mp ha)
  obtain ⟨b, t, ht, ht', hb⟩ := small_multiple n hr
  exact ⟨a, b, t, ht, ht', by rw [hb]; ring⟩

lemma sum_parameters (n : ℕ) (q : ℚ) :
    ∃ (m : ℕ) (x : Fin m → ℚ) (a : ℚ),
      0 < a ∧ a < 1 ∧ (∀ i, x i = 2 ∨ x i = a) ∧ ∑ i, value n (x i) = q := by
  obtain ⟨a, b, t, ht, ht', he⟩ := binary_sum n q
  refine ⟨a+b, Fin.append (fun _ : Fin a => 2) (fun _ : Fin b => t), t, ht, ht', ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      exact Or.inl (Fin.append_left _ _ j)
    · intro j
      exact Or.inr (Fin.append_right _ _ j)
  · rw [Fin.sum_univ_add]
    simpa only [Fin.append_left, Fin.append_right, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] using he

end TruthMines.Results.BigDivisorKernel
