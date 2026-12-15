module

public import TruthMines.MahlerPeriods.DigitErrors
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max

/-!
# Finding a common scale with few errors in all forward windows

If the total cost up to N is at most R log N, maximize the cost
up to a dyadic point minus a linear penalty in the exponent.
The maximum is attained early enough to leave a growing number
of scales on its right.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Finset

variable {N J A R : ℕ}

private theorem choose_window (G : ℕ → ℕ) (hg : Monotone G)
    (hJ : 4 * (A + 1) ≤ J) (hG : G (2 ^ J) ≤ R * (J + 1)) :
    ∃ t : ℕ, A ≤ t ∧ ∀ j ≤ t, G (2 ^ (t + j)) ≤ G (2 ^ t) + (R + 1) * 8 * j := by
  let L := (R + 1) * 8
  let F (t : ℕ) : ℤ := G (2 ^ t) - (L : ℤ) * t
  obtain ⟨t, ht, hm⟩ := exists_max_image (Icc A J) F ⟨A, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨hat, htj⟩ := mem_Icc.mp ht
  have cmp (i : ℕ) (hi : A ≤ i) (hi' : i ≤ J) :
      G (2 ^ i) + L * t ≤ G (2 ^ t) + L * i := by
    have hh := hm i (mem_Icc.mpr ⟨hi, hi'⟩)
    unfold F at hh
    have hh' : (G (2 ^ i) : ℤ) + (L : ℤ) * t ≤ (G (2 ^ t) : ℤ) + (L : ℤ) * i := by omega
    exact_mod_cast hh'
  have hh : (R + 1) * (8 * t) ≤ (R + 1) * (J + 1 + 8 * A) := by
    rw [← mul_assoc, mul_add, ← mul_assoc]
    exact (Nat.le_add_left _ _).trans ((cmp A le_rfl (by omega)).trans
      (Nat.add_le_add_right ((hg (Nat.pow_le_pow_right (by decide) htj)).trans
        (hG.trans (Nat.mul_le_mul_right _ (Nat.le_succ R)))) _))
  have ht' := Nat.le_of_mul_le_mul_left hh (Nat.succ_pos R)
  refine ⟨t, hat, fun j hj => ?_⟩
  have hc := cmp (t + j) (by omega) (by omega)
  rw [mul_add] at hc
  change G (2 ^ (t + j)) ≤ G (2 ^ t) + L * j
  omega

private theorem log_bound (hN : 0 < N) : Real.log N ≤ (Nat.log 2 N : ℝ) + 1 := by
  have ht : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hh := Real.log_le_log (by positivity) ht
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hh
  exact hh.trans (mul_le_of_le_one_right (by positivity)
    ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)))

theorem dyadic_window (G : ℕ → ℕ) (hg : Monotone G)
    (h : (G N : ℝ) ≤ (R : ℝ) * Real.log N) (hN : 2 ^ (4 * (A + 1)) ≤ N) :
    ∃ n : ℕ, A ≤ n ∧ ∀ j : ℕ, 2 ^ j ≤ n →
      G (2 ^ j * n) ≤ G n + (R + 1) * 8 * j := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have h₀ : G N ≤ R * (Nat.log 2 N + 1) := by
    have hh := h.trans (mul_le_mul_of_nonneg_left (log_bound hn) (Nat.cast_nonneg _))
    exact_mod_cast hh
  obtain ⟨t, ht, he⟩ := choose_window G hg (Nat.le_log_of_pow_le (by decide : 1 < 2) hN)
    ((hg (Nat.pow_log_le_self _ hn.ne')).trans h₀)
  refine ⟨2 ^ t, ht.trans Nat.lt_two_pow_self.le, fun j hj => ?_⟩
  have hj' := Nat.le_log_of_pow_le (by decide : 1 < 2) hj
  rw [Nat.log_pow (by decide : 1 < 2)] at hj'
  rw [mul_comm, ← pow_add]
  exact he j hj'

end TruthMines.MahlerPeriods.Digits
