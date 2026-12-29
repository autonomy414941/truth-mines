module

public import TruthMines.Results.MahlerPeriods.Overlaps
import Mathlib.Tactic.FieldSimp

/-!
# Two coefficients for all short transitions with fixed endpoints

Use the shortest transition as the common prefix. If any longer
transition occurs, the extra part defines a periodic expansion. Its
value works for every longer transition by commutation of the words.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

variable {b n m i j s r : ℕ} {x : ℝ} {R : ℕ → ℕ → Prop}

/-- Unread part of x, in its original place after i digits. -/
def rest (b : ℕ) (x : ℝ) (i : ℕ) : ℝ := (b : ℝ)⁻¹ ^ i * tail b x i

theorem rest_split (hb : 1 < b) (x : ℝ) (i t : ℕ) :
    rest b x i = (b : ℝ)⁻¹ ^ (i + t) * (code b x t i : ℝ) + rest b x (i + t) := by
  simp only [rest, code_eq, pow_add, inv_pow]
  have h : (b : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem periodic_part (hb : 1 < b) (h : Links (digit b x) m n R) (hr : R i r)
    (hmin : ∀ j s, R j s → r ≤ s) :
    ∃ B : ℚ, Sized b n B ∧ ∀ j s, R j s →
      (code b x (s - r) (i + r) : ℝ) = ((b : ℝ) ^ (s - r) - 1) * B := by
  by_cases he : ∃ p t, R p t ∧ r < t
  · obtain ⟨p, t, ht, hrt⟩ := he
    have hu : t - r ≤ n := by have := h.short ht; omega
    let a := code b x (t - r) (i + r)
    let d := (b : ℤ) ^ (t - r) - 1
    have hd : 0 < d := sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast hb) (by omega))
    have hh := pow_le_pow_right₀ (show (1 : ℤ) ≤ b by exact_mod_cast hb.le) hu
    refine ⟨(a : ℚ) / d, ⟨a, d, (code_bounds hb x _ _).1,
      (code_bounds hb x _ _).2.le.trans hh, hd, (sub_le_self _ zero_le_one).trans hh, rfl⟩,
      fun j s hs => ?_⟩
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, ← mul_div_assoc, eq_div_iff (by positivity)]
    rw [mul_comm]
    unfold a d
    push_cast
    exact_mod_cast h.commute hr hs ht (hmin j s hs) hrt.le
  · refine ⟨0, Sized.zero hb n, fun j s hs => ?_⟩
    have hsr : s ≤ r := le_of_not_gt fun h' => he ⟨j, s, hs, h'⟩
    simp [Nat.sub_eq_zero_of_le hsr, code]

theorem short_transitions (hb : 1 < b) (h : Links (digit b x) m n R) :
    ∃ (r : ℕ) (A B : ℚ), Sized b n A ∧ Sized b n B ∧ ∀ j s, R j s →
      rest b x j = (b : ℝ)⁻¹ ^ (j + r) * ((A : ℝ) + B) -
        (b : ℝ)⁻¹ ^ (j + s) * B + rest b x (j + s) := by
  classical
  by_cases he : ∃ r i, R i r
  · let r := Nat.find he
    obtain ⟨i, hi⟩ : ∃ i, R i r := Nat.find_spec he
    have hmin (j s : ℕ) (hs : R j s) : r ≤ s := Nat.find_min' he ⟨j, hs⟩
    obtain ⟨B, hB, hper⟩ := periodic_part hb h hi hmin
    refine ⟨r, _, B, Sized.code hb x i (h.short hi).le, hB, fun j s hs => ?_⟩
    have hrs := hmin j s hs
    have heq : (code b x s j : ℝ) = (b : ℝ) ^ (s - r) * (code b x r i : ℝ) +
        ((b : ℝ) ^ (s - r) - 1) * B := by
      rw [h.extend hi hs hrs]
      push_cast
      rw [hper _ _ hs]
    have hpow : (b : ℝ)⁻¹ ^ (j + s) * (b : ℝ) ^ (s - r) = (b : ℝ)⁻¹ ^ (j + r) := by
      rw [show j + s = j + r + (s - r) by omega, pow_add, mul_assoc, inv_pow, inv_pow,
        inv_mul_cancel₀ (by positivity), mul_one]
    rw [rest_split hb x j s, heq, Rat.cast_intCast, ← hpow]
    ring
  · exact ⟨0, 0, 0, Sized.zero hb n, Sized.zero hb n, fun j s hs => (he ⟨s, j, hs⟩).elim⟩

end TruthMines.MahlerPeriods.Digits
