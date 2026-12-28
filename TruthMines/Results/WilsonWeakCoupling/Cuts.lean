module

public import TruthMines.Results.WilsonWeakCoupling.Transport

/-!
# Averaging strip origins on a cyclic axis
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel

private theorem linear_cut (r : ℕ) (hr : 0 < r) (n : ℕ) (hn : r ≤ n) :
    ∃ a b : ℕ → ℕ, a 0 = 0 ∧ a n = 0 ∧ ∀ d < n,
      0 < b d ∧ r ≤ a d + b d ∧ a d + b d ≤ 2*r ∧
      (r = n → a d + b d = n) ∧
      ((a (d+1) = 0 ∧ b d = 1) ∨ (a (d+1) = a d + 1 ∧ b (d+1) + 1 = b d)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2*r
    · refine ⟨fun d => if d < n then d else 0, fun d => n-d, by simp, by simp, ?_⟩
      intro d hd
      dsimp only
      rw [ite_eq_left hd]
      split <;> omega
    · obtain ⟨a,b,h₀,h₁,hu⟩ := ih (n-r) (by omega) (by omega)
      refine ⟨fun d => if d < r then d else a (d-r),
        fun d => if d < r then r-d else b (d-r), by simp [hr],
        by dsimp only; rw [ite_eq_right (by omega : ¬n < r), h₁], ?_⟩
      intro d hd
      dsimp only
      by_cases he : d < r
      · rw [ite_eq_left he, ite_eq_left he]
        by_cases ht : d+1 < r
        · rw [ite_eq_left ht, ite_eq_left ht]
          omega
        · rw [ite_eq_right ht, show d+1-r = 0 by omega, h₀]
          omega
      · have he' : ¬d+1 < r := by omega
        rw [ite_eq_right he, ite_eq_right he, ite_eq_right he', ite_eq_right he',
          show d+1-r = d-r+1 by omega]
        have ht := hu (d-r) (by omega)
        omega

/-- A cyclic partition into strips, merging the possible short remainder
into one adjacent strip. The index records distances to both endpoints. -/
structure Cut (L r : ℕ) where
  a : ZMod L → ℕ
  b : ZMod L → ℕ
  pos : ∀ d, 0 < b d
  lower : ∀ d, r ≤ a d + b d
  upper : ∀ d, a d + b d ≤ 2*r
  full : ∀ d, r = L → a d + b d = L
  next : ∀ d, (a (d+1) = 0 ∧ b d = 1) ∨ (a (d+1) = a d + 1 ∧ b (d+1) + 1 = b d)

theorem exists_cut {r L : ℕ} [NeZero L] (hr : 0 < r) (hL : r ≤ L) :
    Nonempty (Cut L r) := by
  obtain ⟨a,b,h₀,h₁,hu⟩ := linear_cut r hr L hL
  refine ⟨⟨fun d => a d.val, fun d => b d.val,
    fun d => (hu _ d.val_lt).1, fun d => (hu _ d.val_lt).2.1,
    fun d => (hu _ d.val_lt).2.2.1, fun d => (hu _ d.val_lt).2.2.2.1, ?_⟩⟩
  intro d
  have h := hu _ d.val_lt
  by_cases he : d.val+1 = L
  · have hd : d+1 = 0 := by
      simpa only [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, ZMod.natCast_self]
        using congrArg (Nat.cast : ℕ → ZMod L) he
    rw [hd, ZMod.val_zero, h₀]
    rw [he, h₁] at h
    omega
  · have hd : (d+1).val = d.val+1 := by
      have e : d+1 = (↑(d.val+1) : ZMod L) := by simp
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := d.val_lt; omega)]
    rw [hd]
    exact h.2.2.2.2

namespace Cut

variable {r L : ℕ} (P : Cut L r)

def rate (d : ZMod L) : ℝ := (P.a d + P.b d : ℝ)⁻¹

def point (d : ZMod L) : ℝ := P.a d * P.rate d

theorem rate_pos (d : ZMod L) : 0 < P.rate d := by
  have := P.pos d
  unfold rate
  positivity

theorem rate_le (hr : 0 < r) (d : ZMod L) : P.rate d ≤ (r : ℝ)⁻¹ := by
  unfold rate
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast P.lower d)

theorem point_nonneg (d : ZMod L) : 0 ≤ P.point d :=
  mul_nonneg (Nat.cast_nonneg _) (P.rate_pos d).le

theorem point_step (d : ZMod L) : P.point d + P.rate d ≤ 1 := by
  have hb : (1 : ℝ) ≤ P.b d := by exact_mod_cast P.pos d
  have hd : 0 < (P.a d + P.b d : ℝ) := by positivity
  unfold point rate
  field_simp
  linarith

theorem point_mem (d : ZMod L) : P.point d ∈ Set.Icc (0:ℝ) 1 :=
  ⟨P.point_nonneg d, by linarith [P.point_step d, P.rate_pos d]⟩

theorem next_mem (d : ZMod L) : P.point d + P.rate d ∈ Set.Icc (0:ℝ) 1 :=
  ⟨add_nonneg (P.point_nonneg d) (P.rate_pos d).le, P.point_step d⟩

end Cut

end TruthMines.WilsonWeakCoupling
