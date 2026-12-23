module

public import TruthMines.SevenMonodromy.Forms

/-!
# Real multiplication and the five cone generators

The five involutions commute with multiplication by the root of
X² − 5X + 1 and preserve the three polarizations.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix

/-- The local generators act linearly for real multiplication. -/
def Compatible (a : Sq 6) : Prop :=
  a * a = 1 ∧ a * unit = unit * a ∧ aᵀ * untwisted * a = untwisted

theorem unit_eq : unit * unit + 1 = (5 : ℤ) • unit := by
  apply Entries.ext
  rw [Entries.add_eval, Entries.product_eval]
  decide +kernel

theorem self_adjoint : unitᵀ * untwisted = untwisted * unit := by
  apply Entries.ext
  rw [Entries.product_eval, Entries.product_eval]
  decide +kernel

theorem first_multiplier : atSeven = untwisted * (1 + unit) := by
  apply Entries.ext
  rw [Entries.product_eval]
  decide +kernel

theorem second_multiplier : otherSeven = atSeven * unit := by
  apply Entries.ext
  rw [Entries.product_eval]
  decide +kernel

theorem cone_relation : local1 * local2 * local3 * local4 * local0 = 1 := by
  apply Entries.ext
  simp only [Entries.product_eval]
  decide +kernel

theorem compatible : Compatible local0 ∧ Compatible local1 ∧ Compatible local2 ∧
    Compatible local3 ∧ Compatible local4 := by
  unfold Compatible
  repeat' apply And.intro
  all_goals
    apply Entries.ext
    simp only [Entries.product_eval]
    decide +kernel

theorem Compatible.all_forms {a : Sq 6} (h : Compatible a) :
    aᵀ * atSeven * a = atSeven ∧ aᵀ * otherSeven * a = otherSeven := by
  have he : aᵀ * atSeven * a = atSeven := by
    rw [first_multiplier, ← mul_assoc, mul_assoc, add_mul, one_mul, ← h.2.1,
      mul_add, ← mul_assoc, h.2.2, mul_add, mul_one]
  exact ⟨he, by rw [second_multiplier, ← mul_assoc, mul_assoc, ← h.2.1, ← mul_assoc, he]⟩

end TruthMines.SevenMonodromy
