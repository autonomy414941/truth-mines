module

public import TruthMines.Core.NumberTheory.Arith.Place.Defs

/-! # The archimedean place of the rational field -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

open NumberField

/-- The unique rational infinite place, with the normalized absolute value. -/
def realPlace : Place ℚ := .inf Rat.infinitePlace

lemma at_infinity (v : InfinitePlace ℚ) (x : ℚ) :
    (Place.inf v).abv x = |(x : ℝ)| := by
  change v x = _
  simp

theorem real_abv (x : ℚ) : realPlace.abv x = ‖algebraMap ℚ ℝ x‖ := by
  rw [realPlace, at_infinity, eq_ratCast, Real.norm_eq_abs]

theorem at_real (u : ℤ) : realPlace.abv (u : ℚ) = ‖u‖ :=
  Rat.infinitePlace.map_intCast u

theorem real_nat (a : ℕ) : realPlace.abv a = a :=
  Rat.infinitePlace.map_natCast a

end TruthMines.Core.NumberTheory.Arith
