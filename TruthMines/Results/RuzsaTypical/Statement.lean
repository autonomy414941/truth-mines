module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Statements for Typical Genus-One Ruzsa Equations

Declares `BeatsTwoThirds`, `exceptional`, and `Claim.typical_beats_two_thirds`.
-/

open Filter Finset
open scoped Classical

@[expose] public section

namespace TruthMines.Results.RuzsaTypical

/-- Only constant quadruples can solve the equation, including when some of
the entries repeat. -/
def BeatsTwoThirds (s a c : ℕ) : Prop :=
  ∃ δ : ℝ, 2 / 3 < δ ∧ ∀ᶠ N : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ (N : ℝ) ^ δ ≤ A.card ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
        a * x + (s - a) * y = c * z + (s - c) * w → x = y ∧ y = z ∧ z = w

/-- Count all exceptions at common sum `s`, even the symmetric forms. -/
noncomputable def exceptional (s : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioo 0 s) ×ˢ (Ioo 0 s)).filter fun v ↦ ¬ BeatsTwoThirds s v.1 v.2

/-- A power of a logarithm saving for the exceptional pairs at every large sum. -/
def Claim.typical_beats_two_thirds : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ s : ℕ in atTop,
    ((exceptional s).card : ℝ) * (Real.log s) ^ η ≤ (s : ℝ) ^ 2

end TruthMines.Results.RuzsaTypical
