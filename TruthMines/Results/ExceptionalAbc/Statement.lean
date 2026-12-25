module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Finite.Basic

/-!
# Statements for Exceptional abc Triples

Declares `Claim.exceptional_log`, `Claim.infinitely_many_exceptional` (every
constant `0 < κ < 4 √e`), and the explicit specialization
`Claim.infinitely_many_exceptional_65948`.
-/

@[expose] public noncomputable section

open Real UniqueFactorizationMonoid

namespace TruthMines.Results.ExceptionalAbc

/-- Arbitrarily large logarithmic heights, with a bound on the actual
natural-number radical of the product. -/
def Claim.exceptional_log : Prop :=
  ∀ {κ : ℝ}, 0 < κ → κ < 4 * √(exp 1) → ∀ (A : ℝ),
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      A < log c ∧ 2 ≤ log (log c) ∧
      log (radical (a * b * c) : ℕ) + κ * √(log c) / log (log c) < log c

/-- Infinitely many distinct heights attain every constant below `4 √e`. -/
def Claim.infinitely_many_exceptional : Prop :=
  ∀ {κ : ℝ}, 0 < κ → κ < 4 * √(exp 1) →
    Set.Infinite {c : ℕ | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      (radical (a * b * c) : ℕ) * exp (κ * √(log c) / log (log c)) < (c : ℝ)}

/-- A numerical specialization above the previous constant `6.56338`. -/
def Claim.infinitely_many_exceptional_65948 : Prop :=
  Set.Infinite {c : ℕ | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
    (radical (a * b * c) : ℕ) * exp (6.5948 * √(log c) / log (log c)) < (c : ℝ)}

end TruthMines.Results.ExceptionalAbc
