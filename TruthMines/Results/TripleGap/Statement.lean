module

public import TruthMines.Core.InformationTheory.SubsetSumPacking
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statements for the exponential separation between pair and triple designs

Declares `Claim.triple_rate`, `Claim.pair_construction`, and `Claim.strict_gap`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TripleGap

open Real
open TruthMines.Core.InformationTheory.SubsetSum

/-- Distinguishing all three-element subsets by their ordinary coordinate sums
forces an asymptotic rate at most 0.49950921 bits per coordinate. -/
def Claim.triple_rate : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
    Tests 3 f → (Fintype.card A : ℝ) ≤ exp (n * (0.49950921 * log 2))

/-- In every length n ≥ 2 the field construction gives 2^⌊n/2⌋ items. -/
def Claim.pair_construction : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∃ (B : Type) (_ : Fintype B) (g : B → Word n), Tests 2 g ∧ Fintype.card B = 2 ^ (n / 2)

/-- For every sufficiently large number n of count tests there is a design
for pairs supporting exponentially more items than *any* design for triples. -/
def Claim.strict_gap : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ (B : Type) (_ : Fintype B) (g : B → Word n),
      Tests 2 g ∧ Fintype.card B = 2 ^ (n / 2) ∧
      ∀ (A : Type) [Fintype A] (f : A → Word n), Tests 3 f →
        (Fintype.card A : ℝ) * exp (n * (0.00048 * log 2)) ≤ Fintype.card B

end TruthMines.Results.TripleGap
