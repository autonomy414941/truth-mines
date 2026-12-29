module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity

/-!
# Statement: Linear block complexity in multiplicatively independent bases

Specification for incompatibility of linear block complexity in two multiplicatively
independent bases, unboundedness of the combined complexity ratio, and divergence of the
combined complexity ratio for non-Liouville irrational numbers.
-/

@[expose] public section
noncomputable section

namespace TruthMines.IndependentBases

/-- For integers greater than one, multiplicative independence means
that no two positive powers agree. -/
def Independent (a b : ℕ) := ∀ i j : ℕ, 0 < i → 0 < j → a ^ i ≠ b ^ j

end TruthMines.IndependentBases

namespace TruthMines.Results.IndependentBases

open Filter
open TruthMines.Core.Combinatorics.Words
open TruthMines.IndependentBases

def Claim.incompatible : Prop :=
  ∀ {a b K L : ℕ} {x : ℝ}, 1 < a → 1 < b → Independent a b → Irrational x →
    LinearBound a x K → LinearBound b x L → False

def Claim.unbounded : Prop :=
  ∀ {a b : ℕ} {x : ℝ}, 1 < a → 1 < b → Independent a b → Irrational x →
    ∀ C : ℕ, ∃ᶠ n in atTop, C * n < complexity a x n + complexity b x n

def Claim.finite_exponent : Prop :=
  ∀ {a b : ℕ} {x : ℝ}, 1 < a → 1 < b → Independent a b → Irrational x →
    ¬ Liouville x →
    Tendsto (fun n : ℕ => ((complexity a x n : ℝ) + complexity b x n) / n)
      atTop atTop

end TruthMines.Results.IndependentBases
