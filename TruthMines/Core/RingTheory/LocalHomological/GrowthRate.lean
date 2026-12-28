module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace TruthMines.Core.RingTheory.LocalHomological

/-- Removing an exponential factor r leaves a sequence of subexponential
growth. For r=1 this is the usual subexponential Betti growth condition,
in particular that in Avramov's Problem 4.3.7. -/
def exponentialUpperRate (β : ℕ → ℕ) (r : ℝ) : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, (β n : ℝ) ≤ C * (r*γ)^n

end TruthMines.Core.RingTheory.LocalHomological
