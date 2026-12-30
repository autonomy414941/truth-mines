module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace TruthMines.Core.RingTheory.LocalHomological.Codepth

/-- The standard polynomial complexity bound for a sequence of Betti numbers.
Complexity zero means finite projective dimension for a finite local module;
complexity at most d+1 means growth bounded by a polynomial of degree d. -/
def complexityLE (b : ℕ → ℕ) : ℕ → Prop
  | 0 => ∃ N : ℕ, ∀ n ≥ N, b n = 0
  | d + 1 => ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (b n : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d

end TruthMines.Core.RingTheory.LocalHomological.Codepth
