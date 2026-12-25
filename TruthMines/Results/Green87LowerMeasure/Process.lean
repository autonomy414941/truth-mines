module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.NormNum.NatFactorial
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import TruthMines.Results.Green87LowerMeasure.Statement

/-!
The lower walk in Green and Sawhney, arXiv:2604.28116,
§§5–6, (8.5)–(8.6) and (15.24). We normalize by h'(0).
With a cutoff on the minimum, even the Poisson sums are finite, since a
jump past the absorbing boundary contributes zero.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.Green87LowerMeasure
open Finset Real

/-- On the nonnegative paths the minimum is attained at time zero. -/
def walk (f : ℕ → List ℤ → ℝ) (l i : ℕ) := killed 0 f l i true

@[simp] lemma walk_zero (f : ℕ → List ℤ → ℝ) (i : ℕ) (a : List ℤ) :
    walk f 0 i a = f i a := by simp [walk, killed]

lemma walk_succ (f : ℕ → List ℤ → ℝ) (l i : ℕ) (a : List ℤ) :
    walk f (l+1) i a =
    (∑ j ∈ range (i+2-a.length), draws i (walk f l (i+1)) j a / j.factorial) / exp 1 := by
  simp [walk, killed]

/-- Contribution with τ* ≥ 1 - 2^(-370n), before wrapping log₂ τ* around the circle. -/
def payoff (n : ℕ) (c : ℝ) (i : ℕ) (a : List ℤ) : ℝ :=
  if 1 - 1 / (2:ℝ)^(370*n) ≤ tau a then renew (i-a.length) * tau a ^ c else 0

end TruthMines.Results.Green87LowerMeasure
