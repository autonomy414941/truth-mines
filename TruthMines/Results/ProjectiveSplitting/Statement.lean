module

public import TruthMines.Core.NumberTheory.TotallyPadic.Orbit
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statements for Uniform Upper Bounds on Totally p-adic Algebraic Numbers
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProjectiveSplitting

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic Real

/-- All points beating the strict benchmark and meeting the stronger
bound whenever `p` is odd. Height is the absolute logarithmic Weil height. -/
def smallPoints (p : Nat.Primes) : Set A :=
  {x | x ∈ totallyPadic p ∧ Nontorsion x ∧ height x < log p.val / p.val ∧
    (p.val ≠ 2 → height x ≤ log p.val / (p.val + 1 : ℝ))}

/-- Pottmeyer's strict upper bound holds at every prime. The stronger
odd-prime estimate has infinitely many witnesses from `p = 5` on. -/
def Claim.projective_height_bound : Prop :=
  ∀ (p : Nat.Primes), (smallPoints p).Nonempty ∧ (5 ≤ p.val → (smallPoints p).Infinite)

end TruthMines.Results.ProjectiveSplitting
