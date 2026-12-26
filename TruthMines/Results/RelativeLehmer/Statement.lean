module

public import TruthMines.Core.NumberTheory.TotallyPadic.Orbit
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements for the Near-Linear Relative Lehmer Exponent over Totally p-adic Fields
-/

@[expose] public noncomputable section

namespace TruthMines.Results.RelativeLehmer

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic Real

/-- An explicit estimate valid at every prime and every relative degree.
There is no integrality or ramification assumption on `x`. -/
def Claim.relative_lehmer_bound : Prop :=
  ∀ (p : Nat.Primes) {x : A}, Nontorsion x →
    1 / (6 * (p.val : ℝ) ^ 4 * relativeDegree p x *
      exp (√(3 * log p.val * log (relativeDegree p x)))) ≤ height x

/-- The exponent in the fixed-prime relative Lehmer bound may be
taken arbitrarily close to −1, with a uniform positive constant for
each choice of `p` and `ε`. -/
def Claim.relative_lehmer_exponent : Prop :=
  ∀ (p : Nat.Primes) {ε : ℝ}, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ x : A, Nontorsion x →
      c / (relativeDegree p x : ℝ) ^ (1 + ε) ≤ height x

end TruthMines.Results.RelativeLehmer
