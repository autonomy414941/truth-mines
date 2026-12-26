module

public import TruthMines.Core.NumberTheory.TotallyPadic.Orbit
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements for the Near-Linear Lehmer Exponent over the Cyclotomic Compositum
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclotomicLehmer

open Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Real

/-- The compositum of the totally `p`-adic field and the field of all roots of unity. -/
def compositum (p : Nat.Primes) : Subfield A :=
  totallyPadic p ⊔ Subfield.closure {z : A | ∃ n : ℕ, 0 < n ∧ z ^ n = 1}

/-- Explicit relative lower bound for all nonzero nontorsion points,
with no integrality or ramification restriction. -/
def Claim.cyclotomic_lehmer_bound : Prop :=
  ∀ (p : Nat.Primes) {x : A}, Nontorsion x →
    let n : ℝ := degreeOver (compositum p) x
    1 / (6 * (p.val : ℝ) ^ 12 * n * (√(3 * log n / log p.val) + 11) *
      exp (√(3 * log p.val * log n))) ≤ height x

/-- For each prime the relative exponent over the full compositum can
be taken arbitrarily close to −1, with the constant uniform in `x`. -/
def Claim.cyclotomic_lehmer_exponent : Prop :=
  ∀ (p : Nat.Primes) {ε : ℝ}, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ x : A, Nontorsion x →
      c / (degreeOver (compositum p) x : ℝ) ^ (1 + ε) ≤ height x

end TruthMines.Results.CyclotomicLehmer
