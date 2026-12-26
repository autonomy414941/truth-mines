module

public import TruthMines.Core.NumberTheory.TotallyPadic.Orbit
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Defs
public import TruthMines.Results.TotallyPadic.Statement

/-!
# Statements for Counterexamples to Fili's Conjecture and Dimitrov's Height Bounds
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Fili

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic TotallyPadic Real
attribute [local instance] primes_fact

/-- Limit inferior over algebraic numbers in `s`, discarding arbitrary finite sets. -/
def level (s : Set A) : ℝ :=
  sSup (Set.range fun t : Finset A ↦ sInf (height '' {x : A | x ∉ t ∧ x ∈ s}))

def Claim.many_small_integers : Prop :=
  ∀ (p : Nat.Primes), 7 ≤ p.val →
    {x : A | x ∈ totallyPadic p ∧ IsIntegral ℤ x ∧ height x ≤ log p.val / p.val ∧
      ∃ σ : A →+* PadicAlgCl p.val, ‖σ x‖ = (p.val : ℝ)⁻¹}.Infinite

def Claim.many_radicals : Prop :=
  ∀ (p : Nat.Primes), 7 ≤ p.val → ∀ {n : ℕ}, 0 < n →
    {x : A | IsIntegral ℤ x ∧ relativeDegree p x = n ∧
      height x ≤ log p.val / (p.val : ℝ) / n}.Infinite

/-- Fili's Conjecture 1 fails already over the rationals with one split
prime. Both proposed lower bounds in Dimitrov §5.6 fail at every relative
degree, including when the points are required to be integral. -/
def Claim.fili_counterexample : Prop :=
  ∀ (p : Nat.Primes), 7 ≤ p.val →
    level {x : A | x ∈ totallyPadic p ∧ IsIntegral ℤ x} < log p.val / (p.val - 1 : ℝ) ∧
    ∀ n : ℕ, 0 < n →
      level {x : A | IsIntegral ℤ x ∧ relativeDegree p x = n} <
        log p.val / (p.val - 1 : ℝ) / n ∧
      essentialMinimum p n < p.val * log p.val / ((p.val : ℝ) ^ 2 - 1) / n

end TruthMines.Results.Fili
