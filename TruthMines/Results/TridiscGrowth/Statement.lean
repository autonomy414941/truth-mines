module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Statement: Growth of the scalar von Neumann constant on the tridisc

States `Claim.tridisc_growth` and `Claim.tridisc_growth_at_degree`:
no finite constant holds in the scalar polynomial inequality for three commuting
contractions, with lower bound `⌊log₄ n⌋^{1/6} / 64` witnessed on commuting
nilpotent contractions in dimension at most `n³`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TridiscGrowth

open Finset
open scoped Classical

/-- Ordinary substitution in a scalar polynomial, with factors in coordinate order.
The order is immaterial for the pairwise commuting triples used below. -/
def opEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Fin 3 → E →L[ℂ] E) (p : MvPolynomial (Fin 3) ℂ) : E →L[ℂ] E :=
  ∑ d ∈ p.support, p.coeff d • (T 0 ^ d 0 * T 1 ^ d 1 * T 2 ^ d 2)

/-- A power of log degree lower bound for Paulsen's scalar polynomial inequality
for three commuting contractions (AIM 045). -/
def Claim.tridisc_growth : Prop :=
  ∀ (t : ℕ), 0 < t →
    ∃ (p : MvPolynomial (Fin 3) ℂ),
      p.totalDegree ≤ 4 ^ (t ^ 6 + 1) ∧
      (∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖MvPolynomial.eval z p‖ ≤ 1) ∧
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
        (_ : FiniteDimensional ℂ E) (T : Fin 3 → E →L[ℂ] E),
        Module.finrank ℂ E ≤ (4 ^ (t ^ 6 + 1)) ^ 3 ∧
        (∀ i j, Commute (T i) (T j)) ∧ (∀ i, ‖T i‖ ≤ 1) ∧
        (∀ i, IsNilpotent (T i)) ∧ (t : ℝ) / 32 ≤ ‖opEval T p‖

/-- The same bound at every degree cutoff. The sixth power avoids
fractional exponents. Here `Nat.log 4 n` is the integer part of log base four. -/
def Claim.tridisc_growth_at_degree : Prop :=
  ∀ (n : ℕ), 16 ≤ n →
    ∃ (p : MvPolynomial (Fin 3) ℂ),
      p.totalDegree ≤ n ∧
      (∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖MvPolynomial.eval z p‖ ≤ 1) ∧
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
        (_ : FiniteDimensional ℂ E) (T : Fin 3 → E →L[ℂ] E),
        Module.finrank ℂ E ≤ n ^ 3 ∧
        (∀ i j, Commute (T i) (T j)) ∧ (∀ i, ‖T i‖ ≤ 1) ∧
        (∀ i, IsNilpotent (T i)) ∧ (Nat.log 4 n : ℝ) ≤ (64 * ‖opEval T p‖) ^ 6

end TruthMines.Results.TridiscGrowth
