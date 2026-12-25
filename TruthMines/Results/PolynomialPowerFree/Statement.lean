module

public import TruthMines.Core.NumberTheory.PowerFree.EulerSieve

/-!
# Statements for Power-Free Values of Separable Integer Polynomials

Declares the four headline claims on `k`-th-power-free values and weighted `m^k`-divisibility
discrepancy of arbitrary separable integer polynomials `F ∈ ℤ[X]`, built over the shared
`TruthMines.Core.NumberTheory.PowerFree` definitions (`Simple`, `Distribution`, `frequency`,
`density`, `value`, `count`).
-/

@[expose] public noncomputable section

open Polynomial Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical

namespace TruthMines.Results.PolynomialPowerFree

/-- Weighted `m^σ`-summed absolute discrepancy bound for `m^k`-divisibility of `F(n)`. -/
def Claim.power_distribution : Prop :=
  ∀ {F : ℤ[X]} {k : ℕ}, Simple F → 2 ≤ k → ∀ {σ ε : ℝ},
    0 ≤ σ → σ < (k : ℝ) - 1 → 0 < ε → Distribution F k σ ε

/-- Convergence of the Euler product for `density F k` and positivity criterion. -/
def Claim.local_density : Prop :=
  ∀ {F : ℤ[X]} {k : ℕ}, Simple F → 2 ≤ k →
    HasProd (fun p : Nat.Primes => 1 - frequency F k p.val) (density F k) ∧
      (0 < density F k ↔ ∀ p : Nat.Primes, ∃ n : ℕ, ¬p.val ^ k ∣ value F n)

/-- Uniform error term `O(N^(1/k + ε))` for `k`-th-power-free values on `[0, N)`. -/
def Claim.power_free : Prop :=
  ∀ {F : ℤ[X]} {k : ℕ}, Simple F → 2 ≤ k → ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      |(count F k N : ℝ) - N * density F k| ≤ C * (N : ℝ) ^ (1 / (k : ℝ) + ε)

/-- The squarefree case stated directly in terms of Mathlib's `Squarefree` predicate. -/
def Claim.squarefree_values : Prop :=
  ∀ {F : ℤ[X]}, (F.map (algebraMap ℤ ℚ)).Separable → ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      |(#((range N).filter (fun n : ℕ => Squarefree (F.eval (n : ℤ)))) : ℝ) - N * density F 2| ≤
        C * (N : ℝ) ^ (1 / 2 + ε)

end TruthMines.Results.PolynomialPowerFree
