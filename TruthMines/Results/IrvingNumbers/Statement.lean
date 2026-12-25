module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Log

/-!
# Statements for the Factorial Bound on Irving's Numbers

Defines `Avoids` (weakly `r`-sum-free colourings of `[1, N]`) and the explicit constant
`constant`, together with the three headline claims `Claim.constant_le`, `Claim.irving_bound`,
and `Claim.irving_fixed_arity`.
-/

@[expose] public noncomputable section

open Finset

namespace TruthMines.Results.IrvingNumbers

/-- No monochromatic sum of `r` pairwise distinct positive integers in `[1, N]`. -/
def Avoids {ι : Type} (χ : ℕ → ι) (N r : ℕ) : Prop :=
  ∀ D : Finset ℕ, D.card = r → (∑ z ∈ D, z) ≤ N →
    (∀ z ∈ D, 0 < z) → ¬ ∀ z ∈ D, χ z = χ (∑ w ∈ D, w)

/-- Extra room at the cutoff makes the relative error uniform in the arity. -/
def padding (a : ℕ) := 3 * Nat.clog 2 a + 11

def cap (a f : ℕ) := 1 + 2 * a * (a * (f + padding a))

def scale (a : ℕ) : ℝ := 16 * (cap a 0 : ℝ) * (1 + 2 * (a : ℝ) * padding a)

/-- A constant independent of the number of colours. -/
def constant (a : ℕ) : ℝ :=
  scale a * Real.exp (4 + 2 * 3)

/-! ## Claims -/

/-- The loss in the arity is at most cubic times a squared logarithm. -/
def Claim.constant_le : Prop :=
  ∀ {a : ℕ}, 1 ≤ a →
    constant a ≤ 8464 * Real.exp 10 * (a : ℝ) ^ 3 * (1 + (Nat.clog 2 a : ℝ)) ^ 2

/-- Every weakly `r`-sum-free `k`-colouring of `[1, N]` obeys the factorial bound.
The value of the colouring outside `[1, N]` is immaterial. -/
def Claim.irving_bound : Prop :=
  ∀ {r k N : ℕ}, 2 ≤ r → ∀ (χ : ℕ → Fin k), Avoids χ N r →
    (N : ℝ) + 1 ≤ constant (r - 1) * k.factorial * ((r - 1 : ℕ) : ℝ) ^ k

/-- Masbatin's fourth open problem, with all dependencies quantified. -/
def Claim.irving_fixed_arity : Prop :=
  ∀ (r : ℕ), 2 ≤ r →
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℕ) (χ : ℕ → Fin k), Avoids χ N r →
      (N : ℝ) ≤ C * k.factorial * ((r - 1 : ℕ) : ℝ) ^ k

end TruthMines.Results.IrvingNumbers
