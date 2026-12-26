module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Statements for Polak's one-sided derivative conjecture on circular theta

Declares the cosine-moment linear program (`C`, `W`, `moment`, `Feasible`, `theta`)
and the headline theorem `Claim.polak_derivatives`.
-/

@[expose] public noncomputable section

open Finset Real
open scoped Classical

namespace TruthMines.Results.CircularTheta

def C (q : ℕ) (n : ℤ) := cos ((n : ℝ) * (π / q))
def W (q : ℕ) (n : ℤ) := C q (2 * n)

def moment (q : ℕ) (f : ℤ → ℝ) (i : ℤ) := ∑ k ∈ range q, f k * W q (i * k)

def Feasible (p q : ℕ) (f : ℤ → ℝ) : Prop :=
  (∀ k ∈ range q, 0 ≤ f k) ∧ (∑ k ∈ range q, f k) = 1 ∧
  ∀ j : ℤ, 0 < j → j < p → moment q f j = 0

def theta (p q : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ f, Feasible p q f ∧ x = (q : ℝ) * f 0}

/-- Polak's conjecture (thesis, p. 120), in the epsilon-delta formulation
on the rational domain. Here p is the distance threshold, q the size of
the cycle, and q/p the argument of the theta function. -/
def Claim.polak_derivatives : Prop :=
  ∀ (p q : ℕ), 0 < p → 2 * p < q → p.Coprime q →
    (∀ A : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ P Q : ℕ, 0 < P → 2 * P < Q → P.Coprime Q →
        0 < (q : ℝ) / p - (Q : ℝ) / P → (q : ℝ) / p - (Q : ℝ) / P < δ →
        A < (theta p q - theta P Q) / ((q : ℝ) / p - (Q : ℝ) / P)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ P Q : ℕ, 0 < P → 2 * P < Q → P.Coprime Q →
        0 < (Q : ℝ) / P - (q : ℝ) / p → (Q : ℝ) / P - (q : ℝ) / p < δ →
        0 ≤ (theta P Q - theta p q) / ((Q : ℝ) / P - (q : ℝ) / p) ∧
        (theta P Q - theta p q) / ((Q : ℝ) / P - (q : ℝ) / p) < ε)

end TruthMines.Results.CircularTheta
