module

public import TruthMines.Results.HybridDensity.Statement
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Local density in translated families of twists

The height and conductor budget T controls the functional equation. A
second, potentially smaller, scale measures the separation of the reduced
fractions belonging to the variable parts of the characters, and the
width of the ordinate interval. No zero-location input is imposed.
-/

@[expose] public section

namespace TruthMines.Results.TwistDensity

open HybridDensity

/-- All reduced fractions for the specified denominators have spacing
at least 1/L on the circle. For one denominator q one can take L = q.
More generally one may take an upper bound for the pairwise lcm. -/
def Spaced (D : Finset ℕ) (L : ℝ) : Prop :=
  ∀ q ∈ D, ∀ r ∈ D, ∀ i < q, ∀ j < r, i.Coprime q → j.Coprime r →
    ¬ (q = r ∧ i = j) →
    L⁻¹ ≤ ‖((i / q - j / r : ℝ) : UnitAddCircle)‖

/-- A set of twists in one translated box. The map to primitive variable
characters must be injective on the selected twists. The common multiplier
can include another character whose conductor grows with T. -/
structure Box where
  D : Finset ℕ
  L : ℝ
  H : ℝ
  center : ℝ
  variablePart : Twist → Twist
  factor : ℕ → ℂ
  positive : ∀ q ∈ D, 1 ≤ q
  one_le : 1 ≤ L
  width : 1 ≤ H
  spacing : Spaced D L
  bounded : ∀ n, ‖factor n‖ ≤ 1

def Box.Contains (B : Box) (x : Twist) : Prop :=
  (B.variablePart x).q ∈ B.D ∧
  ∀ n : ℕ, x.χ n = B.factor n * (B.variablePart x).χ n

/-- At any fixed abscissa in (1/2,3/4], count zeros with multiplicity.
The exponent is the larger of the degree cost and the cost from the
separated family. The implied constant is independent of all box data. -/
def Claim.localDensity : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ F : Family d, F.Admissible →
    ∀ σ p ε : ℝ, 1 / 2 < σ → σ ≤ 3 / 4 → 0 ≤ p → p ≤ 2 → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ B : Box, B.L * B.H ≤ T ^ p →
      ∀ Z : Finset (Twist × ℂ), Set.InjOn B.variablePart (Prod.fst '' (Z : Set (Twist × ℂ))) →
        (∀ z ∈ Z, z.1 ∈ F.twists ∧ B.Contains z.1 ∧
          (z.1.q : ℝ) * (1 + |z.2.im|) ≤ T ∧ |z.2.im - B.center| ≤ B.H ∧
          σ ≤ z.2.re ∧ z.2.re ≤ 1) →
        (∑ z ∈ Z, (analyticOrderNatAt (F.Λ z.1) z.2 : ℝ)) ≤
          C * T ^ (max (d : ℝ) (4 * p / (3 - 2 * σ)) * (1 - σ) + ε)

end TruthMines.Results.TwistDensity
