module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Basic

/-!
# Statements for Reciprocal Progressions Over Finite Fields

Declares the unnormalized reciprocal-progression discrepancy (`discrepancy`) and the
`L²` decay bound with exponent `1/6` (`Claim.reciprocal_roth`).
-/

@[expose] public section

namespace TruthMines.Results.ReciprocalRoth

/-- The unnormalized sum at x minus q times the product of means.
The value y = 0 is excluded. -/
noncomputable def discrepancy {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (c : F) (f g : F → ℂ) (x : F) : ℂ :=
  (∑ y ∈ Finset.univ.erase (0 : F), f (x + y) * g (x + c / y)) -
    (∑ u, f u) * (∑ v, g v) / Fintype.card F

/-- With normalized counting measure and the average divided by q, the L² discrepancy is
at most `10 q^(-1/6)` times the two L² norms. -/
def Claim.reciprocal_roth.{u} : Prop :=
  ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] (c : F), c ≠ 0 →
    ∀ (f g : F → ℂ),
      (∑ x, Complex.normSq (discrepancy c f g x)) ^ 3 ≤
        10 ^ 6 * (Fintype.card F : ℝ) ^ 2 *
          ((∑ x, Complex.normSq (f x)) * ∑ x, Complex.normSq (g x)) ^ 3

end TruthMines.Results.ReciprocalRoth
