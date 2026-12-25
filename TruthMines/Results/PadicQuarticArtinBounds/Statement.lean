module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Statements for the Improved Dyadic Quartic Artin Bound (`v₄(2) ≤ 2653`)

Every homogeneous degree-4 polynomial `F : MvPolynomial (Fin n) ℚ_[2]` in `n > 2653` variables
over the 2-adic rationals `ℚ_[2]` admits a nontrivial zero `x ≠ 0` with `MvPolynomial.eval x F = 0`,
improving Dumke (2014) (`v₄(2) ≤ 3191`) by 538 variables.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.PadicQuarticArtinBounds

/-- **Improved Dyadic Quartic Artin Bound (`v₄(2) ≤ 2653`)**:
every homogeneous quartic polynomial `F : MvPolynomial (Fin n) ℚ_[2]` (`F.IsHomogeneous 4`)
in `n > 2653` variables over the 2-adic rationals `ℚ_[2]` admits a nontrivial zero `x ≠ 0`
with `MvPolynomial.eval x F = 0`. -/
def Claim.dyadic_quartic_artin_bound : Prop :=
  ∀ {n : ℕ}, 2653 < n →
    ∀ (F : MvPolynomial (Fin n) ℚ_[2]), F.IsHomogeneous 4 →
      ∃ x : Fin n → ℚ_[2], x ≠ 0 ∧ MvPolynomial.eval x F = 0

end TruthMines.Results.PadicQuarticArtinBounds
