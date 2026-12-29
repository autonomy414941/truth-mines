module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Prime.Defs
public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.Basic

/-!
# Statements for Total Degrees Just Above a Ratio of Two

Defines the headline claim:

* `Claim.small_remainder`
-/

@[expose] public section

set_option autoImplicit false

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.Results.JacobianDoubleGap

open MvPolynomial

/-- If the second degree is just above twice the first, the remainder
divides the first degree and the quotient has a small prime factor. -/
def Claim.small_remainder : Prop :=
  ∀ {K : Type*} [Field K] [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    {a t : ℕ} (_ht : 0 < t) (_hgap : 2 * t ^ 2 < a)
    (_hp : P.totalDegree = a) (_hq : Q.totalDegree = 2 * a + t)
    (_h : IsPlanarKellerPair P Q),
    t ∣ a ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a / t ∧ 3 * p ≤ t

end TruthMines.Results.JacobianDoubleGap
