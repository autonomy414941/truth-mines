module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Prime.Defs
public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.Basic

/-!
# Statements for Small Prime Divisors for Consecutive Reduced Degrees of Plane Keller Pairs

Defines the headline claim:

* `Claim.exclude_consecutive`
-/

@[expose] public section

set_option autoImplicit false

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.Results.JacobianConsecutive

open MvPolynomial

/-- In the consecutive case with the smaller multiplier larger than the gap,
that multiplier must have a prime divisor at most half the gap. -/
def Claim.exclude_consecutive : Prop :=
  ∀ {K : Type*} [Field K] [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    {g m : ℕ} (_hg : 0 < g) (_hlt : g < m)
    (_hp : P.totalDegree = g * m) (_hq : Q.totalDegree = g * (m + 1))
    (_h : IsPlanarKellerPair P Q),
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 2 * p ≤ g

end TruthMines.Results.JacobianConsecutive
