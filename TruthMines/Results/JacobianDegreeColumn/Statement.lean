module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.Basic

/-!
# Statements for Even Degree Column `m : (3m - 1)` of Plane Keller Pairs

Defines the headline claim:

* `Claim.exclude_even_column`
-/

@[expose] public section

set_option autoImplicit false

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.Results.JacobianDegreeColumn

open MvPolynomial

/-- The gcd of the total degrees in ratio m : (3m−1), for even m ≥ 2, is at least 35.
There are no Newton support or coordinate hypotheses. -/
def Claim.exclude_even_column : Prop :=
  ∀ {K : Type*} [Field K] [CharZero K]
    {P Q : MvPolynomial (Fin 2) K} {m n g : ℕ} (_hg : 0 < g) (_hu : g ≤ 34)
    (_hm : 2 ≤ m) (_he : Even m) (_hn : n + 1 = 3 * m)
    (_hp : P.totalDegree = g * m) (_hq : Q.totalDegree = g * n),
    ¬ IsPlanarKellerPair P Q

end TruthMines.Results.JacobianDegreeColumn
