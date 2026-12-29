module

public import TruthMines.Results.JacobianConjecture.Statement

/-!
# Open Conjecture for the Planar Jacobian Conjecture at Degree Pair `(72, 108)`

The four settled theorem suites live in `Statement.lean` and `Solution.lean`.
-/

@[expose] public section

set_option autoImplicit false

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.Results.JacobianConjecture

open TruthMines.JacobianConjecture

/-- **Full unconditional planar Jacobian Conjecture at total-degree pair `(72, 108)`**
(Keller 1939; Guccione–Guccione–Horruitiner–Valqui, `arXiv:2204.14178`): over any field `K` of
characteristic zero, no planar Keller pair `(P₀, Q₀)` in `MvPolynomial (Fin 2) K` has total degrees
`(deg P₀, deg Q₀) = (72, 108)`. -/
def PlanarJacobianConjectureDegree72And108Unconditional : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    ¬ ∃ P₀ Q₀ : MvPolynomial (Fin 2) K,
        IsPlanarKellerPair P₀ Q₀ ∧
        P₀.totalDegree = 72 ∧
        Q₀.totalDegree = 108

end TruthMines.Results.JacobianConjecture
