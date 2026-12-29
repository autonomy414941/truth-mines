module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.Basic

/-!
# Statements for the Even Part of Family F11 for the Plane Jacobian Conjecture

The chain in Guccione, Guccione, Horruitiner and Valqui, arXiv:1708.07936,
§5, row F11, starts at `(7, 21)`, runs to `(1, 0)` and ends at `(13/7, 3)`.
We specify the initial face in the original polynomial coordinates and the headline claim:

* `Claim.exclude_even_F11`
-/

@[expose] public section

set_option autoImplicit false

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianF11

open MvPolynomial

variable {K : Type*} [Field K]

/-- The basic form of weight seven for weights (7,-2). -/
noncomputable def edge (θ : K) : MvPolynomial (Fin 2) K :=
  X 0 * (X 0 ^ 2 * X 1 ^ 7 - C θ) ^ 3

/-- Upper endpoint on the right and complete first face of the first component.
There is no upper bound on the second exponent away from the rightmost column. -/
def Profile (P : MvPolynomial (Fin 2) K) (r : ℕ) (θ c : K) : Prop :=
  (∀ d ∈ P.support, d 0 ≤ 7 * r ∧ (d 0 = 7 * r → d 1 ≤ 21 * r) ∧ 7 * d 0 ≤ 7 * r + 2 * d 1) ∧
  ∀ d : Fin 2 →₀ ℕ, 7 * d 0 = 7 * r + 2 * d 1 →
    P.coeff d = (C c * edge θ ^ r).coeff d

end TruthMines.JacobianF11

namespace TruthMines.Results.JacobianF11

open MvPolynomial TruthMines.JacobianF11

/-- No plane Keller pair has the F11 starting edge with even smaller multiplicity.
Only the first degree of the second component is prescribed. -/
def Claim.exclude_even_F11 : Prop :=
  ∀ {K : Type*} [Field K] [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    {m n : ℕ} (_hm : 2 ≤ m) (_he : Even m) (_hn : n + 1 = 3 * m)
    {θ a : K} (_hθ : θ ≠ 0) (_ha : a ≠ 0)
    (_hP : Profile P m θ a) (_hQ : degreeOf 0 Q = 7 * n),
    ¬ IsPlanarKellerPair P Q

end TruthMines.Results.JacobianF11
