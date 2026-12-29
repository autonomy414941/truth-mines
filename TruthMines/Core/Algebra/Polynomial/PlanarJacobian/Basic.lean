/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Tactic.FinCases

/-! # Planar polynomial Jacobian and bivariate coordinate conventions.

The determinant is taken in the ordered variables zero and one. A Keller pair
means this determinant is the image of a unit of the base commutative ring.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Algebra.PlanarJacobian

open MvPolynomial

section MonomialsAndBracket

variable {R : Type*} [CommRing R]

/-- Bivariate exponent `(i, j) : Fin 2 →₀ ℕ` representing `x^i y^j`. -/
noncomputable def xyExp (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i, j]

/-- Coefficient of `x^i y^j` in `P : MvPolynomial (Fin 2) R`. -/
noncomputable def coeffXY (P : MvPolynomial (Fin 2) R) (i j : ℕ) : R :=
  P.coeff (xyExp i j)

/-- The planar Jacobian bracket `[P, Q] = P_x Q_y - P_y Q_x`. -/
noncomputable def jacobianBracket (P Q : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  pderiv (0 : Fin 2) P * pderiv (1 : Fin 2) Q - pderiv (1 : Fin 2) P * pderiv (0 : Fin 2) Q

/-- A pair `(P, Q)` of bivariate polynomials is a planar Keller pair if its Jacobian determinant is
an invertible constant. -/
def IsPlanarKellerPair (P Q : MvPolynomial (Fin 2) R) : Prop :=
  ∃ κ : Rˣ, jacobianBracket P Q = C (κ : R)

/-- Support containment of a bivariate polynomial inside a lattice region `S : ℕ → ℕ → Prop`. -/
def SupportedIn (S : ℕ → ℕ → Prop) (P : MvPolynomial (Fin 2) R) : Prop :=
  ∀ d ∈ P.support, S (d 0) (d 1)

end MonomialsAndBracket

end TruthMines.Core.Algebra.PlanarJacobian
