module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import TruthMines.Results.JacobianConjecture.Statement
public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.Calculus


/-!
# Reduced Newton polygons for the planar Jacobian problem

The general bivariate vocabulary and bracket calculus come from Core.
This module supplies the specific Case 1 and Case 2 lattice regions and
support-containment implications for the adopted reduced-polygon results.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianConjecture

open MvPolynomial


/-! ### Reduced Newton polygons of GGHV Proposition 4.3 (`(8, 28)` / degree pair `(72, 108)`) -/

/-- Lattice points of `conv{(0, 0), (1, 0), (8, 14), (8, 16)}` (Case 2 polygon `N(P)`,
25 lattice points, Darboux bands `2i - j ∈ {0, 1, 2}`). -/
def inCaseTwoPolygonP (i j : ℕ) : Prop :=
  i ≤ 8 ∧ j ≤ 2 * i ∧ 2 * i ≤ j + 2

/-- Lattice points of `conv{(0, 0), (2, 1), (12, 21), (12, 24)}` (Case 2 polygon `N(Q)`,
47 lattice points, Darboux bands `2i - j ∈ {0, 1, 2, 3}`). -/
def inCaseTwoPolygonQ (i j : ℕ) : Prop :=
  i ≤ 12 ∧ j ≤ 2 * i ∧ 2 * i ≤ j + 3 ∧ i ≤ 2 * j

theorem inCaseTwoPolygonP_subset_caseOne {i j : ℕ} (h : inCaseTwoPolygonP i j) :
    inCaseOnePolygonP i j := by
  rcases h with ⟨hi, hj, hlo⟩
  exact ⟨hi, by omega, hlo⟩

theorem inCaseTwoPolygonQ_subset_caseOne {i j : ℕ} (h : inCaseTwoPolygonQ i j) :
    inCaseOnePolygonQ i j := by
  rcases h with ⟨hi, hj, hlo, haxis⟩
  exact ⟨hi, by omega, hlo, haxis⟩

theorem supportedIn_caseOneP_of_caseTwoP {R : Type*} [CommRing R] {P : MvPolynomial (Fin 2) R}
    (hP : SupportedIn inCaseTwoPolygonP P) :
    SupportedIn inCaseOnePolygonP P :=
  fun d hd => inCaseTwoPolygonP_subset_caseOne (hP d hd)

theorem supportedIn_caseOneQ_of_caseTwoQ {R : Type*} [CommRing R] {Q : MvPolynomial (Fin 2) R}
    (hQ : SupportedIn inCaseTwoPolygonQ Q) :
    SupportedIn inCaseOnePolygonQ Q :=
  fun d hd => inCaseTwoPolygonQ_subset_caseOne (hQ d hd)

end TruthMines.JacobianConjecture
