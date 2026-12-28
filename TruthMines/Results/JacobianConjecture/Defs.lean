module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import TruthMines.Results.JacobianConjecture.Statement


/-!
# Planar Jacobian Conjecture and the `(72, 108)` Reduced Polygons

Foundational definitions for the two-dimensional Jacobian Conjecture in characteristic zero and
the two reduced Newton polygon configurations of Guccione, Guccione, Horruitiner, and Valqui
(`arXiv:2204.14178`, Proposition 4.3, root-corner case `(8, 28)` with `(m, n) = (3, 2)`), which
represent the unique unresolved total-degree pair `(72, 108)` (up to exchange) below maximum
component degree `125`.

- `xyExp i j`: exponent vector `(i, j) : Fin 2 →₀ ℕ` for `x^i y^j` in `MvPolynomial (Fin 2) R`.
- `monomXY i j c`: monomial `c * x^i * y^j` in `MvPolynomial (Fin 2) R`.
- `coeffXY P i j`: coefficient of `x^i y^j` in `P`.
- `jacobianBracket P Q`: planar Jacobian determinant `∂P/∂x · ∂Q/∂y - ∂P/∂y · ∂Q/∂x`.
- `IsPlanarKellerPair P Q`: constant-unit Jacobian condition `∃ κ : Rˣ, jacobianBracket P Q = C κ`.
- `inCaseOnePolygonP`, `inCaseOnePolygonQ`, `inCaseTwoPolygonP`, `inCaseTwoPolygonQ`: exact lattice
  convex hulls of the two reduced polygon pairs of `arXiv:2204.14178`, Proposition 4.3.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConjecture

open MvPolynomial

section MonomialsAndBracket

variable {R : Type*} [CommRing R]

@[simp]
theorem xyExp_zero (i j : ℕ) : xyExp i j 0 = i := by
  simp [xyExp]

@[simp]
theorem xyExp_one (i j : ℕ) : xyExp i j 1 = j := by
  simp [xyExp]

@[simp]
theorem xyExp_zero_zero : xyExp 0 0 = 0 := by
  ext k
  fin_cases k <;> simp [xyExp]

theorem xyExp_add (i₁ j₁ i₂ j₂ : ℕ) :
    xyExp i₁ j₁ + xyExp i₂ j₂ = xyExp (i₁ + i₂) (j₁ + j₂) := by
  ext k
  fin_cases k <;> simp [xyExp]

theorem xyExp_inj {i₁ j₁ i₂ j₂ : ℕ} (h : xyExp i₁ j₁ = xyExp i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨?_, ?_⟩
  · simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  · simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h

/-- Monomial `c * x^i * y^j` in `MvPolynomial (Fin 2) R`. -/
noncomputable def monomXY (i j : ℕ) (c : R) : MvPolynomial (Fin 2) R :=
  monomial (xyExp i j) c

@[simp]
theorem jacobianBracket_self (P : MvPolynomial (Fin 2) R) :
    jacobianBracket P P = 0 := by
  unfold jacobianBracket
  ring

theorem jacobianBracket_skew (P Q : MvPolynomial (Fin 2) R) :
    jacobianBracket P Q = -jacobianBracket Q P := by
  unfold jacobianBracket
  ring

theorem jacobianBracket_add_right (P Q₁ Q₂ : MvPolynomial (Fin 2) R) :
    jacobianBracket P (Q₁ + Q₂) = jacobianBracket P Q₁ + jacobianBracket P Q₂ := by
  unfold jacobianBracket
  simp only [map_add]
  ring

theorem jacobianBracket_add_left (P₁ P₂ Q : MvPolynomial (Fin 2) R) :
    jacobianBracket (P₁ + P₂) Q = jacobianBracket P₁ Q + jacobianBracket P₂ Q := by
  unfold jacobianBracket
  simp only [map_add]
  ring

@[simp]
theorem jacobianBracket_C_right (P : MvPolynomial (Fin 2) R) (c : R) :
    jacobianBracket P (C c) = 0 := by
  unfold jacobianBracket
  simp

@[simp]
theorem jacobianBracket_C_left (c : R) (Q : MvPolynomial (Fin 2) R) :
    jacobianBracket (C c) Q = 0 := by
  unfold jacobianBracket
  simp

theorem coeffXY_eq_zero_of_not_mem {S : ℕ → ℕ → Prop} {P : MvPolynomial (Fin 2) R}
    (hP : SupportedIn S P) {i j : ℕ} (hij : ¬ S i j) :
    coeffXY P i j = 0 := by
  unfold coeffXY
  by_contra hne
  have hmem : xyExp i j ∈ P.support := mem_support_iff.mpr hne
  have hS := hP (xyExp i j) hmem
  simp only [xyExp_zero, xyExp_one] at hS
  exact hij hS

end MonomialsAndBracket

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
