import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# An anisotropic quasiconvex quartic form on `ℝ^{2×2}` that is neither polyconvex nor SOSRC

Statement skeleton for early feedback (work in progress, proofs not yet written).

* `Quasiconvex f` (Morrey): `f A ≤ ∫_{(0,1)²} f (A + Dφ)` for every `C¹` map
  `φ : ℝ² → ℝ²` with compact support in the open unit square.
* `Polyconvex f` (Ball): `f X = g (X, det X)` for a convex `g` on a convex set containing the
  graph of `det` (this covers extended-valued convex `g`).
* `SOSRC p` (Gammer, arXiv:2611.35338, Definition 1.1): `D²p(A)[a ⊗ b, a ⊗ b]` is a finite
  sum of squares of real polynomials in `(A, a, b)`.

`fs` is an explicit quartic form with rational coefficients.  Planned proof of
`Quasiconvex (evalM fs)` (exact rational certificate, independently re-verified):
* (flow part) quartic forms `q_p`, `p = (i ≤ j)`, such that for every `A` the form
  `q_A = ∑ A_i A_j q_p` satisfies the pointwise heat-flow dissipation inequality
  `V_{q_A}(X, H) · ΔH + N_A(X, H) ≥ 0`, where `V^i = ∂_m [∂q/∂X_{im}(Du)]` is written in
  `(X, H) = (Du, D²u)` and `N_A` is an explicit null Lagrangian
  `∂₁(G(Du) · ∂₂Du) - ∂₂(G(Du) · ∂₁Du)`.  Certified by an exact identity
  `∑ A_i A_j (V_{q_p} · ΔH + N_p) = m_Fᵀ Q_F m_F` with a rational positive definite
  `96 × 96` matrix on the monomials `A_a X_b H_c`.  Along the heat flow `u_t = Δu` the map
  `t ↦ ∫ q_A(B + Du_t)` is non-increasing, so every `q_A` is quasiconvex.
* (minorant part) an exact identity
  `|A|² E^{fs}_A(Y) = c(A) det Y + E^{q_A}_A(Y) + (1/200) |A|² E^{|X|⁴}_A(Y) + m_Yᵀ Q_Y m_Y`
  with `E^f_A(Y) = f(A+Y) - f(A) - Df(A)Y`, a rational quartic form `c`, and a rational
  positive definite `80 × 80` matrix `Q_Y`.  Integrating with `Y = Dφ` gives quasiconvexity
  at every `A ≠ 0`, and `A = 0` follows by continuity.
* `¬ Polyconvex (evalM fs)`: six rational matrices and weights (finite Jensen inequality).
* `¬ SOSRC fs`: multidegree argument plus a rational pseudo-moment functional with positive
  definite `16 × 16` moment matrix.
-/

open Matrix MvPolynomial MeasureTheory

namespace TruthMines.MorreyQuarticQC

/-- Real polynomials in the four entries of a `2 × 2` matrix. -/
abbrev Poly := MvPolynomial (Fin 2 × Fin 2) ℝ

/-- Evaluation of a polynomial at a matrix. -/
noncomputable def evalM (p : Poly) (X : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  eval (fun ij => X ij.1 ij.2) p

/-- The Jacobian matrix `(∂ⱼ φᵢ)` of `φ : ℝ² → ℝ²` at `x`. -/
noncomputable def jac (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i

/-- The open unit square `(0,1)²`. -/
def unitSquare : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ => Set.Ioo 0 1

/-- Quasiconvexity in the sense of Morrey, tested with `C¹` maps compactly supported in the
open unit square (the square has measure one). -/
def Quasiconvex (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ) : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
    ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ unitSquare →
      f A ≤ ∫ x in unitSquare, f (A + jac φ x)

/-- Polyconvexity on `2 × 2` matrices. -/
def Polyconvex (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ) : Prop :=
  ∃ (D : Set (Matrix (Fin 2) (Fin 2) ℝ × ℝ)) (g : Matrix (Fin 2) (Fin 2) ℝ × ℝ → ℝ),
    ConvexOn ℝ D g ∧ (∀ X, (X, X.det) ∈ D) ∧ ∀ X, f X = g (X, X.det)

/-- The rank-one second variation `D²p(A)[a ⊗ b, a ⊗ b]`. -/
noncomputable def rankOneHessian (p : Poly) (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) : ℝ :=
  ∑ ij : Fin 2 × Fin 2, ∑ kl : Fin 2 × Fin 2,
    evalM (pderiv ij (pderiv kl p)) A * (a ij.1 * b ij.2) * (a kl.1 * b kl.2)

/-- Sum-of-squares rank-one convexity (Gammer, arXiv:2611.35338, Definition 1.1). -/
def SOSRC (p : Poly) : Prop :=
  ∃ (N : ℕ) (r : Fin N → MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ℝ),
    ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ),
      rankOneHessian p A a b =
        ∑ ν, (eval (Sum.elim (fun ij => A ij.1 ij.2) (Sum.elim a b)) (r ν)) ^ 2

/-- The explicit quartic form (coordinates `X (i, j)` = entry `(i+1, j+1)`). -/
noncomputable def fs : Poly :=
  C (1161 / 1000 : ℝ) * X (1, 1) ^ 4
    + C (1191 / 1000 : ℝ) * X (1, 0) * X (1, 1) ^ 3
    + C (1763 / 500 : ℝ) * X (1, 0) ^ 2 * X (1, 1) ^ 2
    + C (1181 / 500 : ℝ) * X (1, 0) ^ 3 * X (1, 1)
    + C (93 / 100 : ℝ) * X (1, 0) ^ 4
    + C (-93 / 100 : ℝ) * X (0, 1) * X (1, 1) ^ 3
    + C (457 / 250 : ℝ) * X (0, 1) * X (1, 0) * X (1, 1) ^ 2
    + C (-137 / 50 : ℝ) * X (0, 1) * X (1, 0) ^ 2 * X (1, 1)
    + C (-1411 / 1000 : ℝ) * X (0, 1) * X (1, 0) ^ 3
    + C (699 / 500 : ℝ) * X (0, 1) ^ 2 * X (1, 1) ^ 2
    + C (3 / 25 : ℝ) * X (0, 1) ^ 2 * X (1, 0) * X (1, 1)
    + C (7649 / 1000 : ℝ) * X (0, 1) ^ 2 * X (1, 0) ^ 2
    + C (-521 / 1000 : ℝ) * X (0, 1) ^ 3 * X (1, 1)
    + C (-1389 / 1000 : ℝ) * X (0, 1) ^ 3 * X (1, 0)
    + C (1179 / 1000 : ℝ) * X (0, 1) ^ 4
    + C (99 / 500 : ℝ) * X (0, 0) * X (1, 1) ^ 3
    + C (9191 / 1000 : ℝ) * X (0, 0) * X (1, 0) * X (1, 1) ^ 2
    + C (4757 / 500 : ℝ) * X (0, 0) * X (1, 0) ^ 2 * X (1, 1)
    + C (959 / 250 : ℝ) * X (0, 0) * X (1, 0) ^ 3
    + C (-83 / 125 : ℝ) * X (0, 0) * X (0, 1) * X (1, 1) ^ 2
    + C (-20 : ℝ) * X (0, 0) * X (0, 1) * X (1, 0) * X (1, 1)
    + C (-27 / 40 : ℝ) * X (0, 0) * X (0, 1) * X (1, 0) ^ 2
    + C (-717 / 1000 : ℝ) * X (0, 0) * X (0, 1) ^ 2 * X (1, 1)
    + C (-2711 / 1000 : ℝ) * X (0, 0) * X (0, 1) ^ 2 * X (1, 0)
    + C (339 / 200 : ℝ) * X (0, 0) * X (0, 1) ^ 3
    + C (501 / 25 : ℝ) * X (0, 0) ^ 2 * X (1, 1) ^ 2
    + C (12421 / 1000 : ℝ) * X (0, 0) ^ 2 * X (1, 0) * X (1, 1)
    + C (8647 / 1000 : ℝ) * X (0, 0) ^ 2 * X (1, 0) ^ 2
    + C (-1387 / 500 : ℝ) * X (0, 0) ^ 2 * X (0, 1) * X (1, 1)
    + C (-5637 / 1000 : ℝ) * X (0, 0) ^ 2 * X (0, 1) * X (1, 0)
    + C (1623 / 1000 : ℝ) * X (0, 0) ^ 2 * X (0, 1) ^ 2
    + C (5459 / 500 : ℝ) * X (0, 0) ^ 3 * X (1, 1)
    + C (1597 / 200 : ℝ) * X (0, 0) ^ 3 * X (1, 0)
    + C (-73 / 40 : ℝ) * X (0, 0) ^ 3 * X (0, 1)
    + C (4339 / 1000 : ℝ) * X (0, 0) ^ 4

theorem fs_isHomogeneous : MvPolynomial.IsHomogeneous fs 4 := by
  sorry

/-- Main claim: `fs` is quasiconvex. -/
theorem fs_quasiconvex : Quasiconvex (evalM fs) := by
  sorry

theorem fs_not_polyconvex : ¬ Polyconvex (evalM fs) := by
  sorry

theorem fs_not_SOSRC : ¬ SOSRC fs := by
  sorry

/-- Headline: a quasiconvex quartic form on `ℝ^{2×2}` that is neither polyconvex nor SOSRC. -/
theorem exists_quartic_form_quasiconvex_not_polyconvex_not_SOSRC :
    ∃ p : Poly, MvPolynomial.IsHomogeneous p 4 ∧ Quasiconvex (evalM p) ∧
      ¬ Polyconvex (evalM p) ∧ ¬ SOSRC p :=
  ⟨fs, fs_isHomogeneous, fs_quasiconvex, fs_not_polyconvex, fs_not_SOSRC⟩

end TruthMines.MorreyQuarticQC
