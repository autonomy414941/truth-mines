import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# A rank-one convex quartic form on `ℝ^{2×2}` that is neither SOSRC nor polyconvex

Statement skeleton for early feedback (work in progress, proofs not yet written).

* `RankOneConvex f`: `f` is convex along every rank-one line `t ↦ A + t • (a ⊗ b)`.
* `Polyconvex f` (Ball): `f X = g (X, det X)` for a convex `g` defined on a convex set
  containing the graph of `det` (this covers extended-valued convex `g`).
* `SOSRC p` (Gammer, arXiv:2611.35338, Definition 1.1): there are real polynomials
  `r ν (A, a, b)` with `D²p(A)[a ⊗ b, a ⊗ b] = ∑ ν, r ν (A, a, b) ^ 2` for all `A, a, b`.

The explicit quartic form `fs` has rational coefficients.  Planned proofs:
* rank-one convexity from an exact identity
  `|a|²|b|² · D²fs(X)[a ⊗ b, a ⊗ b] = zᵀ Q z` with a rational positive definite `36 × 36`
  matrix `Q` on the monomials `X_i a_j a_k b_l b_m`;
* `¬ SOSRC fs` from a multidegree argument (every `r ν` is trilinear in `(X, a, b)`) and a
  rational pseudo-moment functional `y` whose `16 × 16` moment matrix is positive definite
  while `y (D²fs[a ⊗ b, a ⊗ b]) = -2500005691 / 25000000000 < 0`;
* `¬ Polyconvex fs` from six rational matrices `X_i` and weights `λ_i ≥ 0` with
  `∑ λ_i (X_i, det X_i) = (A, det A)` and `fs A > ∑ λ_i fs X_i` (Jensen for `g`).
-/

open Matrix MvPolynomial

namespace TruthMines.MorreyQuarticSOSRC

/-- Real polynomials in the four entries of a `2 × 2` matrix. -/
abbrev Poly := MvPolynomial (Fin 2 × Fin 2) ℝ

/-- Evaluation of a polynomial at a matrix. -/
noncomputable def evalM (p : Poly) (X : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  eval (fun ij => X ij.1 ij.2) p

/-- Rank-one convexity: convexity along every rank-one line. -/
def RankOneConvex (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ) : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ),
    ConvexOn ℝ Set.univ (fun t : ℝ => f (A + t • vecMulVec a b))

/-- Polyconvexity on `2 × 2` matrices. -/
def Polyconvex (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ) : Prop :=
  ∃ (D : Set (Matrix (Fin 2) (Fin 2) ℝ × ℝ)) (g : Matrix (Fin 2) (Fin 2) ℝ × ℝ → ℝ),
    ConvexOn ℝ D g ∧ (∀ X, (X, X.det) ∈ D) ∧ ∀ X, f X = g (X, X.det)

/-- The rank-one second variation `D²p(A)[a ⊗ b, a ⊗ b]`. -/
noncomputable def rankOneHessian (p : Poly) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (a b : Fin 2 → ℝ) : ℝ :=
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

theorem fs_rankOneConvex : RankOneConvex (evalM fs) := by
  sorry

theorem fs_not_SOSRC : ¬ SOSRC fs := by
  sorry

theorem fs_not_polyconvex : ¬ Polyconvex (evalM fs) := by
  sorry

/-- Headline: a rank-one convex quartic form on `ℝ^{2×2}` outside both SOSRC and the
polyconvex class. -/
theorem exists_quartic_form_rankOneConvex_not_SOSRC_not_polyconvex :
    ∃ p : Poly, MvPolynomial.IsHomogeneous p 4 ∧ RankOneConvex (evalM p) ∧ ¬ SOSRC p ∧
      ¬ Polyconvex (evalM p) :=
  ⟨fs, fs_isHomogeneous, fs_rankOneConvex, fs_not_SOSRC, fs_not_polyconvex⟩

end TruthMines.MorreyQuarticSOSRC
