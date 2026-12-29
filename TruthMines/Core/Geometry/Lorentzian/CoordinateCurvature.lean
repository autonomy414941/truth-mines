module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Curvature in a finite coordinate frame

These are component formulas, parameterized by the chart's partial derivatives
`D i f x`. This lets a chart use either a product or a Euclidean norm without
transporting fields across a change of model. No regularity or signature
assumption is needed to form the expressions. As with matrix inversion in
Mathlib, their geometric interpretation requires a nonsingular metric.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.Geometry.Lorentzian.Coordinate

variable {E ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : ι → (E → ℝ) → E → ℝ)

/-- Levi-Civita coefficients with the upper index first. -/
def christoffel (g : E → Matrix ι ι ℝ) (x : E) (a i j : ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ k, (g x)⁻¹ a k *
    (D i (fun y => g y j k) x + D j (fun y => g y i k) x - D k (fun y => g y i j) x)

/-- Cancel inverse-metric raising with its factor of one half, as in the
Levi-Civita and Palatini formulas. -/
theorem contract_half_inverse (A : Matrix ι ι ℝ) (h : A.det ≠ 0) (v : ι → ℝ) (a : ι) :
    ∑ b, A a b * ((1 / 2 : ℝ) * ∑ k, A⁻¹ b k * v k) = (1 / 2 : ℝ) * v a := by
  change (A.mulVec ((1 / 2 : ℝ) • ((A⁻¹).mulVec v))) a = (1 / 2 : ℝ) * v a
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]
  rfl

/-- Lower the first index by cancelling the inverse as a matrix product. -/
theorem lower_christoffel {g : E → Matrix ι ι ℝ} {x : E} (h : (g x).det ≠ 0) (a i j : ι) :
    ∑ b, g x a b * christoffel D g x b i j =
      (1 / 2 : ℝ) * (D i (fun y => g y j a) x + D j (fun y => g y i a) x -
        D a (fun y => g y i j) x) :=
  contract_half_inverse (g x) h (fun k =>
    D i (fun y => g y j k) x + D j (fun y => g y i k) x - D k (fun y => g y i j) x) a

variable (Γ : E → ι → ι → ι → ℝ)

/-- Component `a` of the covariant derivative of `Y` in direction `i`. -/
def covariant (Y : E → ι → ℝ) (x : E) (i a : ι) : ℝ :=
  D i (fun y => Y y a) x + ∑ b, Γ x a i b * Y x b

/-- Components of `R(∂ᵢ, ∂ⱼ) ∂ᵦ`, in that sign convention. -/
def riemann (x : E) (a b i j : ι) : ℝ :=
  D i (fun y => Γ y a j b) x - D j (fun y => Γ y a i b) x +
    ∑ k, (Γ x a i k * Γ x k j b - Γ x a j k * Γ x k i b)

/-- Trace the output against the first curvature direction. -/
def ricci (R : E → ι → ι → ι → ι → ℝ) (x : E) (i j : ι) : ℝ :=
  ∑ a, R x a i a j

end TruthMines.Core.Geometry.Lorentzian.Coordinate
