/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Ring

/-!
# Horizontal lift and its curvature in a stationary bundle chart

In a local fibre coordinate `s` the horizontal space is the kernel of
`ds − A`. Its failure to be tangent to a hypersurface is computed using the
actual Lie bracket. Vertical differentiation nevertheless annihilates pullbacks
from the orbit space. These are distinct assertions.
-/
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
namespace HorizontalLift

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The field marking the horizontal copy of a vector field in the given chart. -/
def lift (A : E → E →L[ℝ] ℝ) (X : E → E) (p : ℝ × E) : ℝ × E :=
  (A p.2 (X p.2), X p.2)

/-- The curvature two-form evaluated on base vectors; this is the ordinary
exterior derivative of the scalar connection potential in linear coordinates. -/
def twist (A : E → E →L[ℝ] ℝ) (p u v : E) : ℝ :=
  fderiv ℝ A p u v - fderiv ℝ A p v u

/-- No choice of horizontal integral manifold is made. The restriction of
the stationary metric to the graph of the connection is the orbit metric. -/
def stationaryPair (A : E →L[ℝ] ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ)
    (N : ℝ) (u v : ℝ × E) : ℝ :=
  h u.2 v.2 - N ^ 2 * (u.1 - A u.2) * (v.1 - A v.2)

theorem horizontal_isometry (A : E →L[ℝ] ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ)
    (N : ℝ) (u v : E) : stationaryPair A h N (A u,u) (A v,v) = h u v := by
  simp [stationaryPair]

theorem vertical_orthogonal_horizontal (A : E →L[ℝ] ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ)
    (N b : ℝ) (v : E) : stationaryPair A h N (b,0) (A v,v) = 0 := by
  simp [stationaryPair]

private theorem fderiv_lift (A : E → E →L[ℝ] ℝ) (X : E → E) (p u : ℝ × E)
    (hA : DifferentiableAt ℝ A p.2) (hX : DifferentiableAt ℝ X p.2) :
    fderiv ℝ (lift A X) p u =
      (A p.2 (fderiv ℝ X p.2 u.2) + fderiv ℝ A p.2 u.2 (X p.2),
        fderiv ℝ X p.2 u.2) := by
  have hπ : HasFDerivAt (@Prod.snd ℝ E) (ContinuousLinearMap.snd ℝ ℝ E) p :=
    hasFDerivAt_snd
  have H := ((hA.hasFDerivAt.clm_apply hX.hasFDerivAt).prodMk hX.hasFDerivAt).comp p hπ
  change fderiv ℝ ((fun x : E => (A x (X x), X x)) ∘ Prod.snd) p u = _
  rw [H.fderiv]
  rfl

/-- The vertical term is an output of the Lie bracket, not an assumed
torsion tensor. Its sign corresponds to the convention `ds − A`. -/
theorem bracket_lift (A : E → E →L[ℝ] ℝ) (X Y : E → E) (p : ℝ × E)
    (hA : DifferentiableAt ℝ A p.2) (hX : DifferentiableAt ℝ X p.2)
    (hY : DifferentiableAt ℝ Y p.2) :
    VectorField.lieBracket ℝ (lift A X) (lift A Y) p =
      lift A (VectorField.lieBracket ℝ X Y) p + (twist A p.2 (X p.2) (Y p.2),0) := by
  unfold VectorField.lieBracket
  rw [fderiv_lift A Y p _ hA hY, fderiv_lift A X p _ hA hX]
  apply Prod.ext
  · change _ - _ = A p.2 (_ - _) + (_ - _)
    rw [map_sub]
    dsimp [lift]
    ring
  · simp [lift]

/-- Twist prevents involutivity precisely when it does not vanish on the
chosen pair. -/
theorem bracket_horizontal_iff (A : E → E →L[ℝ] ℝ) (X Y : E → E) (p : ℝ × E)
    (hA : DifferentiableAt ℝ A p.2) (hX : DifferentiableAt ℝ X p.2)
    (hY : DifferentiableAt ℝ Y p.2) :
    let b := VectorField.lieBracket ℝ (lift A X) (lift A Y) p
    b.1 = A p.2 b.2 ↔ twist A p.2 (X p.2) (Y p.2) = 0 := by
  dsimp only
  rw [bracket_lift A X Y p hA hX hY]
  simp [lift]

/-- Basic spinors differentiate along the lifted field as on the quotient. -/
theorem basic_derivative (ψ : E → F) (p u : ℝ × E) (hψ : DifferentiableAt ℝ ψ p.2) :
    fderiv ℝ (ψ ∘ Prod.snd : ℝ × E → F) p u = fderiv ℝ ψ p.2 u.2 := by
  rw [(hψ.hasFDerivAt.comp p hasFDerivAt_snd).fderiv]
  rfl

theorem bracket_basic_derivative (A : E → E →L[ℝ] ℝ) (X Y : E → E)
    (ψ : E → F) (p : ℝ × E) (hA : DifferentiableAt ℝ A p.2)
    (hX : DifferentiableAt ℝ X p.2) (hY : DifferentiableAt ℝ Y p.2)
    (hψ : DifferentiableAt ℝ ψ p.2) :
    fderiv ℝ (ψ ∘ Prod.snd : ℝ × E → F) p (VectorField.lieBracket ℝ (lift A X) (lift A Y) p) =
      fderiv ℝ ψ p.2 (VectorField.lieBracket ℝ X Y p.2) := by
  rw [basic_derivative _ _ _ hψ, bracket_lift A X Y p hA hX hY]
  simp [lift]

/-- On a real three-dimensional orbit chart take `A = x dy`. The curvature
is one on the coordinate x,y directions, at every point. -/
theorem nonintegrable_three_chart (p : ℝ × ℝ × ℝ) :
    let eˣ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let eʸ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let A := eˣ.smulRight eʸ
    twist (A : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) →L[ℝ] ℝ) p (1,0,0) (0,1,0) = 1 := by
  dsimp only
  unfold twist
  rw [ContinuousLinearMap.fderiv]
  norm_num

end HorizontalLift
end TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
end
