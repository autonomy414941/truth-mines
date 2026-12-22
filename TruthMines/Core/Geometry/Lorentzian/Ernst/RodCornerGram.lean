module

public import TruthMines.Core.Geometry.Lorentzian.Basic
public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodCornerScale

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lorentzian geometry of the Weyl area radius at a rod endpoint

The two orbit generators are the axial generator and either the stationary
generator or its constant corotating combination. The area radius is the
square root of the negative determinant of their actual Lorentzian Gram
matrix. In regular rotation / nondegenerate horizon coordinates, each
generator has its own linear vanishing factor.
-/

@[expose] public section

open scoped ContDiff Manifold

namespace TruthMines.Core.Geometry.Lorentzian.Ernst

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- The actual metric Gram matrix of the two orbit generators at one point. -/
def killingGram (g : PseudoRiemannianMetric I M) (p : M) (η ξ : TangentSpace I p) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![g.form p η η, g.form p η ξ; g.form p ξ η, g.form p ξ ξ]

/-- Weyl area radius from the stationary / axial Gram determinant. -/
def killingAreaRadius (g : PseudoRiemannianMetric I M) (p : M) (η ξ : TangentSpace I p) : ℝ :=
  √(-(killingGram g p η ξ).det)

private theorem form_smul_smul_real (g : PseudoRiemannianMetric I M) (p : M)
    (u v : ℝ) (P Q : TangentSpace I p) :
    g.form p (u • P) (v • Q) = u*v*g.form p P Q := by
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- The choice of corotating Killing generator does not change the area
radius: going from the stationary generator to `ξ + Ω • η` is a unit
determinant change of the ordered pair of vector fields. -/
theorem killingAreaRadius_corotating (g : PseudoRiemannianMetric I M) (p : M)
    (η ξ : TangentSpace I p) (Ω : ℝ) :
    killingAreaRadius g p η (ξ+Ω • η) = killingAreaRadius g p η ξ := by
  unfold killingAreaRadius
  congr 2
  simp [killingGram, Matrix.det_fin_two, map_add, map_smul, smul_eq_mul]
  ring

/-- Axial norm on a regular spacelike rotation frame with axial generator
`u • A`. Its positive coefficient is the actual metric component. -/
theorem axialNorm_of_regular_frame (g : PseudoRiemannianMetric I M) (p : M)
    (A : TangentSpace I p) (u : ℝ) :
    g.form p (u • A) (u • A) = u^2*g.form p A A := by
  simpa only [pow_two] using form_smul_smul_real g p u u A A

/-- In a regular quadrant, the Lorentzian Killing Gram area radius
contains both geometric linear factors. This uses only pointwise values
of the actual metric; no square-root coordinate asymptotic is assumed. -/
theorem killingAreaRadius_of_regular_frames (g : PseudoRiemannianMetric I M) (p : M)
    (A B : TangentSpace I p) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    killingAreaRadius g p (u • A) (v • B) =
      u*v*√((g.form p A B)^2-g.form p A A*g.form p B B) := by
  unfold killingAreaRadius killingGram
  simp only [form_smul_smul_real, g.symmetric p B A, mul_comm v u]
  simpa only [pow_two] using areaRadius_of_regular_killing_frame hu hv
    (g.form p A A) (g.form p A B) (g.form p B B)

theorem killingGramFactor_pos (g : PseudoRiemannianMetric I M) (p : M)
    (A B : TangentSpace I p) (hA : 0 < g.form p A A) (hB : g.form p B B < 0) :
    0 < √((g.form p A B)^2-g.form p A A*g.form p B B) := by
  apply Real.sqrt_pos.mpr
  linarith only [sq_nonneg (g.form p A B),mul_neg_of_pos_of_neg hA hB]

end

end TruthMines.Core.Geometry.Lorentzian.Ernst
