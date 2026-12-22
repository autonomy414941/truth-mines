module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodCornerGram
public import TruthMines.Core.Geometry.Lorentzian.ChartIndex
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Actual axial twist differential and its regular linear axis factor

The metric, tangent fields, and connection below are the intrinsic
Lorentzian objects. We use the volume of an oriented frame and the
raised exterior derivative of the metric dual of the axial field. The
formula is the standard contraction
`ω(w) = ε(w,η,·,·) · (dη♭)♯ / 2`.
-/

@[expose] public section

open scoped ContDiff Manifold BigOperators Matrix
open Finset Bundle

namespace TruthMines.Core.Geometry.Lorentzian.Ernst

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- Metric volume, with the given ordered basis fixing the orientation. -/
def tangentVolume4 (g : PseudoRiemannianMetric I M) (p : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I p)) :
    TangentSpace I p [⋀^Fin 4]→ₗ[ℝ] ℝ :=
  √|(ChartMetricGram.gram g p e).det| • e.det

/-- For the compatible torsion-free connection this is the exterior
derivative of the metric dual of the vector field. -/
def axialDualExteriorAt (g : PseudoRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (η : (p : M) → TangentSpace I p) (p : M) (v w : TangentSpace I p) : ℝ :=
  g.form p (D η p v) w - g.form p (D η p w) v

/-- The two raised indices of the true exterior derivative, in the same
oriented tangent frame used for the volume. -/
def raisedAxialDualExteriorAt (g : PseudoRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (η : (p : M) → TangentSpace I p) (p : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I p)) (a b : Fin 4) : ℝ :=
  let G := (ChartMetricGram.gram g p e)⁻¹
  ∑ i : Fin 4, ∑ j : Fin 4, G a i * G b j * axialDualExteriorAt g D η p (e i) (e j)

/-- The Hodge dual of the exterior derivative of the axial metric dual,
evaluated on the test vector and the explicitly supplied axial argument. -/
def axialTwistKernelAt (g : PseudoRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (η : (p : M) → TangentSpace I p) (p : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I p)) (a w : TangentSpace I p) : ℝ :=
  (1/2) * ∑ i : Fin 4, ∑ j : Fin 4, raisedAxialDualExteriorAt g D η p e i j *
    tangentVolume4 g p e ![w,a,e i,e j]

/-- The geometrical axial twist, with orientation given by the ordered frame. -/
def axialTwistAt (g : PseudoRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (η : (p : M) → TangentSpace I p) (p : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I p)) (w : TangentSpace I p) : ℝ :=
  axialTwistKernelAt g D η p e (η p) w

private theorem tangentVolume4_second_smul
    (g : PseudoRiemannianMetric I M) (p : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (w a x y : TangentSpace I p) (u : ℝ) :
    tangentVolume4 g p e ![w,u • a,x,y] = u*tangentVolume4 g p e ![w,a,x,y] := by
  have h : ![w,u • a,x,y] = Function.update ![w,a,x,y] 1 (u • a) := by
    ext k
    fin_cases k <;> simp [Function.update]
  rw [h,(tangentVolume4 g p e).map_update_smul]
  rfl

/-- The genuine axial twist has a linear regular axis factor, independently
of the behavior of the raised exterior derivative away from the axis. -/
theorem axialTwistAt_of_axis_factor
    (g : PseudoRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (η : (p : M) → TangentSpace I p) (p : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    {u : ℝ} {a : TangentSpace I p} (hη : η p=u • a) (w : TangentSpace I p) :
    axialTwistAt g D η p e w = u*axialTwistKernelAt g D η p e a w := by
  unfold axialTwistAt
  rw [hη]
  unfold axialTwistKernelAt
  simp only [tangentVolume4_second_smul]
  have equ (i j : Fin 4) :
      raisedAxialDualExteriorAt g D η p e i j * (u*tangentVolume4 g p e ![w,a,e i,e j]) =
      u * (raisedAxialDualExteriorAt g D η p e i j*tangentVolume4 g p e ![w,a,e i,e j]) := by ring
  simp only [equ, ← Finset.mul_sum]
  ring

end

end TruthMines.Core.Geometry.Lorentzian.Ernst
