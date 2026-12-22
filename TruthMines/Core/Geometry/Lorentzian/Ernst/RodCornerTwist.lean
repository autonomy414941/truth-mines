module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodCornerGram
public import TruthMines.Core.Geometry.Lorentzian.LeviCivitaChart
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

/-- Metric Gram matrix in an oriented tangent frame. -/
def tangentGram4 (g : PseudoRiemannianMetric I M) (p : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I p)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => g.form p (e i) (e j)

private theorem tangentGram4_det_ne_zero
    (g : PseudoRiemannianMetric I M) (p : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I p)) : (tangentGram4 g p e).det ≠ 0 := by
  let G := tangentGram4 g p e
  have hi : Function.Injective G.mulVec := by
    change Function.Injective G.mulVecLin
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro c hc
    let v := e.equivFun.symm c
    have hrow (i : Fin 4) : g.form p (e i) v = 0 := by
      have hre (j : Fin 4) : e.repr v j = c j := by
        change e.equivFun v j = c j
        rw [show e.equivFun v = c from e.equivFun.apply_symm_apply c]
      have hG : g.form p (e i) v = (G *ᵥ c) i := by
        calc
          _ = ∑ j : Fin 4, c j * g.form p (e i) (e j) := by
            rw [← e.sum_repr v]
            simp only [map_sum,map_smul,smul_eq_mul,hre]
          _ = _ := by simp [G,tangentGram4,Matrix.mulVec,dotProduct,mul_comm]
      exact hG.trans (congrFun hc i)
    have hv : v = 0 := by
      apply g.eq_of_form_eq (x := p)
      intro w
      rw [g.symmetric p v w,← e.sum_repr w]
      simp only [map_sum,_root_.sum_apply,map_smul,smul_apply,hrow,smul_zero,Finset.sum_const_zero,map_zero,zero_apply]
    calc
      c = e.equivFun v := (e.equivFun.apply_symm_apply c).symm
      _ = 0 := by rw [hv,map_zero]
  exact ((G.isUnit_iff_isUnit_det).1 (Matrix.mulVec_injective_iff_isUnit.1 hi)).ne_zero

/-- The inverse components used to raise indices are an actual inverse of
the Lorentzian Gram matrix, by metric nondegeneracy. -/
theorem tangentGram4_inv_mul
    (g : PseudoRiemannianMetric I M) (p : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I p)) :
    (tangentGram4 g p e)⁻¹ * tangentGram4 g p e = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (tangentGram4_det_ne_zero g p e))

/-- Metric volume, with the given ordered basis fixing the orientation. -/
def tangentVolume4 (g : PseudoRiemannianMetric I M) (p : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I p)) :
    TangentSpace I p [⋀^Fin 4]→ₗ[ℝ] ℝ :=
  √|(tangentGram4 g p e).det| • e.det

/-- For the compatible torsion-free connection this is the exterior
derivative of the metric dual of the vector field. -/
def axialDualExteriorAt (g : PseudoRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (η : (p : M) → TangentSpace I p) (p : M) (v w : TangentSpace I p) : ℝ :=
  g.form p (D η p v) w - g.form p (D η p w) v

variable [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Metricity and zero torsion identify the lowered skew covariant
derivative with the ordinary exterior derivative of the axial metric dual. -/
theorem axialDualExteriorAt_eq_exterior
    (g : PseudoRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hg : g.Compatible D) (hD : D.torsion = 0)
    (η V W : (p : M) → TangentSpace I p) (p : M)
    (hη : MDiffAt (T% η) p) (hV : MDiffAt (T% V) p) (hW : MDiffAt (T% W) p) :
    axialDualExteriorAt g D η p (V p) (W p) =
      g.metricRate V η W p - g.metricRate W η V p -
        g.form p (η p) (VectorField.mlieBracket I V W p) := by
  unfold axialDualExteriorAt PseudoRiemannianMetric.metricRate
  rw [hg p η W hη hW (V p),hg p η V hη hV (W p),
    ← (D.torsion_eq_zero_iff.mp hD hV hW)]
  simp only [map_sub]
  rw [g.symmetric p (D W p (V p)) (η p),g.symmetric p (D V p (W p)) (η p)]
  ring

/-- The two raised indices of the true exterior derivative, in the same
oriented tangent frame used for the volume. -/
def raisedAxialDualExteriorAt (g : PseudoRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (η : (p : M) → TangentSpace I p) (p : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I p)) (a b : Fin 4) : ℝ :=
  let G := (tangentGram4 g p e)⁻¹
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
