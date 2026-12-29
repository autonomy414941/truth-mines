/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureDerivativeTensorial
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-! # Differentiable field evaluation of the actual Riemann tensor

Curvature itself is smooth on smooth field germs. Its evaluation on
arbitrary differentiable germs remains differentiable by expanding all
three fields in one genuine smooth local frame. Thus the existing
tensoriality lemma for covariant curvature differentiation has the
required analytic input, without restricting the model dimension.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology

namespace TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (D : CovariantDerivative I E (TangentSpace I : M → Type _))
variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
variable (ht : D.torsion = 0)
local notation "Fld" => PseudoRiemannianMetric.TangentField I M

/-- The actual Riemann tensor evaluated on differentiable field germs is
differentiable. Local frames here are Mathlib's native bundle frames. -/
theorem riemannOnFields_mdifferentiableAt {p : M} (X Y Z : Fld)
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) (hZ : MDiffAt (T% Z) p) :
    MDiffAt (T% (riemannOnFields D hs ht X Y Z)) p := by
  classical
  let e := trivializationAt E (TangentSpace I) p
  let β := Module.finBasis ℝ E
  let s := e.localFrame β
  let c (W : Fld) (i : Fin (Module.finrank ℝ E)) (q : M) :=
    e.localFrameCoeff I β i q (W q)
  let R (i j k : Fin (Module.finrank ℝ E)) :=
    riemannOnFields D hs ht (s i) (s j) (s k)
  let U (j k : Fin (Module.finrank ℝ E)) : Fld :=
    fun q => ∑ i, c X i q • R i j k q
  let V (k : Fin (Module.finrank ℝ E)) : Fld :=
    fun q => ∑ j, c Y j q • U j k q
  let S : Fld := fun q => ∑ k, c Z k q • V k q
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
  have hS (i : Fin (Module.finrank ℝ E)) : CMDiff[e.baseSet] ∞ (T% (s i)) :=
    fun q hq => (contMDiffAt_localFrame_of_mem ∞ e β i hq).contMDiffWithinAt
  have hc (W : Fld) (hW : MDiffAt (T% W) p) (i : Fin (Module.finrank ℝ E)) :
      MDiffAt (c W i) p := mdifferentiableAt_localFrameCoeff β hp hW i
  have hr (i j k : Fin (Module.finrank ℝ E)) : MDiffAt (T% (R i j k)) p :=
    (((riemannOnFields_contMDiffOn D hs ht e.open_baseSet _ _ _
      (hS i) (hS j) (hS k)) p hp).contMDiffAt (e.open_baseSet.mem_nhds hp)).mdifferentiableAt (by simp)
  have hu (j k : Fin (Module.finrank ℝ E)) : MDiffAt (T% (U j k)) p :=
    MDifferentiableAt.sum_section (s := Finset.univ) (t := fun i => c X i • R i j k)
      (fun i _ => (hc X hX i).smul_section (hr i j k))
  have hv (k : Fin (Module.finrank ℝ E)) : MDiffAt (T% (V k)) p :=
    MDifferentiableAt.sum_section (s := Finset.univ) (t := fun j => c Y j • U j k)
      (fun j _ => (hc Y hY j).smul_section (hu j k))
  have hfinal : MDiffAt (T% S) p :=
    MDifferentiableAt.sum_section (s := Finset.univ) (t := fun k => c Z k • V k)
      (fun k _ => (hc Z hZ k).smul_section (hv k))
  apply hfinal.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  have ex : X q = ∑ i, c X i q • s i q := e.eq_sum_localFrameCoeff_smul (I := I) (b := β) (s := X) hq
  have ey : Y q = ∑ j, c Y j q • s j q := e.eq_sum_localFrameCoeff_smul (I := I) (b := β) (s := Y) hq
  have ez : Z q = ∑ k, c Z k q • s k q := e.eq_sum_localFrameCoeff_smul (I := I) (b := β) (s := Z) hq
  have hvalue : riemannOnFields D hs ht X Y Z q = S q := by
    change (curvatureTensor D hs ht q) (X q) (Y q) (Z q) = _
    rw [ex,ey,ez]
    simp only [S,V,U,R,riemannOnFields,map_sum,map_smul,
      sum_apply,smul_apply,Finset.smul_sum]
  exact congrArg (fun v : TangentSpace I q => TotalSpace.mk' E q v) hvalue

end TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
