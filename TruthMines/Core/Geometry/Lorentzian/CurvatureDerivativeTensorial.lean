module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureDivergence

/-!
# Tensoriality of the covariant derivative of curvature

The product rule cancels differentiation of every argument. We use Mathlib's
`TensorialAt` to extract genuine pointwise linear maps from the resulting
operations on differentiable field germs.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0)

private theorem smulField_apply (f : M → ℝ) (X : PseudoRiemannianMetric.TangentField I M) (p : M) :
    (f • X) p = f p • X p := rfl

private theorem riemannOnFields_smul_first (f : M → ℝ) (X Y Z : PseudoRiemannianMetric.TangentField I M) :
    riemannOnFields D hs ht (f • X) Y Z = f • riemannOnFields D hs ht X Y Z := by
  funext q
  simp only [riemannOnFields,smulField_apply,map_smul,smul_apply]

private theorem riemannOnFields_add_first (X Y Z X' : PseudoRiemannianMetric.TangentField I M) :
    riemannOnFields D hs ht (X+X') Y Z = riemannOnFields D hs ht X Y Z + riemannOnFields D hs ht X' Y Z := by
  funext q
  simp only [riemannOnFields,Pi.add_apply,map_add,add_apply]

private theorem riemannOnFields_smul_second (f : M → ℝ) (X Y Z : PseudoRiemannianMetric.TangentField I M) :
    riemannOnFields D hs ht X (f • Y) Z = f • riemannOnFields D hs ht X Y Z := by
  funext q
  simp only [riemannOnFields,smulField_apply,map_smul,smul_apply]

private theorem riemannOnFields_add_second (X Y Z Y' : PseudoRiemannianMetric.TangentField I M) :
    riemannOnFields D hs ht X (Y+Y') Z = riemannOnFields D hs ht X Y Z + riemannOnFields D hs ht X Y' Z := by
  funext q
  simp only [riemannOnFields,Pi.add_apply,map_add,add_apply]

private theorem riemannOnFields_smul_third (f : M → ℝ) (X Y Z : PseudoRiemannianMetric.TangentField I M) :
    riemannOnFields D hs ht X Y (f • Z) = f • riemannOnFields D hs ht X Y Z := by
  funext q
  simp only [riemannOnFields,smulField_apply,map_smul,smul_apply]

private theorem riemannOnFields_add_third (X Y Z Z' : PseudoRiemannianMetric.TangentField I M) :
    riemannOnFields D hs ht X Y (Z+Z') = riemannOnFields D hs ht X Y Z + riemannOnFields D hs ht X Y Z' := by
  funext q
  simp only [riemannOnFields,Pi.add_apply,map_add,add_apply]

variable {p : M}
variable (hreg : ∀ X Y Z : PseudoRiemannianMetric.TangentField I M,
  MDiffAt (T% X) p → MDiffAt (T% Y) p → MDiffAt (T% Z) p →
    MDiffAt (T% (riemannOnFields D hs ht X Y Z)) p)

include hreg

/-- Tensoriality in the first curvature argument; base regularity is precisely
the differentiability of its field evaluation on differentiable germs. -/
theorem covariantCurvatureEndomorphism_tensorial_first
    (Y Z : PseudoRiemannianMetric.TangentField I M) (hY : MDiffAt (T% Y) p) (hZ : MDiffAt (T% Z) p) :
    TensorialAt I E (fun X => covariantCurvatureEndomorphism D hs ht X Y Z p) p := by
  constructor
  · intro f X hf hX
    apply ContinuousLinearMap.ext
    intro t
    simp only [covariantCurvatureEndomorphism_apply,sub_apply,smul_apply]
    rw [riemannOnFields_smul_first,D.isCovariantDerivativeOnUniv.leibniz (hreg X Y Z hX hY hZ) hf,
      D.isCovariantDerivativeOnUniv.leibniz hX hf]
    simp only [riemannOnFields,ContinuousLinearMap.smulRight_apply,smul_apply,smulField_apply,add_apply,map_add,map_smul]
    module
  · intro X X' hX hX'
    apply ContinuousLinearMap.ext
    intro t
    simp only [covariantCurvatureEndomorphism_apply,sub_apply,add_apply]
    rw [riemannOnFields_add_first,D.isCovariantDerivativeOnUniv.add (hreg X Y Z hX hY hZ) (hreg X' Y Z hX' hY hZ),
      D.isCovariantDerivativeOnUniv.add hX hX']
    simp only [add_apply,Pi.add_apply,map_add]
    abel

/-- Tensoriality in the second curvature argument; base regularity is precisely
the differentiability of its field evaluation on differentiable germs. -/
theorem covariantCurvatureEndomorphism_tensorial_second
    (X Z : PseudoRiemannianMetric.TangentField I M) (hX : MDiffAt (T% X) p) (hZ : MDiffAt (T% Z) p) :
    TensorialAt I E (fun Y => covariantCurvatureEndomorphism D hs ht X Y Z p) p := by
  constructor
  · intro f Y hf hY
    apply ContinuousLinearMap.ext
    intro t
    simp only [covariantCurvatureEndomorphism_apply,sub_apply,smul_apply]
    rw [riemannOnFields_smul_second,D.isCovariantDerivativeOnUniv.leibniz (hreg X Y Z hX hY hZ) hf,
      D.isCovariantDerivativeOnUniv.leibniz hY hf]
    simp only [riemannOnFields,ContinuousLinearMap.smulRight_apply,smul_apply,smulField_apply,add_apply,map_add,map_smul]
    module
  · intro Y Y' hY hY'
    apply ContinuousLinearMap.ext
    intro t
    simp only [covariantCurvatureEndomorphism_apply,sub_apply,add_apply]
    rw [riemannOnFields_add_second,D.isCovariantDerivativeOnUniv.add (hreg X Y Z hX hY hZ) (hreg X Y' Z hX hY' hZ),
      D.isCovariantDerivativeOnUniv.add hY hY']
    simp only [add_apply,Pi.add_apply,map_add]
    abel

/-- Tensoriality in the third curvature argument; base regularity is precisely
the differentiability of its field evaluation on differentiable germs. -/
theorem covariantCurvatureEndomorphism_tensorial_third
    (X Y : PseudoRiemannianMetric.TangentField I M) (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    TensorialAt I E (fun Z => covariantCurvatureEndomorphism D hs ht X Y Z p) p := by
  constructor
  · intro f Z hf hZ
    apply ContinuousLinearMap.ext
    intro t
    simp only [covariantCurvatureEndomorphism_apply,sub_apply,smul_apply]
    rw [riemannOnFields_smul_third,D.isCovariantDerivativeOnUniv.leibniz (hreg X Y Z hX hY hZ) hf,
      D.isCovariantDerivativeOnUniv.leibniz hZ hf]
    simp only [riemannOnFields,ContinuousLinearMap.smulRight_apply,smul_apply,smulField_apply,add_apply,map_add,map_smul]
    module
  · intro Z Z' hZ hZ'
    apply ContinuousLinearMap.ext
    intro t
    simp only [covariantCurvatureEndomorphism_apply,sub_apply,add_apply]
    rw [riemannOnFields_add_third,D.isCovariantDerivativeOnUniv.add (hreg X Y Z hX hY hZ) (hreg X Y Z' hX hY hZ'),
      D.isCovariantDerivativeOnUniv.add hZ hZ']
    simp only [add_apply,Pi.add_apply,map_add]
    abel


end TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
