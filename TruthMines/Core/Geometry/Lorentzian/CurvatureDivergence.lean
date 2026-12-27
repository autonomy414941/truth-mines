module

public import TruthMines.Core.Geometry.Lorentzian.Vacuum
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Covariant derivative and divergence of the actual Riemann tensor on fields

The output and derivative slots are contracted by the ordinary, basis-independent
trace of a tangent endomorphism, not by an externally specified divergence.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Bundle FiberBundle
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual tangent-valued field `q ↦ R_q(X_q,Y_q)Z_q`. -/
def riemannOnFields (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (X Y Z : PseudoRiemannianMetric.TangentField I M) :
    PseudoRiemannianMetric.TangentField I M :=
  fun q => curvatureTensor D hs ht q (X q) (Y q) (Z q)

/-- The Lie bracket of two smooth tangent fields is smooth on the same open set. -/
theorem mlieBracket_contMDiffOn {U : Set M} (hU : IsOpen U)
    (X Y : PseudoRiemannianMetric.TangentField I M)
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    CMDiff[U] ∞ (T% (VectorField.mlieBracket I X Y)) := by
  letI : IsManifold I ((⊤ : ℕ∞) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  letI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  intro q hq
  have a := (hX q hq).contMDiffAt (hU.mem_nhds hq)
  have b := (hY q hq).contMDiffAt (hU.mem_nhds hq)
  exact (a.mlieBracket_vectorField (n := ⊤) (m := ⊤) b (by simp)).contMDiffWithinAt

/-- The actual curvature on smooth fields is a smooth tangent section on
every open set, not just a continuous multilinear map on one fibre. -/
theorem riemannOnFields_contMDiffOn
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) {U : Set M} (hU : IsOpen U)
    (X Y Z : PseudoRiemannianMetric.TangentField I M)
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    CMDiff[U] ∞ (T% (riemannOnFields D hs ht X Y Z)) := by
  have ev (F G : PseudoRiemannianMetric.TangentField I M)
      (hF : CMDiff[U] ∞ (T% F)) (hG : CMDiff[U] ∞ (T% G)) :
      CMDiff[U] ∞ (T% (along D F G)) :=
    ((hs U hU).contMDiff (σ := G) hG).clm_bundle_apply hF
  have br := mlieBracket_contMDiffOn hU X Y hX hY
  have regular : CMDiff[U] ∞ (T% (curvature D X Y Z)) :=
    ContMDiffOn.sub_section
      (ContMDiffOn.sub_section (ev X _ hX (ev Y Z hY hZ)) (ev Y _ hY (ev X Z hX hZ)))
      (ev _ Z br hZ)
  apply regular.congr
  intro q hq
  exact congrArg (fun v : TangentSpace I q => TotalSpace.mk' E q v)
    (curvatureTensor_apply D hs ht hU hq X Y Z hX hY hZ)

/-- The true covariant derivative of curvature evaluated on three field germs.
The remaining variable is the differentiating tangent vector. The three
subtractions correct differentiation of the three arguments. -/
def covariantCurvatureEndomorphism
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (X Y Z : PseudoRiemannianMetric.TangentField I M) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  let R := curvatureTensor D hs ht p
  let A : TangentSpace I p →ₗ[ℝ] TangentSpace I p := {
    toFun := fun v => R v (Y p) (Z p)
    map_add' := fun x y => by simp only [map_add,add_apply]
    map_smul' := fun r x => by simp only [map_smul,smul_apply, RingHom.id_apply] }
  let B : TangentSpace I p →ₗ[ℝ] TangentSpace I p := {
    toFun := fun v => R (X p) v (Z p)
    map_add' := fun x y => by simp only [map_add,add_apply]
    map_smul' := fun r x => by simp only [map_smul,smul_apply, RingHom.id_apply] }
  D (riemannOnFields D hs ht X Y Z) p - A.toContinuousLinearMap.comp (D X p) -
    B.toContinuousLinearMap.comp (D Y p) - (R (X p) (Y p)).comp (D Z p)

theorem covariantCurvatureEndomorphism_apply
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (X Y Z : PseudoRiemannianMetric.TangentField I M) (p : M) (t : TangentSpace I p) :
    covariantCurvatureEndomorphism D hs ht X Y Z p t = D (riemannOnFields D hs ht X Y Z) p t -
      curvatureTensor D hs ht p (D X p t) (Y p) (Z p) -
      curvatureTensor D hs ht p (X p) (D Y p t) (Z p) - curvatureTensor D hs ht p (X p) (Y p) (D Z p t) := rfl

/-- Divergence of the (1,3) Riemann tensor evaluated on three tangent fields.
It contracts the output and differentiating indices, independently of a basis. -/
def curvatureDivergence (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (X Y Z : PseudoRiemannianMetric.TangentField I M) (p : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I p) (covariantCurvatureEndomorphism D hs ht X Y Z p).toLinearMap

end TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
