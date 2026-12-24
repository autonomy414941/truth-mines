module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
public import TruthMines.Core.Geometry.Lorentzian.CurvatureDerivativeTensorial
public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
import Mathlib.Tactic.Abel

/-! # The corrected curvature Hessian in its two derivative slots

The outer slot is a genuine linear map on the tangent fibre. The inner
slot has the same property by Ricci commutation, whose error is pointwise
curvature algebra. Thus the inverse-metric trace can be transported from
normal frames to arbitrary smooth extensions of any tangent basis.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle ContinuousLinearMap
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
open CurvatureOperator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (D : CovariantDerivative I E (TangentSpace I : M → Type _))
variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) (ht : D.torsion = 0)
local notation "Fld" => PseudoRiemannianMetric.TangentField I M
local notation "R" => riemannOnFields D hs ht
local notation "R1" => firstOnFields D hs ht
local notation "R2" => secondOnFields D hs ht

private theorem riemann_skew_field (X Y Z : Fld) : R X Y Z + R Y X Z = 0 := by
  funext p
  change curvatureTensor D hs ht p (X p) (Y p) (Z p) + curvatureTensor D hs ht p (Y p) (X p) (Z p) = 0
  have e : curvatureTensor D hs ht p (X p) (Y p) (Z p) = -curvatureTensor D hs ht p (Y p) (X p) (Z p) :=
    curvature_skew D (extend E (X p)) (extend E (Y p)) (extend E (Z p)) p
  rw [e,neg_add_cancel]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem smoothAt {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U) {A : Fld}
    (hA : CMDiff[U] ∞ (T% A)) : MDiffAt (T% A) p :=
  ((hA p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem along_sum_zero {p : M} (S A B : Fld) (da : MDiffAt (T% A) p) (db : MDiffAt (T% B) p)
    (e : A + B =ᶠ[𝓝 p] (0 : Fld)) : along D S A p + along D S B p = 0 := by
  have eq := D.isCovariantDerivativeOn.congr_of_eventuallyEq (mdifferentiableAt_add_section da db)
    (mdifferentiableAt_zeroSection ..) Filter.univ_mem e
  change D (A+B) p = D (0 : Fld) p at eq
  rw [D.isCovariantDerivativeOnUniv.add da db,D.isCovariantDerivativeOnUniv.zero] at eq
  exact congrArg (fun L : TangentSpace I p →L[ℝ] TangentSpace I p => L (S p)) eq

/-- Differentiating the actual antisymmetry, including the input corrections. -/
theorem firstOnFields_skew {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U) (T X Y Z : Fld)
    (_hT : CMDiff[U] ∞ (T% T)) (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    R1 T X Y Z p + R1 T Y X Z p = 0 := by
  have h0 := along_sum_zero D T (R X Y Z) (R Y X Z)
    (smoothAt o hp (riemannOnFields_contMDiffOn D hs ht o X Y Z hX hY hZ))
    (smoothAt o hp (riemannOnFields_contMDiffOn D hs ht o Y X Z hY hX hZ))
    (Filter.EventuallyEq.of_eq (riemann_skew_field D hs ht X Y Z))
  have hz (A B C : Fld) : R A B C p + R B A C p = 0 := congrFun (riemann_skew_field D hs ht A B C) p
  simp only [firstOnFields_eq,Pi.sub_apply]
  calc
    _ = (along D T (R X Y Z) p + along D T (R Y X Z) p) -
      (R (along D T X) Y Z p + R Y (along D T X) Z p) -
      (R X (along D T Y) Z p + R (along D T Y) X Z p) -
      (R X Y (along D T Z) p + R Y X (along D T Z) p) := by abel
    _ = 0 := by rw [h0,hz,hz,hz]; abel

/-- The corrected second derivative preserves the same true curvature symmetry. -/
theorem secondOnFields_skew {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U) (S T X Y Z : Fld)
    (hS : CMDiff[U] ∞ (T% S)) (hT : CMDiff[U] ∞ (T% T)) (hX : CMDiff[U] ∞ (T% X))
    (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) : R2 S T X Y Z p + R2 S T Y X Z p = 0 := by
  have e : R1 T X Y Z + R1 T Y X Z =ᶠ[𝓝 p] (0 : Fld) := by
    filter_upwards [o.mem_nhds hp] with q hq
    exact firstOnFields_skew D hs ht o hq T X Y Z hT hX hY hZ
  have h0 := along_sum_zero D S (R1 T X Y Z) (R1 T Y X Z)
    (smoothAt o hp (firstOnFields_contMDiffOn D hs ht o T X Y Z hT hX hY hZ))
    (smoothAt o hp (firstOnFields_contMDiffOn D hs ht o T Y X Z hT hY hX hZ)) e
  have A := along_contMDiffOn D hs o S
  have hz := firstOnFields_skew D hs ht o hp
  have a := hz (along D S T) X Y Z (A T hS hT) hX hY hZ
  have b := hz T (along D S X) Y Z hT (A X hS hX) hY hZ
  have c := hz T X (along D S Y) Z hT hX (A Y hS hY) hZ
  have d := hz T X Y (along D S Z) hT hX hY (A Z hS hZ)
  simp only [secondOnFields,Pi.sub_apply]
  calc
    _ = (along D S (R1 T X Y Z) p + along D S (R1 T Y X Z) p) -
      (R1 (along D S T) X Y Z p + R1 (along D S T) Y X Z p) -
      (R1 T (along D S X) Y Z p + R1 T Y (along D S X) Z p) -
      (R1 T X (along D S Y) Z p + R1 T (along D S Y) X Z p) -
      (R1 T X Y (along D S Z) p + R1 T Y X (along D S Z) p) := by abel
    _ = 0 := by rw [h0,a,b,c,d]; abel

variable {p : M}
variable (hreg : ∀ X Y Z : PseudoRiemannianMetric.TangentField I M,
  MDiffAt (T% X) p → MDiffAt (T% Y) p → MDiffAt (T% Z) p →
    MDiffAt (T% (riemannOnFields D hs ht X Y Z)) p)

/-- A linear map in the outer derivative direction with all four genuine
connection corrections, obtained by the existing first-derivative tensoriality. -/
def outerDirectionMap (T X Y Z : Fld)
    (dx : MDiffAt (T% X) p) (dy : MDiffAt (T% Y) p) (dz : MDiffAt (T% Z) p) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  let K₁ := TensorialAt.mkHom (fun A => covariantCurvatureEndomorphism D hs ht A Y Z p) p
    (covariantCurvatureEndomorphism_tensorial_first D hs ht hreg Y Z dy dz)
  let K₂ := TensorialAt.mkHom (fun A => covariantCurvatureEndomorphism D hs ht X A Z p) p
    (covariantCurvatureEndomorphism_tensorial_second D hs ht hreg X Z dx dz)
  let K₃ := TensorialAt.mkHom (fun A => covariantCurvatureEndomorphism D hs ht X Y A p) p
    (covariantCurvatureEndomorphism_tensorial_third D hs ht hreg X Y dx dy)
  let ev := ContinuousLinearMap.apply ℝ (TangentSpace I p) (T p)
  D (R1 T X Y Z) p - (covariantCurvatureEndomorphism D hs ht X Y Z p).comp (D T p) -
    (ev.comp K₁).comp (D X p) - (ev.comp K₂).comp (D Y p) - (ev.comp K₃).comp (D Z p)

/-- The actual second covariant derivative evaluates this map on the outer
field's tangent value. -/
theorem outerDirectionMap_apply {U : Set M} (o : IsOpen U) (hp : p ∈ U) (S T X Y Z : Fld)
    (hS : CMDiff[U] ∞ (T% S)) (_hT : CMDiff[U] ∞ (T% T)) (hX : CMDiff[U] ∞ (T% X))
    (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    outerDirectionMap D hs ht hreg T X Y Z
      (((hX p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp))
      (((hY p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp))
      (((hZ p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)) (S p) =
      R2 S T X Y Z p := by
  let A := along_contMDiffOn D hs o S
  have kx : TensorialAt.mkHom (fun A => covariantCurvatureEndomorphism D hs ht A Y Z p) p
      (covariantCurvatureEndomorphism_tensorial_first D hs ht hreg Y Z (smoothAt o hp hY) (smoothAt o hp hZ))
      (D X p (S p)) = covariantCurvatureEndomorphism D hs ht (along D S X) Y Z p :=
    TensorialAt.mkHom_apply _ (smoothAt o hp (A X hS hX))
  have ky : TensorialAt.mkHom (fun A => covariantCurvatureEndomorphism D hs ht X A Z p) p
      (covariantCurvatureEndomorphism_tensorial_second D hs ht hreg X Z (smoothAt o hp hX) (smoothAt o hp hZ))
      (D Y p (S p)) = covariantCurvatureEndomorphism D hs ht X (along D S Y) Z p :=
    TensorialAt.mkHom_apply _ (smoothAt o hp (A Y hS hY))
  have kz : TensorialAt.mkHom (fun A => covariantCurvatureEndomorphism D hs ht X Y A p) p
      (covariantCurvatureEndomorphism_tensorial_third D hs ht hreg X Y (smoothAt o hp hX) (smoothAt o hp hY))
      (D Z p (S p)) = covariantCurvatureEndomorphism D hs ht X Y (along D S Z) p :=
    TensorialAt.mkHom_apply _ (smoothAt o hp (A Z hS hZ))
  simp only [outerDirectionMap,sub_apply,comp_apply,ContinuousLinearMap.apply_apply,secondOnFields,Pi.sub_apply,along,firstOnFields]
  rw [kx,ky,kz]

end TruthMines.Core.Geometry.Lorentzian.CurvatureHessian

namespace TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
open CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) (ht : D.torsion = 0)
variable {p : M}
variable (hreg : ∀ X Y Z : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M,
  MDiffAt (T% X) p → MDiffAt (T% Y) p → MDiffAt (T% Z) p →
    MDiffAt (T% (riemannOnFields D hs ht X Y Z)) p)
local notation "Hess" => secondOnFields D hs ht

include hreg in
/-- The actual Hessian is bilinear in both differentiating tangent values.
The canonical bilinear map is obtained without any assumed second-order
tensor structure, using local extensions and the established commutation law. -/
theorem exists_directionBilinear {U : Set M} (o : IsOpen U) (hp : p ∈ U) (X Y Z : Fld)
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    ∃ B : TangentSpace I₀ p →ₗ[ℝ] TangentSpace I₀ p →ₗ[ℝ] TangentSpace I₀ p,
      ∀ S T : Fld, CMDiff[U] ∞ (T% S) → CMDiff[U] ∞ (T% T) → B (S p) (T p) = Hess S T X Y Z p := by
  let V := TangentSpace I₀ p
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have cp : p ∈ c.source := mem_chart_source E p
  let W := U ∩ c.source
  have oW : IsOpen W := o.inter c.open_source
  have pW : p ∈ W := ⟨hp,cp⟩
  have wu : W ⊆ U := inter_subset_left
  let ext (v : V) := AtlasChart.field c (mvfderiv I₀ c p v)
  have extVal (v : V) : ext v p = v := by
    apply (AtlasChart.deriv_invertible c hc cp).injective
    exact AtlasChart.push_field c hc _ cp
  have extSm (v : V) : CMDiff[W] ∞ (T% (ext v)) :=
    fun q hq => (AtlasChart.field_smooth c hc _ hq.2).contMDiffWithinAt
  let K (T : Fld) := outerDirectionMap D hs ht hreg T X Y Z
    (smoothAt o hp hX) (smoothAt o hp hY) (smoothAt o hp hZ)
  have outer (S T : Fld) (hS : CMDiff[W] ∞ (T% S)) (hT : CMDiff[W] ∞ (T% T)) :
      Hess S T X Y Z p = K T (S p) :=
    (outerDirectionMap_apply D hs ht hreg oW pW S T X Y Z hS hT (hX.mono wu) (hY.mono wu) (hZ.mono wu)).symm
  let R := curvatureTensor D hs ht p
  let C (s t : V) := R s t (R (X p) (Y p) (Z p)) - R (R s t (X p)) (Y p) (Z p) -
    R (X p) (R s t (Y p)) (Z p) - R (X p) (Y p) (R s t (Z p))
  have commAdd (s t u : V) : C s (t+u) = C s t + C s u := by
    simp only [C,map_add,add_apply]; abel
  have commSmul (s t : V) (a : ℝ) : C s (a • t) = a • C s t := by
    simp only [C,map_smul,smul_apply,smul_sub]
  have inner (S T : Fld) (hS : CMDiff[W] ∞ (T% S)) (hT : CMDiff[W] ∞ (T% T)) :
      Hess S T X Y Z p = K S (T p) + C (S p) (T p) := by
    have h := ricci_commutation D hs ht oW pW S T X Y Z hS hT (hX.mono wu) (hY.mono wu) (hZ.mono wu)
    change Hess S T X Y Z p - Hess T S X Y Z p = C (S p) (T p) at h
    rw [outer T S hT hS] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  let f (s t : V) := Hess (ext s) (ext t) X Y Z p
  have fOuter (s t : V) : f s t = K (ext t) s := by
    change Hess (ext s) (ext t) X Y Z p = _
    rw [outer _ _ (extSm s) (extSm t),extVal]
  have fInner (s t : V) : f s t = K (ext s) t + C s t := by
    change Hess (ext s) (ext t) X Y Z p = _
    rw [inner _ _ (extSm s) (extSm t),extVal,extVal]
  let B := LinearMap.mk₂ ℝ f
    (fun s s' t => by rw [fOuter,fOuter,fOuter,map_add])
    (fun a s t => by rw [fOuter,fOuter,map_smul])
    (fun s t t' => by rw [fInner,fInner,fInner,map_add,commAdd]; abel)
    (fun a s t => by rw [fInner,fInner,map_smul,commSmul,smul_add])
  refine ⟨B,?_⟩
  intro S T hS hT
  change f (S p) (T p) = _
  rw [fInner,inner S T (hS.mono wu) (hT.mono wu)]
  -- Compare the inner direction using the actual commutator and the outer map.
  have k : K (ext (S p)) (T p) = K S (T p) := by
    have a := outer T (ext (S p)) (hT.mono wu) (extSm (S p))
    have b := outer T S (hT.mono wu) (hS.mono wu)
    have c1 := inner T (ext (S p)) (hT.mono wu) (extSm (S p))
    have c2 := inner T S (hT.mono wu) (hS.mono wu)
    rw [extVal] at c1
    rw [c1] at a
    rw [c2] at b
    exact a.symm.trans b
  rw [k]

end TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
