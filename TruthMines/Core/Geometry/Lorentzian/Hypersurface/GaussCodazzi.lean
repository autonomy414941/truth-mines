module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.CurvatureSplit
public import TruthMines.Core.Geometry.Lorentzian.MetricCurvatureSymmetry

/-! # The native Gauss and Codazzi-Mainardi curvature equations

The genuine ambient and induced Riemann tensors obey the Gauss equation
on all tangential vectors and the Codazzi equation with the actual
induced covariant derivatives of the signed second fundamental form.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Bilin" => (X →L[ℝ] X →L[ℝ] ℝ)
local notation "ConnS" => CovariantDerivative Iₛ X (TangentSpace Iₛ : S → Type _)
local notation "Conn" => CovariantDerivative Iₘ V (TangentSpace Iₘ : M → Type _)

namespace SpacelikeMarking

/-- The covariant derivative of a two-covariant tensor on actual tangent
fields, obtained by differentiating the pairing and correcting both
arguments by the actual covariant derivative. -/
def covariantSecondFormAlong
    (C : ConnS) (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (U Y Z : ∀ s : S, TangentSpace Iₛ s) (s : S) : ℝ :=
  mvfderiv Iₛ (fun q => K q (Y q) (Z q)) s (U s) -
    K s (C Y s (U s)) (Z s) - K s (Y s) (C Z s (U s))

/-- The covariant second-form derivative in a genuine chart field is the
ordinary derivative of its transported scalar coefficient minus the
two genuine induced connection-symbol terms. -/
theorem covariantSecondForm_chart (c : OpenPartialHomeomorph S X)
    (hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (C : ConnS) (s : S) (hs : s ∈ c.source) (a b w : X) :
    covariantSecondFormAlong C K (AtlasChart.field c a) (AtlasChart.field c b)
      (AtlasChart.field c w) s =
      fderiv ℝ (fun y => AtlasChart.formInChart c K y b w) (c s) a -
      K s (AtlasChart.field c (AtlasChart.connectionSymbol (Module.finBasis ℝ X) c C s b a) s)
        (AtlasChart.field c w s) -
      K s (AtlasChart.field c b s)
        (AtlasChart.field c (AtlasChart.connectionSymbol (Module.finBasis ℝ X) c C s w a) s) := by
  unfold covariantSecondFormAlong
  have rate : mvfderiv Iₛ (fun q => K q (AtlasChart.field c b q) (AtlasChart.field c w q)) s
      (AtlasChart.field c a s) = fderiv ℝ (fun y => AtlasChart.formInChart c K y b w) (c s) a :=
    AtlasChart.rate c hc hs _ a
  rw [rate]
  have fieldEq (v w : X) :
      C (AtlasChart.field c v) s (AtlasChart.field c w s) =
        AtlasChart.field c (AtlasChart.connectionSymbol (Module.finBasis ℝ X) c C s v w) s := by
    apply (AtlasChart.deriv_invertible c hc hs).injective
    rw [AtlasChart.push_field c hc _ hs]
    exact (AtlasChart.connectionSymbol_apply (Module.finBasis ℝ X) c hc C hs v w).symm
  rw [fieldEq,fieldEq]

namespace GaussianPatch
variable {m : SpacelikeMarking G X S}
  {D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : M → Type _)}
  (A : GaussianPatch m D) (L : (ℝ × X) ≃L[ℝ] V)
  (K : ∀ s : S, TangentSpace 𝓘(ℝ,X) s →L[ℝ] TangentSpace 𝓘(ℝ,X) s →L[ℝ] ℝ)
  (C : CovariantDerivative 𝓘(ℝ,X) X (TangentSpace 𝓘(ℝ,X) : S → Type _))

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
private theorem chartField_push_inv (s : S) (hs : s ∈ A.domain) (u : TangentSpace Iₛ s) :
    AtlasChart.field A.u (mfderiv Iₛ Iₛ A.u s u) s = u :=
  (AtlasChart.deriv_invertible A.u A.u_atlas hs.1).injective
    (AtlasChart.push_field A.u A.u_atlas _ hs.1)

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
/-- The covariant second-form derivative in a genuine chart field is the
ordinary derivative of its transported scalar coefficient minus the
two genuine induced connection-symbol terms. -/
theorem covariantSecondForm_chart (s : S) (hs : s ∈ A.domain) (a b w : X) :
    covariantSecondFormAlong C K (AtlasChart.field A.u a) (AtlasChart.field A.u b)
      (AtlasChart.field A.u w) s =
      fderiv ℝ (fun y => A.formInChart K y b w) (A.u s) a -
      K s (AtlasChart.field A.u (AtlasChart.connectionSymbol (Module.finBasis ℝ X) A.u C s b a) s)
        (AtlasChart.field A.u w s) -
      K s (AtlasChart.field A.u b s)
        (AtlasChart.field A.u (AtlasChart.connectionSymbol (Module.finBasis ℝ X) A.u C s w a) s) :=
  SpacelikeMarking.covariantSecondForm_chart A.u A.u_atlas K C s hs.1 a b w

/-- The uncontracted Gauss relation, as an identity of the actual lowered
Riemann tensors for **all** tangent vectors on the hypersurface. -/
theorem nativeGauss
  (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
  (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (smet : m.inducedMetric.Compatible C) (stor : C.torsion = 0)
  (sreg : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn X ∞ C.toFun U)
  (hK : m.HasSecondForm K)
  (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
    (fun s => TotalSpace.mk' Bilin s (K s)))
    (s : S) (hs : s ∈ A.domain)
    (eqK : K s = m.normalDerivativeForm D (A.adaptedField L (1,0)) s)
    (u v w x : TangentSpace Iₛ s) :
    G.form (m.map s) (CurvatureOperator.curvatureTensor D hreg htor (m.map s)
      (mfderiv Iₛ Iₘ m.map s u) (mfderiv Iₛ Iₘ m.map s v) (mfderiv Iₛ Iₘ m.map s w))
      (mfderiv Iₛ Iₘ m.map s x) =
    m.inducedMetric.form s (CurvatureOperator.curvatureTensor C sreg stor s u v w) x +
      K s v w * K s u x - K s u w * K s v x := by
  let a := mfderiv Iₛ Iₛ A.u s u
  let b := mfderiv Iₛ Iₛ A.u s v
  let d := mfderiv Iₛ Iₛ A.u s w
  let k := mfderiv Iₛ Iₛ A.u s x
  have ea : AtlasChart.field A.u a s = u := A.chartField_push_inv s hs u
  have eb : AtlasChart.field A.u b s = v := A.chartField_push_inv s hs v
  have ed : AtlasChart.field A.u d s = w := A.chartField_push_inv s hs w
  have ek : AtlasChart.field A.u k s = x := A.chartField_push_inv s hs x
  let p := m.map s
  let R := CurvatureOperator.curvatureTensor D hreg htor p
    (A.adaptedField L (0,a) p) (A.adaptedField L (0,b) p) (A.adaptedField L (0,d) p)
  let r := L.symm (mvfderiv Iₘ (A.ambientChart L) p R)
  have er : R = A.adaptedField L r p := by
    apply (AtlasChart.deriv_invertible _ (A.ambientChart_atlas L) (A.ambientChart_point L s hs)).injective
    change mvfderiv Iₘ (A.ambientChart L) p R =
      mvfderiv Iₘ (A.ambientChart L) p (AtlasChart.field (A.ambientChart L) (L r) p)
    rw [show mvfderiv Iₘ (A.ambientChart L) p (AtlasChart.field (A.ambientChart L) (L r) p) = L r from
      AtlasChart.push_field _ (A.ambientChart_atlas L) _ (A.ambientChart_point L s hs)]
    exact (L.apply_symm_apply _).symm
  have cr := congrArg Prod.snd (A.productCurvature_split L K C hmet htor hreg smet stor sreg hK smoothK s hs eqK a b d)
  change r.2 = _ at cr
  rw [ea,eb,ed] at cr
  have eR : AtlasChart.field A.u r.2 s =
      CurvatureOperator.curvatureTensor C sreg stor s u v w +
        K s v w • m.shape K s u - K s u w • m.shape K s v := by
    rw [cr]
    change (mfderiv Iₛ Iₛ A.u s).inverse
        (mfderiv Iₛ Iₛ A.u s (CurvatureOperator.curvatureTensor C sreg stor s u v w) +
          K s v w • mfderiv Iₛ Iₛ A.u s (m.shape K s u) -
          K s u w • mfderiv Iₛ Iₛ A.u s (m.shape K s v)) = _
    simp only [map_add,map_sub,map_smul,
      (AtlasChart.deriv_invertible A.u A.u_atlas hs.1).inverse_apply_self]
  rw [← ea,← eb,← ed,← ek,← A.spatial_field_slice L s hs a,← A.spatial_field_slice L s hs b,
    ← A.spatial_field_slice L s hs d,← A.spatial_field_slice L s hs k]
  change G.form p R (A.adaptedField L (0,k) p) = _
  rw [er,A.initial_pair L s hs,eR,ea,eb,ed,ek]
  simp only [mul_zero,neg_zero,zero_add,map_add,map_sub,map_smul,add_apply,
    sub_apply,smul_apply,smul_eq_mul]
  rw [m.shape_pair K,m.shape_pair K]

/-- The normal component of the genuine curvature is the Codazzi-Mainardi
identity with the actual two covariant second-form derivatives. -/
theorem nativeCodazzi_frame
  (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
  (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (smet : m.inducedMetric.Compatible C) (stor : C.torsion = 0)
  (sreg : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn X ∞ C.toFun U)
  (hK : m.HasSecondForm K)
  (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
    (fun s => TotalSpace.mk' Bilin s (K s)))
    (s : S) (hs : s ∈ A.domain)
    (eqK : K s = m.normalDerivativeForm D (A.adaptedField L (1,0)) s)
    (a b w : X) :
    G.form (m.map s) (CurvatureOperator.curvatureTensor D hreg htor (m.map s)
      (mfderiv Iₛ Iₘ m.map s (AtlasChart.field A.u a s))
      (mfderiv Iₛ Iₘ m.map s (AtlasChart.field A.u b s))
      (mfderiv Iₛ Iₘ m.map s (AtlasChart.field A.u w s))) (m.normal s) =
      covariantSecondFormAlong C K (AtlasChart.field A.u a) (AtlasChart.field A.u b)
        (AtlasChart.field A.u w) s -
      covariantSecondFormAlong C K (AtlasChart.field A.u b) (AtlasChart.field A.u a)
        (AtlasChart.field A.u w) s := by
  let p := m.map s
  let R := CurvatureOperator.curvatureTensor D hreg htor p
    (A.adaptedField L (0,a) p) (A.adaptedField L (0,b) p) (A.adaptedField L (0,w) p)
  let r := L.symm (mvfderiv Iₘ (A.ambientChart L) p R)
  have er : R = A.adaptedField L r p := by
    apply (AtlasChart.deriv_invertible _ (A.ambientChart_atlas L) (A.ambientChart_point L s hs)).injective
    change mvfderiv Iₘ (A.ambientChart L) p R =
      mvfderiv Iₘ (A.ambientChart L) p (AtlasChart.field (A.ambientChart L) (L r) p)
    rw [show mvfderiv Iₘ (A.ambientChart L) p (AtlasChart.field (A.ambientChart L) (L r) p) = L r from
      AtlasChart.push_field _ (A.ambientChart_atlas L) _ (A.ambientChart_point L s hs)]
    exact (L.apply_symm_apply _).symm
  have cr := congrArg Prod.fst (A.productCurvature_split L K C hmet htor hreg smet stor sreg hK smoothK s hs eqK a b w)
  change r.1 = _ at cr
  rw [← A.spatial_field_slice L s hs a,← A.spatial_field_slice L s hs b,← A.spatial_field_slice L s hs w,
    ← A.normal_field_slice L s hs]
  change G.form p R (A.adaptedField L (1,0) p) = _
  rw [er,A.initial_pair L s hs,cr,A.covariantSecondForm_chart K C s hs,
    A.covariantSecondForm_chart K C s hs]
  have sym : AtlasChart.connectionSymbol (Module.finBasis ℝ X) A.u C s b a =
      AtlasChart.connectionSymbol (Module.finBasis ℝ X) A.u C s a b := by
    exact AtlasChart.connectionSymbol_symmetric C stor A.u A.u_atlas hs.1 b a
  rw [sym]
  have hz : AtlasChart.field A.u 0 s = 0 := by
    change (mfderiv Iₛ Iₛ A.u s).inverse 0 = 0
    exact map_zero _
  rw [hz]
  simp only [mul_one,map_zero,add_zero]
  ring

end GaussianPatch
end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian
