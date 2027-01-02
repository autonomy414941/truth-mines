/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderAngleChart
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Tactic

/-! # Actual extended charts and real metric coefficient matrices

The original product model and its native tangent bundle are retained.
A boundaryless actual chart is postcomposed with its model homeomorphism
and a real continuous linear equivalence to the raw coordinate space.
The resulting coefficient matrix is obtained from the genuine metric
by the actual inverse-chart differential. Its smoothness and positive
definiteness are proved, including at the filled circles. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Matrix
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere

local notation "IX" => filledCylinderModel
local notation "IV" => 𝓘(ℝ,Vec4)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- A real linear change of the vector-space model, not an
identification of the distinct charted-space instances. -/
def cylinderRawModelEquiv : CylinderModel ≃L[ℝ] Vec4 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [CylinderModel,Vec4,Module.finrank_prod])

/-- An actual open partial homeomorphism to the raw coefficient
coordinate space. It uses the genuine original product chart. -/
def cylinderRawChart (p:FilledCylinder):OpenPartialHomeomorph FilledCylinder Vec4 :=
  (chartAt CylinderChartModel p).trans
    (filledCylinderModel.toHomeomorph.trans cylinderRawModelEquiv.toHomeomorph).toOpenPartialHomeomorph

theorem cylinderRawChart_source (p:FilledCylinder):
    (cylinderRawChart p).source=(chartAt CylinderChartModel p).source:=by
  simp [cylinderRawChart]

theorem cylinderRawChart_mem (p:FilledCylinder):p∈(cylinderRawChart p).source:=by
  rw [cylinderRawChart_source]
  exact mem_chart_source _ _

theorem cylinderRawChart_smoothAt {p z:FilledCylinder}(hz:z∈(cylinderRawChart p).source):
    ContMDiffAt IX IV ∞ (cylinderRawChart p) z:=by
  rw [cylinderRawChart_source] at hz
  change ContMDiffAt IX IV ∞ (cylinderRawModelEquiv ∘ extChartAt IX p) z
  exact (cylinderRawModelEquiv.contDiff.contMDiff.contMDiffAt).comp z
    (contMDiffAt_extChartAt' hz)

theorem cylinderRawChart_inverse_smoothAt {p:FilledCylinder}{y:Vec4}
    (hy:y∈(cylinderRawChart p).target):
    ContMDiffAt IV IX ∞ (cylinderRawChart p).symm y:=by
  have hz: (cylinderRawChart p).symm y∈(cylinderRawChart p).source:=
    (cylinderRawChart p).map_target hy
  have hz':(cylinderRawChart p).symm y∈(extChartAt IX p).source:=by
    rw [extChartAt_source,←cylinderRawChart_source]
    exact hz
  have he:cylinderRawModelEquiv.symm y=extChartAt IX p ((cylinderRawChart p).symm y):=by
    apply cylinderRawModelEquiv.injective
    rw [cylinderRawModelEquiv.apply_symm_apply]
    exact ((cylinderRawChart p).right_inv hy).symm
  have ht:cylinderRawModelEquiv.symm y∈(extChartAt IX p).target:=
    he ▸ (PartialEquiv.map_source _ hz')
  change ContMDiffAt IV IX ∞ ((extChartAt IX p).symm ∘ cylinderRawModelEquiv.symm) y
  have hs:=contMDiffWithinAt_extChartAt_symm_target (I:=IX) (n:=∞) p ht
  exact (hs.contMDiffAt ((isOpen_extChartAt_target p).mem_nhds ht)).comp y
    (cylinderRawModelEquiv.symm.contDiff.contMDiff.contMDiffAt)

theorem cylinderRawChart_inverse_deriv_injective {p:FilledCylinder}{y:Vec4}
    (hy:y∈(cylinderRawChart p).target):
    Injective (mfderiv IV IX (cylinderRawChart p).symm y):=by
  let c:=cylinderRawChart p
  have hE:(c ∘ c.symm)=ᶠ[𝓝 y] id:=by
    filter_upwards [c.open_target.mem_nhds hy] with x hx
    exact c.right_inv hx
  have hDc:MDifferentiableAt IX IV c (c.symm y):=
    (cylinderRawChart_smoothAt (c.map_target hy)).mdifferentiableAt (by simp)
  have hDs:MDifferentiableAt IV IX c.symm y:=
    (cylinderRawChart_inverse_smoothAt hy).mdifferentiableAt (by simp)
  have hleft (v:Vec4):mfderiv IX IV c (c.symm y) (mfderiv IV IX c.symm y v)=v:=by
    rw [←mfderiv_comp_apply y hDc hDs,hE.mfderiv_eq (I:=IV) (I':=IV),mfderiv_id]
    rfl
  intro v w hv
  rw [←hleft v,←hleft w,hv]

/-- The actual principal region is dense in the filled cylinder.
Near either collapsed circle, a nonzero Cartesian normal direction
approaches the zero normal coordinate in a true cap. -/
theorem principalCylinderSet_dense:Dense principalCylinderSet:=by
  intro z
  by_cases hp:z∈principalCylinderSet
  · exact subset_closure hp
  obtain ⟨upper,hcap⟩:∃ upper:Bool,z∈cylinderCapSet upper:=by
    rcases filledCylinder_open_cover (R:=1) zero_lt_one z with h|h|h
    · exact ⟨false,h.1⟩
    · exact ⟨false,h.1⟩
    · exact ⟨true,h.1⟩
  have hother:z∉cylinderCapSet (!upper):=by
    intro ht
    apply hp
    cases upper <;> simp at ht <;> exact ⟨by assumption,by assumption⟩
  have hx:cylinderNormal upper z=0:=by
    by_contra hne
    let a:=(cylinderCapCoords upper z).2
    have ha:a∈polarDisk:=sphereCapCoords_mem hcap
    have h1:polarCapMap upper a∈sphereCap (!upper):=
      (polarCap_overlap_iff ha).mpr hne
    apply hother
    change z.2∈sphereCap (!upper)
    rwa [←polarCapMap_sphereCapCoords hcap]
  let c:=cylinderCircle upper z
  let f:ℝ→FilledCylinder:=fun s=>cylinderCapParam upper (z.1,((s:ℂ),c))
  have hf:Continuous f:=
    (cylinderCapParam_smooth upper).continuous.comp
      (continuous_const.prodMk (Complex.continuous_ofReal.prodMk continuous_const))
  have hzero:f 0=z:=by
    change cylinderCapParam upper (z.1,((0:ℂ),c))=z
    have he:(z.1,((0:ℂ),c))=cylinderCapCoords upper z:=by
      simp [cylinderCapCoords,hx,c]
    rw [he,cylinderCapParam_coords hcap]
  have hsub:f '' Ioo 0 (Real.pi/2)⊆principalCylinderSet:=by
    rintro _ ⟨s,hs,rfl⟩
    have ha:((s:ℂ),c)∈polarDisk:=by
      change ‖(s:ℂ)‖<Real.pi/2
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1]
      exact hs.2
    have h1:f s∈cylinderCapSet upper:=polarCapMap_mem ha
    have h2:f s∈cylinderCapSet (!upper):=
      (polarCap_overlap_iff ha).mpr (by change (s:ℂ)≠0;exact_mod_cast hs.1.ne')
    cases upper <;> simp at h2 <;> exact ⟨by assumption,by assumption⟩
  have hcl:(0:ℝ)∈closure (Ioo 0 (Real.pi/2)):=by
    rw [closure_Ioo (by positivity)]
    exact ⟨le_rfl,by positivity⟩
  rw [←hzero]
  exact closure_mono hsub (mem_closure_image hf.continuousAt hcl)

/-- The actual coordinate matrix of the given native metric. -/
def cylinderRawChartMetric (G:PseudoRiemannianMetric IX FilledCylinder)(p:FilledCylinder)
    (y:Vec4):Matrix (Fin 4) (Fin 4) ℝ:=
  fun i j=>G.form ((cylinderRawChart p).symm y)
    (mfderiv IV IX (cylinderRawChart p).symm y (basisVec4 i))
    (mfderiv IV IX (cylinderRawChart p).symm y (basisVec4 j))

theorem cylinderRawChartMetric_symm (G:PseudoRiemannianMetric IX FilledCylinder)
    (p:FilledCylinder)(y:Vec4):(cylinderRawChartMetric G p y).IsSymm:=by
  ext i j
  exact G.symmetric _ _ _

theorem raw_sum_basis (v:Vec4):∑i:Fin 4,v i • basisVec4 i=v:=by
  funext j
  simp [basisVec4,Finset.sum_ite_eq]

theorem cylinderRawChartMetric_pair (G:PseudoRiemannianMetric IX FilledCylinder)
    (p:FilledCylinder)(y u v:Vec4):
    G.form ((cylinderRawChart p).symm y) (mfderiv IV IX (cylinderRawChart p).symm y u)
       (mfderiv IV IX (cylinderRawChart p).symm y v)=
      ∑i:Fin 4,∑j:Fin 4,cylinderRawChartMetric G p y i j*u i*v j:=by
  conv_lhs => rw [←raw_sum_basis u,←raw_sum_basis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold cylinderRawChartMetric
  ring

theorem cylinderRawChartMetric_posDef (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀z (u:TangentSpace IX z),u≠0→0<G.form z u u)
    {p:FilledCylinder}{y:Vec4}(hy:y∈(cylinderRawChart p).target):
    (cylinderRawChartMetric G p y).PosDef:=by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    change star (cylinderRawChartMetric G p y j i)=cylinderRawChartMetric G p y i j
    rw [star_trivial]
    exact G.symmetric _ _ _
  · intro v hv
    have hi:=cylinderRawChart_inverse_deriv_injective hy
    have hne:mfderiv IV IX (cylinderRawChart p).symm y v≠0:=by
      intro h
      apply hv
      apply hi
      rw [h,map_zero]
    have h:=hG ((cylinderRawChart p).symm y) _ hne
    rw [cylinderRawChartMetric_pair] at h
    convert h using 1
    simp only [dotProduct,mulVec,star_trivial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/- Generic moving-tangent evaluation avoids conflating the product
chart model with its underlying normed vector space. -/
private theorem metricParamPair_smooth {E H M V:Type*}
    [NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace H]
    (I:ModelWithCorners ℝ E H)[TopologicalSpace M][ChartedSpace H M][IsManifold I ∞ M]
    [NormedAddCommGroup V][NormedSpace ℝ V]
    (G:PseudoRiemannianMetric I M){f:V→M}{y:V}
    (hf:ContMDiffAt 𝓘(ℝ,V) I ∞ f y)(u v:V):
    ContMDiffAt 𝓘(ℝ,V) IR ∞
      (fun q=>G.form (f q) (mfderiv 𝓘(ℝ,V) I f q u) (mfderiv 𝓘(ℝ,V) I f q v)) y:=by
  have hbase (w:V):ContMDiffAt 𝓘(ℝ,V) (𝓘(ℝ,V)).tangent ∞
      (fun q:V=>TotalSpace.mk' V (E:=TangentSpace 𝓘(ℝ,V)) q w) y:=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have hv (w:V):ContMDiffAt 𝓘(ℝ,V) I.tangent ∞
      (fun q=>TotalSpace.mk' E (E:=TangentSpace I) (f q) (mfderiv 𝓘(ℝ,V) I f q w)) y:=by
    have hm:=hf.contMDiffAt_tangentMap
      (X:=TotalSpace.mk' V (E:=TangentSpace 𝓘(ℝ,V)) y w) (m:=∞) (by simp)
    exact hm.comp y (hbase w)
  have hG:ContMDiffAt 𝓘(ℝ,V) (I.prod 𝓘(ℝ,E→L[ℝ]E→L[ℝ]ℝ)) ∞
      (fun q=>TotalSpace.mk' (E→L[ℝ]E→L[ℝ]ℝ)
        (E:=fun z:M=>TangentSpace I z→L[ℝ]TangentSpace I z→L[ℝ]ℝ)
        (f q) (G.form (f q))) y:=(G.smooth_form (f y)).comp y hf
  have hpair:=hG.clm_bundle_apply₂ (F₃:=ℝ) (E₃:=Bundle.Trivial M ℝ) (hv u) (hv v)
  have hc:=(Bundle.contMDiffAt_totalSpace.mp hpair).2
  simpa only [Trivial.fiberBundle_trivializationAt',Trivial.trivialization_apply] using hc

/-- Smoothness of each actual metric coefficient follows from
smoothness of the original metric and its actual inverse-chart
differentials evaluated on genuine constant tangent fields. -/
theorem cylinderRawChartMetric_smooth (G:PseudoRiemannianMetric IX FilledCylinder)
    (p:FilledCylinder)(i j:Fin 4):
    ContDiffOn ℝ ∞ (fun y=>cylinderRawChartMetric G p y i j) (cylinderRawChart p).target:=by
  intro y hy
  have H:=metricParamPair_smooth IX G (cylinderRawChart_inverse_smoothAt hy) (basisVec4 i) (basisVec4 j)
  exact H.contDiffAt.contDiffWithinAt

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
