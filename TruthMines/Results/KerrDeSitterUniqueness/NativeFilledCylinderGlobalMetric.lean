/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderMetricSmooth
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.InducedMetric
import Mathlib.Tactic

/-! # The conditional intrinsic metric on the filled cylinder

The genuine principal region and the two genuine small cap regions
are an open cover of the real product with the filled sphere.
The positive tangent forms already agree on their overlaps.
Their pointwise gluing is smooth in the actual atlas frames, and
positive definiteness yields nondegeneracy. No Ricci, completeness,
or particular limit regularity statement is inferred. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere

local notation "IX" => filledCylinderModel
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,CylinderModel→L[ℝ]CylinderModel→L[ℝ]ℝ)

theorem principalCylinderSet_open:IsOpen principalCylinderSet:=
  (cylinderCapSet_open false).inter (cylinderCapSet_open true)

theorem nearCylinderCap_open (R:ℝ)(upper:Bool):IsOpen (nearCylinderCap R upper):=by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hN:ContinuousAt (fun q:FilledCylinder=>‖cylinderNormal upper q‖) z:=
    (cylinderNormal_smoothAt hz.1).continuousAt.norm
  have hnorm:∀ᶠ q in 𝓝 z,‖cylinderNormal upper q‖<R/4:=
    hN.tendsto (Iio_mem_nhds hz.2)
  exact inter_mem ((cylinderCapSet_open upper).mem_nhds hz.1) hnorm

/-- The actual three regions cover the filled cylinder, including
both collapsed circles. A point not in the principal region has a
zero normal coordinate in its surviving cap. -/
theorem filledCylinder_open_cover {R:ℝ}(hR:0<R)(z:FilledCylinder):
    z∈principalCylinderSet∨z∈nearCylinderCap R false∨z∈nearCylinderCap R true:=by
  have hcov:z.2∈sphereCap false∪sphereCap true:=by rw [sphereCap_cover];exact mem_univ _
  by_cases hfalse:z∈cylinderCapSet false
  · by_cases htrue:z∈cylinderCapSet true
    · exact Or.inl ⟨hfalse,htrue⟩
    · have hzero:capNormal false z.2.1=0:=by
        by_contra h
        exact htrue h
      have hN:cylinderNormal false z=0:=by
        change radialArcsin (capNormal false z.2.1)=0
        rw [hzero,radialArcsin_zero]
      exact Or.inr (Or.inl ⟨hfalse,by change ‖cylinderNormal false z‖<R/4; rw [show ‖cylinderNormal false z‖=0 by simp [hN]];positivity⟩)
  · have htrue:z∈cylinderCapSet true:=hcov.resolve_left hfalse
    have hzero:capNormal true z.2.1=0:=by
      by_contra h
      exact hfalse h
    have hN:cylinderNormal true z=0:=by
      change radialArcsin (capNormal true z.2.1)=0
      rw [hzero,radialArcsin_zero]
    exact Or.inr (Or.inr ⟨htrue,by change ‖cylinderNormal true z‖<R/4; rw [show ‖cylinderNormal true z‖=0 by simp [hN]];positivity⟩)

/-- The actual tangent-valued form is chosen from the open cover.
Agreement makes the choice immaterial on each of its regions. -/
def filledCylinderForm {R:ℝ}(F:FilledStaticProfiles R)(H:Bool→OrbitPlane→ℝ)(z:FilledCylinder):
    TangentSpace IX z→L[ℝ]TangentSpace IX z→L[ℝ]ℝ:=by
  classical
  exact if z∈principalCylinderSet then cylinderPolarForm F false z
    else if z∈nearCylinderCap R false then cylinderCapForm F H false z
    else cylinderCapForm F H true z

theorem filledCylinderForm_principal {R:ℝ}(F:FilledStaticProfiles R)(H:Bool→OrbitPlane→ℝ)
    {z:FilledCylinder}(hz:z∈principalCylinderSet):
    filledCylinderForm F H z=cylinderPolarForm F false z:=by
  classical
  simp only [filledCylinderForm,ite_eq_left hz]

theorem filledCylinderForm_cap {R:ℝ}(F:FilledStaticProfiles R)(H:Bool→OrbitPlane→ℝ)
    (hEq:∀upper,∀z∈nearCylinderCap R upper,z∈principalCylinderSet→
      cylinderCapForm F H upper z=cylinderPolarForm F false z)
    {upper:Bool}{z:FilledCylinder}(hz:z∈nearCylinderCap R upper):
    filledCylinderForm F H z=cylinderCapForm F H upper z:=by
  classical
  by_cases hP:z∈principalCylinderSet
  · rw [filledCylinderForm_principal F H hP,hEq upper z hz hP]
  · cases upper
    · simp only [filledCylinderForm,ite_eq_right hP,ite_eq_left hz]
    · have hfalse:z∉nearCylinderCap R false:=fun hf=>hP ⟨hf.1,hz.1⟩
      simp only [filledCylinderForm,ite_eq_right hP,ite_eq_right hfalse]

theorem filledCylinderForm_positive {R:ℝ}(hR:0<R)(F:FilledStaticProfiles R)(H:Bool→OrbitPlane→ℝ)
    (hM:∀upper,∀ z∈nearCylinderCap R upper,(cylinderCapMatrix F H upper z).PosDef)
    (hEq:∀upper,∀z∈nearCylinderCap R upper,z∈principalCylinderSet→
      cylinderCapForm F H upper z=cylinderPolarForm F false z)
    (z:FilledCylinder){u:TangentSpace IX z}(hu:u≠0):0<filledCylinderForm F H z u u:=by
  rcases filledCylinder_open_cover hR z with hp|hf|ht
  · rw [filledCylinderForm_principal F H hp]
    exact cylinderPolarForm_pos F hp hu
  · rw [filledCylinderForm_cap F H hEq hf]
    exact cylinderCapForm_pos F H hf.1 (hM false z hf) hu
  · rw [filledCylinderForm_cap F H hEq ht]
    exact cylinderCapForm_pos F H ht.1 (hM true z ht) hu

theorem filledCylinderForm_symmetric {R:ℝ}(hR:0<R)(F:FilledStaticProfiles R)(H:Bool→OrbitPlane→ℝ)
    (hM:∀upper,∀ z∈nearCylinderCap R upper,(cylinderCapMatrix F H upper z).PosDef)
    (hEq:∀upper,∀z∈nearCylinderCap R upper,z∈principalCylinderSet→
      cylinderCapForm F H upper z=cylinderPolarForm F false z)
    (z:FilledCylinder)(u v:TangentSpace IX z):
    filledCylinderForm F H z u v=filledCylinderForm F H z v u:=by
  rcases filledCylinder_open_cover hR z with hp|hf|ht
  · rw [filledCylinderForm_principal F H hp]
    exact cylinderPolarForm_symm F false z u v
  · rw [filledCylinderForm_cap F H hEq hf]
    exact cylinderCapForm_symm F H (hM false z hf) u v
  · rw [filledCylinderForm_cap F H hEq ht]
    exact cylinderCapForm_symm F H (hM true z ht) u v

theorem filledCylinderForm_eval_smooth {R:ℝ}(hR:0<R)(F:FilledStaticProfiles R)(H:Bool→OrbitPlane→ℝ)
    (hS:∀upper i j,ContDiffOn ℝ ∞
      (fun w:E₃×ℝ=>elementaryFlatCartesianMetric (filledEdgeE F upper) (filledEdgeP F upper)
        (filledEdgeW F upper) (H upper) w.1 i j)
      {w:E₃×ℝ|‖radialProj w.1‖<R/4})
    (hEq:∀upper,∀z∈nearCylinderCap R upper,z∈principalCylinderSet→
      cylinderCapForm F H upper z=cylinderPolarForm F false z)
    {z:FilledCylinder}{V W:CylinderTangentField}(hV:CylinderFieldSmoothAt V z)(hW:CylinderFieldSmoothAt W z):
    ContMDiffAt IX IR ∞ (fun q=>filledCylinderForm F H q (V q) (W q)) z:=by
  rcases filledCylinder_open_cover hR z with hp|hf|ht
  · refine (cylinderPolarForm_eval_smooth F hp hV hW).congr_of_eventuallyEq ?_
    filter_upwards [principalCylinderSet_open.mem_nhds hp] with q hq
    rw [filledCylinderForm_principal F H hq]
  · refine (cylinderCapForm_eval_smooth F H hf (hS false) hV hW).congr_of_eventuallyEq ?_
    filter_upwards [(nearCylinderCap_open R false).mem_nhds hf] with q hq
    rw [filledCylinderForm_cap F H hEq hq]
  · refine (cylinderCapForm_eval_smooth F H ht (hS true) hV hW).congr_of_eventuallyEq ?_
    filter_upwards [(nearCylinderCap_open R true).mem_nhds ht] with q hq
    rw [filledCylinderForm_cap F H hEq hq]

/- Work in the actual native product atlas (whose chart model is
ModelProd). The same moving-frame argument as
AtlasChart.bilinearSection_smooth_of_fields works directly in the
tangent-bundle trivialization, without changing the atlas. -/
set_option maxHeartbeats 1200000 in
private theorem bilinearSection_smooth_native {E H M:Type*}
    [NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E][FiniteDimensional ℝ E]
    [TopologicalSpace H] (I:ModelWithCorners ℝ E H)
    [TopologicalSpace M][ChartedSpace H M][IsManifold I ∞ M]
    (B:∀z:M,TangentSpace I z→L[ℝ]TangentSpace I z→L[ℝ]ℝ)
    (h:∀(z:M)(V W:∀q:M,TangentSpace I q),
      ContMDiffAt I I.tangent ∞ (fun q=>TotalSpace.mk' E q (V q)) z→
      ContMDiffAt I I.tangent ∞ (fun q=>TotalSpace.mk' E q (W q)) z→
      ContMDiffAt I IR ∞ (fun q=>B q (V q) (W q)) z):
    ContMDiff I (I.prod 𝓘(ℝ,E→L[ℝ]E→L[ℝ]ℝ)) ∞
      (fun z=>TotalSpace.mk' (E→L[ℝ]E→L[ℝ]ℝ) z (B z)):=by
  intro z
  rw [Bundle.contMDiffAt_section]
  let C : M → (E →L[ℝ] E →L[ℝ] ℝ) :=
    fun q => (trivializationAt (E→L[ℝ]E→L[ℝ]ℝ)
      (fun s:M=>TangentSpace I s→L[ℝ]TangentSpace I s→L[ℝ]ℝ)
      z ⟨q,B q⟩).2
  let T := trivializationAt E (TangentSpace I) z
  have hb : T.baseSet ∈ 𝓝 z :=
    T.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)
  let field (u:E) : ∀q:M,TangentSpace I q := fun q => T.symm q u
  have hs (u:E) : ContMDiffAt I I.tangent ∞
      (fun q=>TotalSpace.mk' E q (field u q)) z := by
    change ContMDiffAt I (I.prod 𝓘(ℝ,E)) ∞
      (fun q=>TotalSpace.mk' E q (field u q)) z
    rw [Bundle.contMDiffAt_section]
    refine (contMDiffAt_const (c:=u)).congr_of_eventuallyEq ?_
    filter_upwards [hb] with q hq
    change (T ⟨q,T.symm q u⟩).2=u
    rw [T.apply_mk_symm hq]
  have hpair (u v:E):ContMDiffAt I IR ∞ (fun q=>C q u v) z:=by
    refine (h z (field u) (field v) (hs u) (hs v)).congr_of_eventuallyEq ?_
    filter_upwards [hb] with q hq
    change ContinuousLinearMap.inCoordinates E (TangentSpace I)
      (E→L[ℝ]ℝ) (fun p=>TangentSpace I p→L[ℝ]ℝ)
      z q z q (B q) u v = _
    rw [inCoordinates_apply_eq₂ hq hq
      (show q ∈ (trivializationAt ℝ (fun _:M=>ℝ) z).baseSet from trivial)]
    simp [field,T]
  change ContMDiffAt I 𝓘(ℝ,E→L[ℝ]E→L[ℝ]ℝ) ∞ C z
  rw [contMDiffAt_iff_source,contMDiffWithinAt_iff_contDiffWithinAt]
  apply contDiffWithinAt_clm_apply.mpr
  intro u
  apply contDiffWithinAt_clm_apply.mpr
  intro v
  exact (contMDiffAt_iff_source.mp (hpair u v)).contDiffWithinAt

set_option maxHeartbeats 1200000 in
/-- A genuine globally smooth positive metric on the filled cylinder
conditional solely on the explicit smooth even profile/trace and
positive-side matches. Its actual local tangent pullbacks are the
previously proved Cartesian cap and principal polar forms. -/
theorem filledCylinder_metric_exists {R:ℝ}(hR:0<R)(F:FilledStaticProfiles R):
    ∃H:Bool→OrbitPlane→ℝ,∃G:PseudoRiemannianMetric IX FilledCylinder,
      (∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)∧
      (∀upper,∀z∈nearCylinderCap R upper,G.form z=cylinderCapForm F H upper z)∧
      (∀z (u:TangentSpace IX z),u≠0→0<G.form z u u):=by
  obtain ⟨H,_,hS,hM,hEq⟩:=filledStatic_local_metric_forms hR F
  let G:PseudoRiemannianMetric IX FilledCylinder:=
    {form:=filledCylinderForm F H
     smooth_form:=by
       apply bilinearSection_smooth_native IX
       intro z V W hV hW
       exact filledCylinderForm_eval_smooth hR F H hS hEq hV hW
     symmetric:=filledCylinderForm_symmetric hR F H hM hEq
     nondegenerate:=by
       intro z u v h
       by_contra huv
       have hsub:u-v≠0:=sub_ne_zero.mpr huv
       have hp:=filledCylinderForm_positive hR F H hM hEq z hsub
       have he:filledCylinderForm F H z (u-v)=0:=by rw [map_sub,h,sub_self]
       rw [he,zero_apply] at hp
       exact (lt_irrefl 0) hp}
  exact ⟨H,G,fun _ hz=>filledCylinderForm_principal F H hz,
    fun _ _ hz=>filledCylinderForm_cap F H hEq hz,fun z _ hu=>filledCylinderForm_positive hR F H hM hEq z hu⟩

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
