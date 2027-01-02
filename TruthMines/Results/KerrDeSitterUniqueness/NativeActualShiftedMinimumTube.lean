/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderLimitFamily
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderPolarFold
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseTubeLocalProduct
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseShiftedFamily
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseInitialCritical
import Mathlib.Tactic

/-! The actual translated cylinder's minimum comparison at a
genuinely admitted affine leaf. The original represented fields,
the actual endpoint and the same shifted native optical map are
retained. The initial criticality and length come from the proved
endpoint identities; the actual physical rates and collapsed-axis
minimum then furnish the true local tube data. No global gluing or
continuation is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter Function
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The very same represented field and shifted map have true minimum
rigidity, giving all the inputs to the separately proved local tube
product. In particular the endpoint need not be parametrized by the
original minimizing geodesic. -/
theorem actualTranslatedCylinder_shifted_minimum_tube_data
    {η Λ J a0 A δ₀:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    {v:Fin 4→E₂→ℝ}(hv:v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A)
    {φ:OrbitPlane→OrbitPlane}{Jdom:Set ℝ}{τ δ D:ℝ}
    (endpoint:InfiniteLapseEndpointLeaf (v 2) (v 0) (translatedCylinderAxial v)
      (translatedCylinderTwist J v) φ Jdom τ D)
    (family:InfiniteStripOpticalFamily (translatedCylinderOpticalLog v)
      (fun s=>φ (s,τ)) (φ∘opticalTimeShift τ) δ)
    (hmin:D≤finiteAreaDistance 1 (translatedCylinderComparisonFields J v)
      infiniteAreaStrip (0,0) (0,Real.pi)):
    let ψ:=φ∘opticalTimeShift τ
    let O:=nativeCornerStrip (-η) (Real.pi+η)
    let V:=translatedCylinderAxial v
    let Y:=translatedCylinderTwist J v
    InfiniteLapseTubeData (v 2) (v 0) V Y O (fun s=>φ (s,τ)) ψ δ∧
    MapsTo (microscopicEuclidean∘ψ) (Icc (0:ℝ) 1×ˢIoo (-δ) δ) O∧
    (∀t∈Ioo (-δ) δ,(∫s in (0:ℝ)..1,infiniteLapseFlowDensity (v 2) (v 0) V Y ψ (s,t))=D)∧
    ∀z∈Ioo 0 1×ˢIoo (-δ) δ,
      infiniteLapseFlowDensity (v 2) (v 0) V Y ψ z=infiniteLapseFlowDensity (v 2) (v 0) V Y ψ (z.1,0)∧
      infiniteLapseFlowMean (v 2) (v 0) V Y ψ z=0∧
      infiniteLapseFlowSecondFormSq (v 2) (v 0) V Y ψ z=0∧
      infiniteLapseFlowTwistNormal (v 0) V Y ψ z=0∧
      infiniteLapseFlowAngular (v 0) V ψ z=0:=by
  intro ψ O V Y
  let F:=translatedCylinderComparisonFields J v
  let P:=Ioo (0:ℝ) 1×ˢIoo (-δ) δ
  have hs:=hv.1
  have hf:=hv.2.1
  obtain ⟨_,hr,_⟩:=actualTranslatedCylinderLimitFamily_boundary hΛ hJ hδ₀ hδπ hη hηπ ha0 hv
  have Oo:IsOpen O:=nativeCornerStrip_open _ _
  have coordSmooth:ContDiff ℝ ∞ (fun z:E₂=>z 1):=(EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff
  have sineSmooth:ContDiff ℝ ∞ (fun z:E₂=>Real.sin (z 1)):=coordSmooth.sin
  have Vs:ContDiffOn ℝ ∞ V O:=(hs 1).mul sineSmooth.contDiffOn
  have ref:ContDiff ℝ ∞ (referenceTwist J∘euclideanPlane):=(referenceTwist_smooth J).comp euclideanPlane.contDiff
  have Ys:ContDiffOn ℝ ∞ Y O:=ref.contDiffOn.add ((sineSmooth.pow 4).contDiffOn.mul (hs 3))
  have image:MapsTo (microscopicEuclidean∘ψ) (Icc (0:ℝ) 1×ˢIoo (-δ) δ) O:=by
    intro z hz
    have hp:=(family.closedImage hz).2
    change -η<(ψ z).2∧(ψ z).2<Real.pi+η
    exact ⟨by linarith [hp.1],by linarith [hp.2]⟩
  have hp(z:OrbitPlane)(hz:z∈P):microscopicEuclidean (ψ z)∈nativeCornerStrip 0 Real.pi:=
    (family.interiorImage hz).2
  have hpO(z:OrbitPlane)(hz:z∈P):microscopicEuclidean (ψ z)∈O:=
    image ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have pos(z:OrbitPlane)(hz:z∈P):0<v 0 (microscopicEuclidean (ψ z))∧0<V (microscopicEuclidean (ψ z)):=by
    have q:=hp z hz
    have hk:({microscopicEuclidean (ψ z)}:Set E₂)⊆translatedCylinderPrincipal:=
      singleton_subset_iff.mpr (Ioo_subset_Icc_self q)
    obtain ⟨m,hm,H⟩:=hf _ isCompact_singleton hk
    have h:=H _ (mem_singleton _)
    exact ⟨hm.trans_le h.1,mul_pos (hm.trans_le h.2) (Real.sin_pos_of_pos_of_lt_pi q.1 q.2)⟩
  have substatic:=(actualTranslatedCylinderLimitFamily_equations hη ha0 hv).2.1
  have rates(z:OrbitPlane)(hz:z∈P):InfiniteLapseFlowRates (v 2) (v 0) V Y ψ z:=
    infiniteLapseFlow_rates_of_family Oo (hs 2) (hs 0) Vs Ys family hz (hpO z hz)
      (pos z hz).1 (pos z hz).2 (substatic _ (hp z hz))
  obtain ⟨As,_,_,_,_,factor⟩:=translatedCylinder_globalAreaFactor (J:=J) hη hηπ hs hf hr
  have hF:ContinuousOn (completionDensity F) infiniteAreaStrip:=by
    apply (((Real.contDiff_sin.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : OrbitPlane→ℝ))).mul As).continuous.continuousOn).congr
    exact factor
  have haxis(p:OrbitPlane)(_hp:p∈infiniteAreaStrip)(h:p.2=0∨p.2=Real.pi):F.axial p=0:=by
    change v 1 (microscopicEuclidean p)*Real.sin p.2=0
    rcases h with h|h
    · rw [h,Real.sin_zero,mul_zero]
    · rw [h,Real.sin_pi,mul_zero]
  have crit(s:ℝ)(h:s∈Ioo 0 1):infiniteLapseFlowMean (v 2) (v 0) V Y ψ (s,0)=0:=by
    change infiniteLapseFlowMean (v 2) (v 0) V Y (φ∘opticalTimeShift τ) (s,0)=0
    rw [infiniteLapseFlowMean_opticalTimeShift]
    simpa [opticalTimeShift] using endpoint.mean_zero s h
  obtain ⟨length,rigid⟩:=infiniteLapseFlow_minimum_rigidity_of_initial_mean_zero family hF haxis
    (fun z hz=>(pos z hz).1) (fun z hz=>(pos z hz).2) rates crit endpoint.length_eq hmin
  have vd(z:OrbitPlane)(hz:z∈P):DifferentiableAt ℝ (V∘microscopicEuclidean) (ψ z):=
    (((Vs.contDiffAt (Oo.mem_nhds (hpO z hz))).comp (ψ z) microscopicEuclidean_smooth.contDiffAt)).differentiableAt (by simp)
  have yd(z:OrbitPlane)(hz:z∈P):DifferentiableAt ℝ (Y∘microscopicEuclidean) (ψ z):=
    (((Ys.contDiffAt (Oo.mem_nhds (hpO z hz))).comp (ψ z) microscopicEuclidean_smooth.contDiffAt)).differentiableAt (by simp)
  have invariant(z:OrbitPlane)(hz:z∈P):=
    infiniteLapseFlow_metric_invariants_of_rigidity family
      (fun z hz=>(pos z hz).1) (fun z hz=>(pos z hz).2) vd yd rigid hz
  exact ⟨{
    open_set:=Oo,sigma_smooth:=hs 2,lapse_smooth:=hs 0,axial_smooth:=Vs,twist_smooth:=Ys,
    optical:=family,image:=hpO,positive:=pos,substatic:=fun z hz=>substatic _ (hp z hz),
    leaf_metric:=fun z hz=>(invariant z hz).1,
    leaf_axial:=fun z hz=>(invariant z hz).2.1,
    leaf_twist:=fun z hz=>(invariant z hz).2.2.1},image,length,rigid⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
