/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualGoodWindowEndpoint
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualShiftedMinimumTube
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualClosedLocalProduct
import Mathlib.Tactic

/-! Restart a bounded spatial window on the very same native normal
family. The new critical leaf and optical family are genuine, and
their actual rigid coefficients agree with the original anchor. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Bundle Set Filter Function Metric
open scoped Topology ContDiff Manifold Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

local notation "Plane" => (ℝ × ℝ)
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable {η Λ J a0 A:ℝ}{H:ActualTranslatedCylinderOpenMinimumMeridian η Λ J a0 A}

/-- The actual endpoint neighborhood contains good slices relative
to the original time zero. No new normal trajectories are chosen. -/
theorem ActualTranslatedCylinderNativeMinimumFlow.good_endpoint_neighborhood
    (N:ActualTranslatedCylinderNativeMinimumFlow H)
    {δ₀:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    {τ:ℝ}(E:ActualNativeWindowEndpoint N τ):
    ∃δ>0,∀r∈Ioo (τ-δ) (τ+δ),N.GoodSliceAt 0 r:=by
  let G:=H.minimum
  let v:=G.v
  let φ:=N.nativeMap
  let σ:=v 2
  let U:=v 0
  let V:=translatedCylinderAxial v
  let Y:=translatedCylinderTwist J v
  let b:=translatedCylinderOpticalLog v
  let b₀:=translatedCylinderGlobalOpticalLog v
  let ψ:=φ∘opticalTimeShift τ
  obtain ⟨bs,even0,evenπ,_,germ⟩:=actualTranslatedCylinder_globalOpticalLog hΛ hJ hδ₀ hδπ hη hηπ ha0 G.member
  have evenπ' (x y:ℝ):b₀ (x,2*Real.pi-y)=b₀ (x,y):=by
    have e:=evenπ x (y-Real.pi)
    rwa [show Real.pi-(y-Real.pi)=2*Real.pi-y by ring,show Real.pi+(y-Real.pi)=y by ring] at e
  have acc:∀z∈E.W×ˢIoo (τ-E.ε) (τ+E.ε),
      planeD 1 (planeD 1 φ) z=conformalAcceleration 1 b₀ (φ z) (planeD 1 φ z):=
    native_optical_family_acceleration N.b_smooth N.D N.hreg N.compatible N.torsion_free
      E.open_set isOpen_Ioo E.domain E.smooth
  obtain ⟨δ,hδ,hδε,F'⟩:=infiniteLapseFlow_shifted_optical_family E.leaf E.open_set E.compact_subset
    E.ε_pos E.smooth bs even0 evenπ' germ acc
  have F:InfiniteStripOpticalFamily b (fun s=>φ (s,τ)) ψ δ:=F'
  obtain ⟨T,image,length,rigid⟩:=actualTranslatedCylinder_shifted_minimum_tube_data
    hΛ hJ hδ₀ hδπ hη hηπ ha0 G.member E.leaf F G.D_distance.ge
  have shift(s t:ℝ):opticalTimeShift τ (s,t)=(s,τ+t):=rfl
  have hshift0(s:ℝ):opticalTimeShift τ (s,0)=(s,τ):=by simp [opticalTimeShift]
  have metric_shift(z:Plane)(i j:OrbitSlot):
      infiniteTubeMetric (σ∘microscopicEuclidean) ψ z i j=
        infiniteTubeMetric (σ∘microscopicEuclidean) φ (opticalTimeShift τ z) i j:=by
    unfold infiniteTubeMetric ψ
    rw [planeD_opticalTimeShift,planeD_opticalTimeShift]
    rfl
  have angular_shift(z:Plane):
      infiniteLapseFlowAngular U V ψ z=infiniteLapseFlowAngular U V φ (opticalTimeShift τ z):=by
    simp only [ψ,infiniteLapseFlowAngular,infiniteLapseFlowNormal,planeD_opticalTimeShift,Function.comp_apply]
  have twist_shift(z:Plane):
      infiniteLapseFlowTwistNormal U V Y ψ z=infiniteLapseFlowTwistNormal U V Y φ (opticalTimeShift τ z):=by
    simp only [ψ,infiniteLapseFlowTwistNormal,infiniteLapseFlowNormal,planeD_opticalTimeShift,Function.comp_apply]
  have II_shift(z:Plane):
      infiniteLapseFlowSecondFormSq σ U V Y ψ z=infiniteLapseFlowSecondFormSq σ U V Y φ (opticalTimeShift τ z):=by
    unfold infiniteLapseFlowSecondFormSq
    rw [angular_shift,infiniteLapseFlowMean_opticalTimeShift]
  have density_shift(z:Plane):
      infiniteLapseFlowDensity σ U V Y ψ z=infiniteLapseFlowDensity σ U V Y φ (opticalTimeShift τ z):=
    infiniteLapseFlowDensity_opticalTimeShift τ z
  have anchor:N.AnchorAgreement 0 τ:={
    anchor_ref_positive:=E.anchor_ref_positive
    time_ref_positive:=E.time_ref_positive
    metric:=fun s hs=>(E.leaf.invariants s hs).1
    axial:=fun s hs=>(E.leaf.invariants s hs).2.1
    twist:=fun s hs=>(E.leaf.invariants s hs).2.2.1
    density:=fun s hs=>(E.leaf.invariants s hs).2.2.2
    lapse:=E.lapse_anchor}
  refine ⟨δ,hδ,?_⟩
  intro r hr
  let t:=r-τ
  have ht:t∈Ioo (-δ) δ:=by
    dsimp [t]
    exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hsh(s:ℝ):opticalTimeShift τ (s,t)=(s,r):=by
    rw [shift]
    congr 1
    dsimp [t]
    ring
  have hp(s:ℝ):ψ (s,t)=φ (s,r):=congrArg φ (hsh s)
  have hp0(s:ℝ):ψ (s,0)=φ (s,τ):=congrArg φ (hshift0 s)
  have hd(s:ℝ)(i:OrbitSlot):planeD i ψ (s,t)=planeD i φ (s,r):=by
    change planeD i (φ∘opticalTimeShift τ) (s,t)=_
    rw [planeD_opticalTimeShift,hsh]
  have hn(s:ℝ)(hs:s∈Icc 0 1):(s,r)∈E.W×ˢIoo (τ-E.ε) (τ+E.ε):=
    ⟨E.compact_subset hs,⟨by linarith [hr.1],by linarith [hr.2]⟩⟩
  have closed(s:ℝ)(hs:s∈Icc 0 1):φ (s,r)∈infiniteAreaStrip:=by
    rw [←hp]
    exact F.closedImage ⟨hs,ht⟩
  have pos(s:ℝ)(hs:s∈Icc 0 1):0<U (microscopicEuclidean (φ (s,r))):=by
    obtain ⟨m,hm,Fm⟩:=G.member.2.1 {microscopicEuclidean (φ (s,r))} isCompact_singleton
      (singleton_subset_iff.mpr (closed s hs).2)
    exact hm.trans_le (Fm _ (mem_singleton _)).1
  have coeff(s:ℝ)(hs:s∈Icc 0 1):
      0 < infiniteTubeMetric (σ∘microscopicEuclidean) φ (s,r) 0 0∧
      infiniteTubeMetric (σ∘microscopicEuclidean) φ (s,r) 0 0=
        infiniteTubeMetric (σ∘microscopicEuclidean) φ (s,τ) 0 0∧
      V (microscopicEuclidean (φ (s,r)))=V (microscopicEuclidean (φ (s,τ)))∧
      Y (microscopicEuclidean (φ (s,r)))=Y (microscopicEuclidean (φ (s,τ)))∧
      infiniteTubeLapse U φ (s,r)=infiniteTubeLapse U φ (s,τ)*
        (infiniteTubeLapse U φ (1/2,r)/infiniteTubeLapse U φ (1/2,τ))∧
      infiniteLapseFlowDensity σ U V Y φ (s,r)=infiniteLapseFlowDensity σ U V Y φ (s,τ):=by
    have C:=T.closed_product_coefficients image (fun z hz=>(rigid z hz).1) ht hs
    change 0 < infiniteTubeMetric (σ∘microscopicEuclidean) ψ (s,t) 0 0∧
      infiniteTubeMetric (σ∘microscopicEuclidean) ψ (s,t) 0 0=
        infiniteTubeMetric (σ∘microscopicEuclidean) ψ (s,0) 0 0∧
      V (microscopicEuclidean (ψ (s,t)))=V (microscopicEuclidean (ψ (s,0)))∧
      Y (microscopicEuclidean (ψ (s,t)))=Y (microscopicEuclidean (ψ (s,0)))∧
      U (microscopicEuclidean (ψ (s,t)))=
        U (microscopicEuclidean (ψ (s,0)))*infiniteTubeTimeFactor U ψ t∧
      infiniteLapseFlowDensity σ U V Y ψ (s,t)=infiniteLapseFlowDensity σ U V Y ψ (s,0) at C
    simp only [infiniteTubeTimeFactor,infiniteTubeLapse,metric_shift,density_shift,hsh,hshift0,hp,hp0] at C ⊢
    exact C
  have mid:(1/2:ℝ)∈Icc 0 1:=by norm_num
  have agr:N.AnchorAgreement τ r:={
    anchor_ref_positive:=E.time_ref_positive
    time_ref_positive:=pos _ mid
    metric:=fun s hs=>(coeff s hs).2.1
    axial:=fun s hs=>(coeff s hs).2.2.1
    twist:=fun s hs=>(coeff s hs).2.2.2.1
    density:=fun s hs=>(coeff s hs).2.2.2.2.2
    lapse:=fun s hs=>(coeff s hs).2.2.2.2.1}
  refine ⟨{
    native_domain:=fun s hs=>E.domain (hn s hs)
    native_radial:=fun s hs=>E.radial (s,r) (hn s hs)
    regular:=fun s hs=>E.smooth.contDiffAt ((E.open_set.prod isOpen_Ioo).mem_nhds (hn s hs))
    closed_image:=closed
    signed_image:=fun s hs=>by
      change φ (s,r)∈translatedCylinderOrbitStrip η
      have Q:0≤(φ (s,r)).2∧(φ (s,r)).2≤Real.pi:=(closed s hs).2
      exact ⟨mem_univ _,⟨by linarith [Q.1],by linarith [Q.2]⟩⟩
    principal_image:=fun s hs=>by
      change φ (s,r)∈((univ:Set ℝ)×ˢIoo 0 Real.pi)
      rw [←hp];exact F.interiorImage ⟨hs,ht⟩
    axis_endpoints:=by
      change (φ (0,r)).2=0∧(φ (1,r)).2=Real.pi
      simpa only [hp] using F.axisEndpoints t ht
    tangent_nonzero:=fun s hs=>by
      change planeD 0 φ (s,r)≠0
      simpa only [hd] using F.tangent_nonzero (s,t) ⟨hs,ht⟩
    unit:=fun s hs=>by
      change conformalAreaPair 1 b (φ (s,r)) (planeD 1 φ (s,r)) (planeD 1 φ (s,r))=1
      simpa only [hp,hd] using F.unit (s,t) ⟨hs,ht⟩
    orth:=fun s hs=>by
      change conformalAreaPair 1 b (φ (s,r)) (planeD 0 φ (s,r)) (planeD 1 φ (s,r))=0
      simpa only [hp,hd] using F.orth (s,t) ⟨hs,ht⟩
    acceleration:=fun s hs=>by
      have Q:=F.acceleration (s,t) ⟨hs,ht⟩
      change planeD 1 (planeD 1 (φ∘opticalTimeShift τ)) (s,t)=
        conformalAcceleration 1 b (ψ (s,t)) (planeD 1 ψ (s,t)) at Q
      rw [planeDD_opticalTimeShift,hsh,hp,hd] at Q
      exact Q
    leaf_length:=by
      have L:=length t ht
      change (∫s in (0:ℝ)..1,infiniteLapseFlowDensity σ U V Y ψ (s,t))=G.D at L
      change (∫s in (0:ℝ)..1,infiniteLapseFlowDensity σ U V Y φ (s,r))=G.D
      simpa only [density_shift,hsh] using L
    rigidity:=fun s hs=>by
      have Q:infiniteLapseFlowMean σ U V Y ψ (s,t)=0∧
          infiniteLapseFlowSecondFormSq σ U V Y ψ (s,t)=0∧
          infiniteLapseFlowTwistNormal U V Y ψ (s,t)=0∧infiniteLapseFlowAngular U V ψ (s,t)=0:=
        (rigid (s,t) ⟨hs,ht⟩).2
      rw [II_shift,twist_shift,angular_shift] at Q
      change infiniteLapseFlowMean σ U V Y (φ∘opticalTimeShift τ) (s,t)=0∧_ at Q
      rw [infiniteLapseFlowMean_opticalTimeShift] at Q
      change infiniteLapseFlowMean σ U V Y φ (s,r)=0∧
        infiniteLapseFlowSecondFormSq σ U V Y φ (s,r)=0∧infiniteLapseFlowTwistNormal U V Y φ (s,r)=0∧
        infiniteLapseFlowAngular U V φ (s,r)=0
      simpa only [hsh] using Q
    metric_positive:=fun s hs=>(coeff s hs).1
    lapse_positive:=pos
  },ActualTranslatedCylinderNativeMinimumFlow.AnchorAgreement.trans N anchor agr⟩

/-- The true represented normal family restarts at every finite
endpoint of a bounded product-time window, with its original
reference slice unchanged. -/
theorem ActualTranslatedCylinderNativeMinimumFlow.good_bounded_restart
    (N:ActualTranslatedCylinderNativeMinimumFlow H)
    {δ₀:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0):
    AnchoredWindowRestart (N.GoodSliceAt 0) N.productTimeCoordinate:=by
  intro I hI L hL hBound τ hτ _hnot
  obtain ⟨E⟩:=N.good_bounded_endpoint_leaf hΛ hJ hδ₀ hδπ hη ha0 hI hL hBound hτ
  exact N.good_endpoint_neighborhood hΛ hJ hδ₀ hδπ hη hηπ ha0 E

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
