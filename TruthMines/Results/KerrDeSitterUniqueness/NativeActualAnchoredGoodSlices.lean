/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualClosedLocalProduct
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAnchoredProductTimeContinuation
import Mathlib.Tactic

/-! # Literal good slices of the original native minimum family

The same native connection, initial normal, and exponential map
are fixed throughout.  Separate the actual geometric slice data
from its coefficient agreement with a reference slice.  The latter
composes by positive cancellation of the reference lapse. Only
the original local interval is established here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Bundle Set Filter Function
open scoped ContDiff Topology Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable {η Λ J a0 A:ℝ}{H:ActualTranslatedCylinderOpenMinimumMeridian η Λ J a0 A}
variable (N:ActualTranslatedCylinderNativeMinimumFlow H)
local notation "n" => (opticalNormalVelocity 1 1 (translatedCylinderGlobalOpticalLog H.minimum.v) H.minimum.β)
local notation "φ" => (geodesicNormalFamily N.D N.hreg H.minimum.β n)
local notation "σ" => (H.minimum.v 2)
local notation "U" => (H.minimum.v 0)
local notation "V" => (translatedCylinderAxial H.minimum.v)
local notation "Y" => (translatedCylinderTwist J H.minimum.v)
local notation "b" => (translatedCylinderOpticalLog H.minimum.v)
local notation "g₀" => (infiniteTubeMetric (σ∘microscopicEuclidean) φ)
local notation "u₀" => (infiniteTubeLapse U φ)
local notation "ell" => (infiniteLapseFlowDensity σ U V Y φ)

/-- The geometry at one affine time, with no continuation assumed
outside that actual admitted slice. The regularity is joint in
the two native parameters, including at both polar parameters. -/
structure ActualTranslatedCylinderNativeMinimumFlow.GoodNativeSlice (t:ℝ):Prop where
  native_domain:∀s∈Icc (0:ℝ) 1,(s,t)∈geodesicFamilyDomain N.D N.hreg H.minimum.β n
  native_radial:∀s∈Icc (0:ℝ) 1,
    t∈geodesicTimeDomain N.D N.hreg (planeTangent (H.minimum.β s) (n s))∧
      φ (s,t)=maximalGeodesic N.D N.hreg (planeTangent (H.minimum.β s) (n s)) t
  regular:∀s∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ φ (s,t)
  closed_image:∀s∈Icc (0:ℝ) 1,φ (s,t)∈infiniteAreaStrip
  signed_image:∀s∈Icc (0:ℝ) 1,φ (s,t)∈translatedCylinderOrbitStrip η
  principal_image:∀s∈Ioo (0:ℝ) 1,φ (s,t)∈((univ:Set ℝ)×ˢIoo 0 Real.pi)
  axis_endpoints:(φ (0,t)).2=0∧(φ (1,t)).2=Real.pi
  tangent_nonzero:∀s∈Icc (0:ℝ) 1,planeD 0 φ (s,t)≠0
  unit:∀s∈Icc (0:ℝ) 1,
    conformalAreaPair 1 b (φ (s,t)) (planeD 1 φ (s,t)) (planeD 1 φ (s,t))=1
  orth:∀s∈Icc (0:ℝ) 1,
    conformalAreaPair 1 b (φ (s,t)) (planeD 0 φ (s,t)) (planeD 1 φ (s,t))=0
  acceleration:∀s∈Icc (0:ℝ) 1,
    planeD 1 (planeD 1 φ) (s,t)=conformalAcceleration 1 b (φ (s,t)) (planeD 1 φ (s,t))
  leaf_length:(∫s in (0:ℝ)..1,ell (s,t))=H.minimum.D
  rigidity:∀s∈Ioo (0:ℝ) 1,
    infiniteLapseFlowMean σ U V Y φ (s,t)=0∧
    infiniteLapseFlowSecondFormSq σ U V Y φ (s,t)=0∧
    infiniteLapseFlowTwistNormal U V Y φ (s,t)=0∧infiniteLapseFlowAngular U V φ (s,t)=0
  metric_positive:∀s∈Icc (0:ℝ) 1,0 < g₀ (s,t) 0 0
  lapse_positive:∀s∈Icc (0:ℝ) 1,0 < u₀ (s,t)

/-- The actual closed-slice coefficients relative to one fixed
reference time. The lapse denominator uses the midpoint meridian,
not a separate normalization chosen anew at every point. -/
structure ActualTranslatedCylinderNativeMinimumFlow.AnchorAgreement (a t:ℝ):Prop where
  anchor_ref_positive:0 < u₀ ((1/2:ℝ),a)
  time_ref_positive:0 < u₀ ((1/2:ℝ),t)
  metric:∀s∈Icc (0:ℝ) 1,g₀ (s,t) 0 0=g₀ (s,a) 0 0
  axial:∀s∈Icc (0:ℝ) 1,V (microscopicEuclidean (φ (s,t)))=V (microscopicEuclidean (φ (s,a)))
  twist:∀s∈Icc (0:ℝ) 1,Y (microscopicEuclidean (φ (s,t)))=Y (microscopicEuclidean (φ (s,a)))
  density:∀s∈Icc (0:ℝ) 1,ell (s,t)=ell (s,a)
  lapse:∀s∈Icc (0:ℝ) 1,u₀ (s,t)=u₀ (s,a)*(u₀ ((1/2:ℝ),t)/u₀ ((1/2:ℝ),a))

structure ActualTranslatedCylinderNativeMinimumFlow.GoodSliceAt (a t:ℝ):Prop where
  slice: N.GoodNativeSlice t
  anchor: N.AnchorAgreement a t

/-- Exact composition of the two actual reference agreements.
Only positivity of their literal reference lapse is used for
cancellation, and the native map is unchanged. -/
theorem ActualTranslatedCylinderNativeMinimumFlow.AnchorAgreement.trans {a c t:ℝ}
    (h₁:N.AnchorAgreement a c)(h₂:N.AnchorAgreement c t):
    N.AnchorAgreement a t:=by
  refine ⟨h₁.anchor_ref_positive,h₂.time_ref_positive,
    fun s hs=>(h₂.metric s hs).trans (h₁.metric s hs),
    fun s hs=>(h₂.axial s hs).trans (h₁.axial s hs),
    fun s hs=>(h₂.twist s hs).trans (h₁.twist s hs),
    fun s hs=>(h₂.density s hs).trans (h₁.density s hs),?_⟩
  intro s hs
  rw [h₂.lapse s hs,h₁.lapse s hs]
  let ua:=u₀ ((1/2:ℝ),a)
  let uc:=u₀ ((1/2:ℝ),c)
  let ut:=u₀ ((1/2:ℝ),t)
  let us:=u₀ (s,a)
  have ha:ua≠0:=h₁.anchor_ref_positive.ne'
  have hc:uc≠0:=h₂.anchor_ref_positive.ne'
  change (us*(uc/ua))*(ut/uc)=us*(ut/ua)
  field_simp [ha,hc]

theorem ActualTranslatedCylinderNativeMinimumFlow.goodSlice_anchor_trans {a c t:ℝ}
    (h₁:N.GoodSliceAt a c)(h₂:N.GoodSliceAt c t):
    N.GoodSliceAt a t:=
  ⟨h₂.slice,ActualTranslatedCylinderNativeMinimumFlow.AnchorAgreement.trans N h₁.anchor h₂.anchor⟩

/-- The actual initial optical family supplies the literal good
slices on its originally verified symmetric interval, including
the closed polar coefficients. -/
theorem ActualTranslatedCylinderNativeMinimumFlow.goodSlice_initial
    (hη:0<η)(ha0:0≤a0){t:ℝ}(ht:t∈Ioo (-N.δ) N.δ):
    N.GoodSliceAt 0 t:=by
  have htL:t∈Ioo (-N.local_flow.δ) N.local_flow.δ:=by simpa only [N.same_time] using ht
  have F:InfiniteStripOpticalFamily b H.minimum.β φ N.δ:=by
    rw [←N.same_map,←N.same_time]
    exact N.local_flow.family
  have hzero:(0:ℝ)∈Ioo (-N.δ) N.δ:=⟨neg_lt_zero.mpr N.δ_pos,N.δ_pos⟩
  have hmid:(1/2:ℝ)∈Icc 0 1:=by norm_num
  have hpos(s q:ℝ)(hs:s∈Icc 0 1)(hq:q∈Ioo (-N.δ) N.δ):0 < u₀ (s,q):=by
    let p:=microscopicEuclidean (φ (s,q))
    have hp:p∈translatedCylinderPrincipal:=(F.closedImage ⟨hs,hq⟩).2
    obtain ⟨m,hm,hfloor⟩:=H.minimum.member.2.1 {p} isCompact_singleton (singleton_subset_iff.mpr hp)
    exact hm.trans_le (hfloor p (mem_singleton p)).1
  have hcoeff(s:ℝ)(hs:s∈Icc 0 1):
      0 < g₀ (s,t) 0 0∧g₀ (s,t) 0 0=g₀ (s,0) 0 0∧
      V (microscopicEuclidean (φ (s,t)))=V (microscopicEuclidean (φ (s,0)))∧
      Y (microscopicEuclidean (φ (s,t)))=Y (microscopicEuclidean (φ (s,0)))∧
      u₀ (s,t)=u₀ (s,0)*(u₀ ((1/2:ℝ),t)/u₀ ((1/2:ℝ),0))∧ell (s,t)=ell (s,0):=by
    have E:=N.local_flow.closed_product_coefficients hη ha0 htL hs
    dsimp only at E
    rw [N.same_map] at E
    exact E
  have hlength:(∫s in (0:ℝ)..1,ell (s,t))=H.minimum.D:=by
    have E:=N.local_flow.leaf_length t htL
    rw [N.same_map] at E
    exact E
  have hrig(s:ℝ)(hs:s∈Ioo 0 1):
      infiniteLapseFlowMean σ U V Y φ (s,t)=0∧
      infiniteLapseFlowSecondFormSq σ U V Y φ (s,t)=0∧
      infiniteLapseFlowTwistNormal U V Y φ (s,t)=0∧infiniteLapseFlowAngular U V φ (s,t)=0:=by
    have E:=N.local_flow.rigidity (s,t) ⟨hs,htL⟩
    rw [N.same_map] at E
    exact E.2
  have him(s:ℝ)(hs:s∈Icc 0 1):φ (s,t)∈translatedCylinderOrbitStrip η:=by
    have E:=N.local_flow.signed_image (show (s,t)∈Icc 0 1×ˢIoo (-N.local_flow.δ) N.local_flow.δ from ⟨hs,htL⟩)
    rw [N.same_map] at E
    exact E
  refine ⟨{
    native_domain:=fun s hs=>N.native_domain ⟨N.U_compact hs,ht⟩
    native_radial:=fun s hs=>N.native_radial (s,t) ⟨N.U_compact hs,ht⟩
    regular:=fun s hs=>N.native_smooth.contDiffAt ((N.U_open.prod isOpen_Ioo).mem_nhds ⟨N.U_compact hs,ht⟩)
    closed_image:=fun s hs=>F.closedImage ⟨hs,ht⟩
    signed_image:=him
    principal_image:=fun s hs=>F.interiorImage ⟨hs,ht⟩
    axis_endpoints:=F.axisEndpoints t ht
    tangent_nonzero:=fun s hs=>F.tangent_nonzero (s,t) ⟨hs,ht⟩
    unit:=fun s hs=>F.unit (s,t) ⟨hs,ht⟩
    orth:=fun s hs=>F.orth (s,t) ⟨hs,ht⟩
    acceleration:=fun s hs=>F.acceleration (s,t) ⟨hs,ht⟩
    leaf_length:=hlength
    rigidity:=hrig
    metric_positive:=fun s hs=>(hcoeff s hs).1
    lapse_positive:=fun s hs=>hpos s t hs ht
  },{
    anchor_ref_positive:=hpos _ 0 hmid hzero
    time_ref_positive:=hpos _ t hmid ht
    metric:=fun s hs=>(hcoeff s hs).2.1
    axial:=fun s hs=>(hcoeff s hs).2.2.1
    twist:=fun s hs=>(hcoeff s hs).2.2.2.1
    density:=fun s hs=>(hcoeff s hs).2.2.2.2.2
    lapse:=fun s hs=>(hcoeff s hs).2.2.2.2.1
  }⟩

theorem ActualTranslatedCylinderNativeMinimumFlow.initial_good_interval (hη:0<η)(ha0:0≤a0):
    AnchoredGoodInterval (N.GoodSliceAt 0) (Ioo (-N.δ) N.δ):=
  ⟨isOpen_Ioo,convex_Ioo _ _,⟨neg_lt_zero.mpr N.δ_pos,N.δ_pos⟩,
    fun _ ht=>N.goodSlice_initial hη ha0 ht⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
