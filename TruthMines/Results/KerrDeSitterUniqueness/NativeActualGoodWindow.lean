/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualFiniteProductEndpoint
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAnchoredGoodSlices
import Mathlib.Tactic

/-! The actual bounded-window consequences of a genuinely good
anchored time interval. The lapse factor and spatial coordinate
are the same fixed reference functions on every such interval.
No restart or endpoint-good assertion is assumed here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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
local notation "I₂" => 𝓘(ℝ,Plane)
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {η Λ J a0 A:ℝ}{H:ActualTranslatedCylinderOpenMinimumMeridian η Λ J a0 A}

def ActualTranslatedCylinderNativeMinimumFlow.productTimeFactor (N:ActualTranslatedCylinderNativeMinimumFlow H):
    ℝ→ℝ:=infiniteTubeTimeFactor (H.minimum.v 0) N.nativeMap

def ActualTranslatedCylinderNativeMinimumFlow.productTimeCoordinate (N:ActualTranslatedCylinderNativeMinimumFlow H):
    ℝ→ℝ:=infiniteTubeTimeCoordinate (H.minimum.v 0) N.nativeMap

/-- Actual smooth reference factor on the admitted good interval. -/
theorem ActualTranslatedCylinderNativeMinimumFlow.good_interval_factor_smooth
    (N:ActualTranslatedCylinderNativeMinimumFlow H)
    {I:Set ℝ}(hI:AnchoredGoodInterval (N.GoodSliceAt 0) I):
    ContDiffOn ℝ ∞ N.productTimeFactor I:=by
  let v:=H.minimum.v
  let φ:=N.nativeMap
  have mid:(1/2:ℝ)∈Icc 0 1:=by norm_num
  intro r hr
  have S:=(hI.good r hr).slice
  have hp:microscopicEuclidean (φ ((1/2:ℝ),r))∈nativeCornerStrip (-η) (Real.pi+η):=(S.signed_image (1/2) mid).2
  have φreg:ContDiffAt ℝ ∞ φ ((1/2:ℝ),r):=S.regular (1/2) mid
  have microreg:ContDiffAt ℝ ∞ microscopicEuclidean (φ ((1/2:ℝ),r)):=microscopicEuclidean_smooth.contDiffAt
  have mapreg:ContDiffAt ℝ ∞ (microscopicEuclidean∘φ) ((1/2:ℝ),r):=microreg.comp _ φreg
  have outer:ContDiffAt ℝ ∞ (v 0) (microscopicEuclidean (φ ((1/2:ℝ),r))):=
    (H.minimum.member.1 0).contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hp)
  have Ureg':ContDiffAt ℝ ∞ (v 0 ∘ (microscopicEuclidean∘φ)) ((1/2:ℝ),r):=
    ContDiffAt.comp (f:=microscopicEuclidean∘φ) (g:=v 0) ((1/2:ℝ),r) outer mapreg
  have Ureg:ContDiffAt ℝ ∞ (fun z:Plane=>v 0 (microscopicEuclidean (φ z))) ((1/2:ℝ),r):=Ureg'
  have C:ContDiffAt ℝ ∞ (fun t:ℝ=>v 0 (microscopicEuclidean (φ ((1/2:ℝ),t)))) r:=
    Ureg.comp r (contDiffAt_const.prodMk contDiffAt_id)
  exact (C.div_const _).contDiffWithinAt

/-- The actual reference factor has its true derivative of the
spatial integral throughout any genuinely good anchored interval. -/
theorem ActualTranslatedCylinderNativeMinimumFlow.good_interval_time_derivative
    (N:ActualTranslatedCylinderNativeMinimumFlow H)
    {I:Set ℝ}(hI:AnchoredGoodInterval (N.GoodSliceAt 0) I)
    {t:ℝ}(ht:t∈I):
    HasDerivAt N.productTimeCoordinate (N.productTimeFactor t) t∧0<N.productTimeFactor t:=by
  have C:ContinuousOn N.productTimeFactor I:=(N.good_interval_factor_smooth hI).continuousOn
  have sub:uIcc (0:ℝ) t⊆I:=hI.convex.ordConnected.uIcc_subset hI.anchor ht
  refine ⟨intervalIntegral.integral_hasDerivAt_right ((C.mono sub).intervalIntegrable)
    (C.stronglyMeasurableAtFilter hI.open_set t ht) (C.continuousAt (hI.open_set.mem_nhds ht)),?_⟩
  exact div_pos (hI.good t ht).anchor.time_ref_positive (hI.good t ht).anchor.anchor_ref_positive

theorem ActualTranslatedCylinderNativeMinimumFlow.good_interval_time_smooth
    (N:ActualTranslatedCylinderNativeMinimumFlow H)
    {I:Set ℝ}(hI:AnchoredGoodInterval (N.GoodSliceAt 0) I):
    ContDiffOn ℝ ∞ N.productTimeCoordinate I:=by
  rw [show (∞:ℕ∞ω)=∞+1 by simp,contDiffOn_succ_iff_deriv_of_isOpen hI.open_set]
  exact ⟨fun t ht=>(N.good_interval_time_derivative hI ht).1.differentiableAt.differentiableWithinAt,
    by simp,(N.good_interval_factor_smooth hI).congr (fun t ht=>(N.good_interval_time_derivative hI ht).1.deriv)⟩

/-- Feed exactly the good-interval data to the conditional true
product-window estimate. The original anchor is the actual initial
meridian. -/
theorem ActualTranslatedCylinderNativeMinimumFlow.good_interval_product_data
    (N:ActualTranslatedCylinderNativeMinimumFlow H){I:Set ℝ}
    (hI:AnchoredGoodInterval (N.GoodSliceAt 0) I):
    (∀s∈Icc (0:ℝ) 1,I⊆geodesicTimeDomain N.D N.hreg
      (planeTangent (H.minimum.β s) (N.initialNormal s)))∧
    MapsTo N.nativeMap (Icc (0:ℝ) 1×ˢI) infiniteAreaStrip∧
    (∀z∈Icc (0:ℝ) 1×ˢI,H.minimum.v 0 (microscopicEuclidean (N.nativeMap z))=
      H.minimum.v 0 (microscopicEuclidean (H.minimum.β z.1))*N.productTimeFactor z.2)∧
    (∀z∈Icc (0:ℝ) 1×ˢI,conformalAreaPair 1 (translatedCylinderOpticalLog H.minimum.v)
      (N.nativeMap z) (planeD 1 N.nativeMap z) (planeD 1 N.nativeMap z)=1):=by
  have ini(s:ℝ)(hs:s∈Icc 0 1):N.nativeMap (s,0)=H.minimum.β s:=by
    rw [show N.nativeMap=N.local_flow.φ from N.same_map.symm]
    exact (N.local_flow.family.initial s hs).1
  refine ⟨fun s hs t ht=>((hI.good t ht).slice.native_radial s hs).1,
    fun z hz=>(hI.good z.2 hz.2).slice.closed_image z.1 hz.1,?_,
    fun z hz=>(hI.good z.2 hz.2).slice.unit z.1 hz.1⟩
  intro z hz
  have E:=(hI.good z.2 hz.2).anchor.lapse z.1 hz.1
  change H.minimum.v 0 (microscopicEuclidean (N.nativeMap z))=
    H.minimum.v 0 (microscopicEuclidean (N.nativeMap (z.1,0)))*N.productTimeFactor z.2 at E
  rw [ini z.1 hz.1] at E
  exact E

theorem ActualTranslatedCylinderNativeMinimumFlow.good_bounded_window
    (N:ActualTranslatedCylinderNativeMinimumFlow H)
    {δ₀:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η):
    AnchoredBoundedWindow (N.GoodSliceAt 0) N.productTimeCoordinate:=by
  intro I hI L hL hBound
  obtain ⟨htime,himage,hprod,hunit⟩:=N.good_interval_product_data hI
  obtain ⟨B,_,C,_,X,_,m,_,P,_,_,_,_,hb⟩:=
    N.finite_product_window hΛ hJ hδ₀ hδπ hη hI.open_set hI.convex hI.anchor
      N.productTimeFactor N.productTimeCoordinate hL htime himage hprod hunit
      (fun t ht=>(N.good_interval_time_derivative hI ht).2)
      (fun t ht=>(N.good_interval_time_derivative hI ht).1) hBound
  exact ⟨⟨C*L/m,fun t ht=>(abs_le.mp (hb t ht).2).2⟩,
    ⟨-(C*L/m),fun t ht=>(abs_le.mp (hb t ht).2).1⟩⟩

theorem ActualTranslatedCylinderNativeMinimumFlow.good_bounded_endpoint
    (N:ActualTranslatedCylinderNativeMinimumFlow H)
    {δ₀:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)
    {I:Set ℝ}(hI:AnchoredGoodInterval (N.GoodSliceAt 0) I)
    {L τ:ℝ}(hL:0≤L)(hBound:∀t∈I,|N.productTimeCoordinate t-N.productTimeCoordinate 0|≤L)
    (hτ:τ∈closure I):
    NativeGeodesicFamilyAtTime N.D N.hreg H.minimum.β N.initialNormal N.Udom τ:=by
  obtain ⟨htime,himage,hprod,hunit⟩:=N.good_interval_product_data hI
  exact N.finite_product_endpoint hΛ hJ hδ₀ hδπ hη hI.open_set hI.convex hI.anchor
    N.productTimeFactor N.productTimeCoordinate hL hτ htime himage hprod hunit
      (fun t ht=>(N.good_interval_time_derivative hI ht).2)
      (fun t ht=>(N.good_interval_time_derivative hI ht).1) hBound

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
