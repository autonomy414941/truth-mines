/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualTranslatedNativeFlow
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeInfiniteOpticalProductBox
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeGeodesicPhaseBoxEndpoint
import Mathlib.Tactic

/-! Conditional finite spatial endpoint of the actual native minimum
flow. The whole admitted interval, true unit speed, separated lapse,
and bounded spatial coordinate remain explicit. No minimizing
continuation or global product is inferred here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Function Metric
open scoped Topology ContDiff Manifold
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

/-- The literal normal initial field of the actual native witness. -/
def ActualTranslatedCylinderNativeMinimumFlow.initialNormal (_N:ActualTranslatedCylinderNativeMinimumFlow H):
    ℝ→Plane:=
  opticalNormalVelocity 1 1 (translatedCylinderGlobalOpticalLog H.minimum.v) H.minimum.β

/-- The literal native exponential map, even when only a subinterval
of its time domain is being considered. -/
def ActualTranslatedCylinderNativeMinimumFlow.nativeMap (N:ActualTranslatedCylinderNativeMinimumFlow H):
    Plane→Plane:=
  geodesicNormalFamily N.D N.hreg H.minimum.β N.initialNormal

/-- Conditional actual compact-phase continuation at a bounded
spatial endpoint. The product on the entire specified native interval
is an explicit hypothesis, not a consequence of the local product. -/
theorem ActualTranslatedCylinderNativeMinimumFlow.finite_product_window
    (N:ActualTranslatedCylinderNativeMinimumFlow H)
    {δ₀:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)
    {I:Set ℝ}(Io:IsOpen I)(Ic:Convex ℝ I)(h0:(0:ℝ)∈I)
    (f χ:ℝ→ℝ){L:ℝ}(hL:0≤L)
    (htime:∀s∈Icc (0:ℝ) 1,
      I⊆geodesicTimeDomain N.D N.hreg (planeTangent (H.minimum.β s) (N.initialNormal s)))
    (himage:MapsTo N.nativeMap (Icc (0:ℝ) 1×ˢI) infiniteAreaStrip)
    (hprod:∀z∈Icc (0:ℝ) 1×ˢI,
      H.minimum.v 0 (microscopicEuclidean (N.nativeMap z))=
        H.minimum.v 0 (microscopicEuclidean (H.minimum.β z.1))*f z.2)
    (hunit:∀z∈Icc (0:ℝ) 1×ˢI,
      conformalAreaPair 1 (translatedCylinderOpticalLog H.minimum.v) (N.nativeMap z)
        (planeD 1 N.nativeMap z) (planeD 1 N.nativeMap z)=1)
    (hf:∀t∈I,0<f t)(hχ:∀t∈I,HasDerivAt χ (f t) t)(hχbound:∀t∈I,|χ t-χ 0|≤L):
    ∃B≥0,∃C>0,∃X≥0,∃m>0,∃P>0,
      let K:=Icc (-X) X×ˢIcc (0:ℝ) Real.pi
      IsCompact K∧
      (∀q∈K,m≤H.minimum.v 0 (microscopicEuclidean q)∧H.minimum.v 0 (microscopicEuclidean q)≤P)∧
      (∀z∈Icc (0:ℝ) 1×ˢI,N.nativeMap z∈K∧‖planeD 1 N.nativeMap z‖≤Real.exp B*P)∧
      ∀t∈I,m/C≤f t∧|t|≤C*L/m:=by
  let G:=H.minimum
  let v:=G.v
  let σ:=v 2∘microscopicEuclidean
  let U:=v 0∘microscopicEuclidean
  let α:=U∘G.β
  let φ:=N.nativeMap
  have hv:=G.member.1
  have hfloor:=G.member.2.1
  have pO(p:Plane)(hp:p∈infiniteAreaStrip):p∈translatedCylinderOrbitStrip η:=
    ⟨mem_univ _,⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
  have Us:ContDiffOn ℝ ∞ U (translatedCylinderOrbitStrip η):=
    (hv 0).comp microscopicEuclidean_smooth.contDiffOn (fun p hp=>hp.2)
  have Uc:ContinuousOn U infiniteAreaStrip:=Us.continuousOn.mono pO
  have Up(p:Plane)(hp:p∈infiniteAreaStrip):0<U p:=by
    have sub:({microscopicEuclidean p}:Set E₂)⊆translatedCylinderPrincipal:=singleton_subset_iff.mpr hp.2
    obtain ⟨m,hm,X⟩:=hfloor _ isCompact_singleton sub
    exact hm.trans_le (X _ (mem_singleton _)).1
  obtain ⟨B,hB,K,hK,M,hM,HB⟩:=fixedSpin_translatedLimit_uniform_regular_bounds (A:=A) hΛ hJ hδ₀ hδπ hη 0
  obtain ⟨_,_,Q,hQ⟩:=G.member
  have σlower(p:Plane)(hp:p∈infiniteAreaStrip):-B≤σ p:=
    (abs_le.mp ((HB Q.S Q.T Q.c Q.cosmological Q.spin Q.left_ceiling Q.right_ceiling
      Q.left_escape Q.right_escape v hQ _ hp.2).2.1)).1
  have βmaps:MapsTo G.β (Icc (0:ℝ) 1) infiniteAreaStrip:=
    fun _ hs=>⟨mem_univ _,(G.β_image hs).2⟩
  have αc:ContinuousOn α (Icc (0:ℝ) 1):=
    Uc.comp (fun s hs=>(G.β_smooth s hs).continuousAt.continuousWithinAt) βmaps
  obtain ⟨s₀,hs₀,hmax⟩:=isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) αc
  let C:=α s₀
  have Cpos:0<C:=Up _ (βmaps hs₀)
  have αbound(s:ℝ)(hs:s∈Icc 0 1):0<α s∧α s≤C:=⟨Up _ (βmaps hs),hmax hs⟩
  have hreg(z:Plane)(hz:z∈Icc (0:ℝ) 1×ˢI):ContDiffAt ℝ 1 φ z:=by
    have he(s:ℝ)(hs:s∈Icc (0:ℝ) 1):z.2∈geodesicTimeDomain N.D N.hreg
        (planeTangent (G.β s) (N.initialNormal s)):=htime s hs hz.2
    obtain ⟨W,e,Wo,Wsub,_,e0,_,smooth,_⟩:=
      smooth_geodesic_family_near_time N.D N.hreg N.U_open N.U_compact N.β_smooth N.normal_smooth z.2 he
    have hz':z∈W×ˢIoo (z.2-e) (z.2+e):=⟨Wsub hz.1,by constructor <;> linarith⟩
    exact (smooth.contDiffAt ((Wo.prod isOpen_Ioo).mem_nhds hz')).of_le (by simp)
  obtain ⟨X,hX,m,hm,P,hP,Kc,hUc,hbox,ht⟩:=
    infinite_optical_product_bounded_window Io Ic h0 Cpos hL σ U Uc Up σlower α f χ αbound hf hχ hχbound φ hreg himage hprod hunit
  exact ⟨B,hB,C,Cpos,X,hX,m,hm,P,hP,Kc,hUc,hbox,ht⟩

/-- A genuine native endpoint admission, with the entire interval
product and bounded spatial parameter still explicit. -/
theorem ActualTranslatedCylinderNativeMinimumFlow.finite_product_endpoint
    (N:ActualTranslatedCylinderNativeMinimumFlow H)
    {δ₀:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)
    {I:Set ℝ}(Io:IsOpen I)(Ic:Convex ℝ I)(h0:(0:ℝ)∈I)
    (f χ:ℝ→ℝ){L τb:ℝ}(hL:0≤L)(hcl:τb∈closure I)
    (htime:∀s∈Icc (0:ℝ) 1,
      I⊆geodesicTimeDomain N.D N.hreg (planeTangent (H.minimum.β s) (N.initialNormal s)))
    (himage:MapsTo N.nativeMap (Icc (0:ℝ) 1×ˢI) infiniteAreaStrip)
    (hprod:∀z∈Icc (0:ℝ) 1×ˢI,
      H.minimum.v 0 (microscopicEuclidean (N.nativeMap z))=
        H.minimum.v 0 (microscopicEuclidean (H.minimum.β z.1))*f z.2)
    (hunit:∀z∈Icc (0:ℝ) 1×ˢI,
      conformalAreaPair 1 (translatedCylinderOpticalLog H.minimum.v) (N.nativeMap z)
        (planeD 1 N.nativeMap z) (planeD 1 N.nativeMap z)=1)
    (hf:∀t∈I,0<f t)(hχ:∀t∈I,HasDerivAt χ (f t) t)(hχbound:∀t∈I,|χ t-χ 0|≤L):
    NativeGeodesicFamilyAtTime N.D N.hreg H.minimum.β N.initialNormal N.Udom τb:=by
  obtain ⟨B,_,C,_,X,_,m,_,P,hP,Kc,_,hbox,_⟩:=
    N.finite_product_window hΛ hJ hδ₀ hδπ hη Io Ic h0 f χ hL htime himage hprod hunit hf hχ hχbound
  exact smooth_geodesic_family_near_subset_endpoint_of_box N.D N.hreg N.U_open Io N.U_compact
    N.β_smooth N.normal_smooth hcl htime Kc (show 0≤Real.exp B*P by positivity) hbox

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
