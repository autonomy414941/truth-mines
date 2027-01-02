/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualGoodWindow
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseEndpointLeaf
import Mathlib.Tactic

/-! The actual nondegenerate limiting leaf of a good bounded spatial
window. The native endpoint is admitted by the preceding true
compact phase argument, and its original anchor values extend by
continuity. The shifted restart is not asserted here. -/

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

/-- The genuine native endpoint neighborhood and its nondegenerate
critical leaf of the original minimum length, with literal
invariants and positive anchor lapse retained. -/
structure ActualNativeWindowEndpoint (N:ActualTranslatedCylinderNativeMinimumFlow H)(τ:ℝ) where
  W:Set ℝ
  ε:ℝ
  open_set:IsOpen W
  compact_subset:Icc (0:ℝ) 1⊆W
  init_subset:W⊆N.Udom
  ε_pos:0<ε
  domain:W×ˢIoo (τ-ε) (τ+ε)⊆geodesicFamilyDomain N.D N.hreg H.minimum.β N.initialNormal
  smooth:ContDiffOn ℝ ∞ N.nativeMap (W×ˢIoo (τ-ε) (τ+ε))
  radial:∀z∈W×ˢIoo (τ-ε) (τ+ε),z.2∈geodesicTimeDomain N.D N.hreg
      (planeTangent (H.minimum.β z.1) (N.initialNormal z.1))∧
      N.nativeMap z=maximalGeodesic N.D N.hreg (planeTangent (H.minimum.β z.1) (N.initialNormal z.1)) z.2
  leaf:InfiniteLapseEndpointLeaf (H.minimum.v 2) (H.minimum.v 0)
    (translatedCylinderAxial H.minimum.v) (translatedCylinderTwist J H.minimum.v)
    N.nativeMap W τ H.minimum.D
  lapse_anchor:∀s∈Icc (0:ℝ) 1,
    H.minimum.v 0 (microscopicEuclidean (N.nativeMap (s,τ)))=
      H.minimum.v 0 (microscopicEuclidean (N.nativeMap (s,0)))*N.productTimeFactor τ
  anchor_ref_positive:0<H.minimum.v 0 (microscopicEuclidean (N.nativeMap (1/2,0)))
  time_ref_positive:0<H.minimum.v 0 (microscopicEuclidean (N.nativeMap (1/2,τ)))

theorem ActualTranslatedCylinderNativeMinimumFlow.good_bounded_endpoint_leaf
    (N:ActualTranslatedCylinderNativeMinimumFlow H)
    {δ₀:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)(ha0:0≤a0)
    {I:Set ℝ}(hI:AnchoredGoodInterval (N.GoodSliceAt 0) I)
    {L τ:ℝ}(hL:0≤L)(hBound:∀t∈I,|N.productTimeCoordinate t-N.productTimeCoordinate 0|≤L)
    (hτ:τ∈closure I):
    Nonempty (ActualNativeWindowEndpoint N τ):=by
  let G:=H.minimum
  let v:=G.v
  let φ:=N.nativeMap
  let σ:=v 2
  let U:=v 0
  let V:=translatedCylinderAxial v
  let Y:=translatedCylinderTwist J v
  let b:=translatedCylinderOpticalLog v
  let O:=translatedCylinderOrbitStrip η
  let T:=N.local_flow.tube_data hη ha0
  have seed:InfiniteStripOpticalFamily b G.β φ N.local_flow.δ:=by
    change InfiniteStripOpticalFamily (translatedCylinderOpticalLog H.minimum.v) H.minimum.β N.nativeMap N.local_flow.δ
    rw [show N.nativeMap=N.local_flow.φ from N.same_map.symm]
    exact N.local_flow.family
  obtain ⟨W,ε,Wo,Wsub,WJ,e0,dom,smooth,rad⟩:=
    N.good_bounded_endpoint hΛ hJ hδ₀ hδπ hη hI hL hBound hτ
  have Oo:IsOpen O:=isOpen_univ.prod isOpen_Ioo
  have Osub:infiniteAreaStrip⊆O:=fun p hp=>⟨mem_univ _,⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
  have signed_field {F:E₂→ℝ}(fs:ContDiffOn ℝ ∞ F (nativeCornerStrip (-η) (Real.pi+η))):
      ContDiffOn ℝ ∞ (F∘microscopicEuclidean) O:=
    fs.comp microscopicEuclidean_smooth.contDiffOn (fun p hp=>hp.2)
  have pos(p:Plane)(hp:p∈infiniteAreaStrip):
      0<v 0 (microscopicEuclidean p)∧0<v 1 (microscopicEuclidean p):=by
    have sub:({microscopicEuclidean p}:Set E₂)⊆translatedCylinderPrincipal:=singleton_subset_iff.mpr hp.2
    obtain ⟨m,hm,X⟩:=G.member.2.1 _ isCompact_singleton sub
    have B:=X _ (mem_singleton _)
    exact ⟨hm.trans_le B.1,hm.trans_le B.2⟩
  have upos:∀p∈infiniteAreaStrip,0<(U∘microscopicEuclidean) p:=fun p hp=>(pos p hp).1
  have vpos:∀p∈(univ:Set ℝ)×ˢIoo 0 Real.pi,0<(V∘microscopicEuclidean) p:=by
    intro p hp
    exact mul_pos (pos p ⟨mem_univ _,Ioo_subset_Icc_self hp.2⟩).2
      (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2)
  have vaxis:∀p∈infiniteAreaStrip,p.2=0∨p.2=Real.pi→(V∘microscopicEuclidean) p=0:=by
    intro p _ h
    change v 1 (microscopicEuclidean p)*Real.sin p.2=0
    rcases h with h|h
    · rw [h,Real.sin_zero,mul_zero]
    · rw [h,Real.sin_pi,mul_zero]
  have leaf:InfiniteLapseEndpointLeaf σ U V Y φ W τ G.D:=
    infiniteLapseFlow_endpoint_leaf seed hI.open_set hτ Wo Wsub e0 smooth Oo Osub
      (signed_field T.sigma_smooth) (signed_field T.lapse_smooth) (signed_field T.axial_smooth) (signed_field T.twist_smooth)
      upos vpos vaxis
      (fun z hz=>((hI.good z.2 hz.2).slice.regular z.1 hz.1).of_le (by simp))
      (fun z hz=>(hI.good z.2 hz.2).slice.closed_image z.1 hz.1)
      (fun t ht=>(hI.good t ht).slice.axis_endpoints)
      (fun z hz=>(hI.good z.2 hz.2).slice.unit z.1 hz.1)
      (fun z hz=>(hI.good z.2 hz.2).slice.orth z.1 hz.1)
      (fun z hz=>⟨(hI.good z.2 hz.2).anchor.metric z.1 (Ioo_subset_Icc_self hz.1),
        (hI.good z.2 hz.2).anchor.axial z.1 (Ioo_subset_Icc_self hz.1),
        (hI.good z.2 hz.2).anchor.twist z.1 (Ioo_subset_Icc_self hz.1),
        (hI.good z.2 hz.2).anchor.density z.1 (Ioo_subset_Icc_self hz.1),
        ((hI.good z.2 hz.2).slice.rigidity z.1 hz.1).1⟩)
      G.β_length
  have uc(s:ℝ)(hs:s∈Icc 0 1):
      ContinuousAt (fun t:ℝ=>U (microscopicEuclidean (φ (s,t)))) τ:=by
    have hs':(s,τ)∈W×ˢIoo (τ-ε) (τ+ε):=⟨Wsub hs,by constructor <;> linarith⟩
    have R:ContDiffAt ℝ ∞ φ (s,τ):=smooth.contDiffAt ((Wo.prod isOpen_Ioo).mem_nhds hs')
    have Uc:ContinuousAt ((U∘microscopicEuclidean)∘φ) (s,τ):=
      ContinuousAt.comp (f:=φ) (x:=(s,τ))
        ((signed_field T.lapse_smooth).contDiffAt (Oo.mem_nhds (Osub (leaf.closedImage hs)))).continuousAt R.continuousAt
    exact Uc.comp (f:=fun t:ℝ=>(s,t)) (x:=τ) (continuous_const.prodMk continuous_id).continuousAt
  have mid:(1/2:ℝ)∈Icc 0 1:=by norm_num
  have fc:ContinuousAt N.productTimeFactor τ:=(uc (1/2) mid).div_const _
  have ratio(s:ℝ)(hs:s∈Icc 0 1):
      v 0 (microscopicEuclidean (φ (s,τ)))=
        v 0 (microscopicEuclidean (φ (s,0)))*N.productTimeFactor τ:=by
    let :(𝓝[I] τ).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp hτ
    have E:(fun t:ℝ=>U (microscopicEuclidean (φ (s,t))))=ᶠ[𝓝[I] τ]
        (fun t:ℝ=>U (microscopicEuclidean (φ (s,0)))*N.productTimeFactor t):=
      (show ∀ᶠ t in 𝓝[I] τ,t∈I from self_mem_nhdsWithin).mono (fun _ ht=>(hI.good _ ht).anchor.lapse s hs)
    have F:Tendsto (fun t:ℝ=>U (microscopicEuclidean (φ (s,t)))) (𝓝[I] τ)
        (𝓝 (U (microscopicEuclidean (φ (s,τ))))):=(uc s hs).continuousWithinAt
    have Q:Tendsto (fun t:ℝ=>U (microscopicEuclidean (φ (s,0)))*N.productTimeFactor t) (𝓝[I] τ)
        (𝓝 (U (microscopicEuclidean (φ (s,0)))*N.productTimeFactor τ)):=(continuousAt_const.mul fc).continuousWithinAt
    exact tendsto_nhds_unique (F.congr' E) Q
  exact ⟨{
    W:=W,ε:=ε,open_set:=Wo,compact_subset:=Wsub,init_subset:=WJ,ε_pos:=e0,
    domain:=dom,smooth:=smooth,radial:=rad,leaf:=leaf,lapse_anchor:=ratio,
    anchor_ref_positive:=(hI.good 0 hI.anchor).anchor.anchor_ref_positive,
    time_ref_positive:=upos _ (leaf.closedImage mid)}⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
