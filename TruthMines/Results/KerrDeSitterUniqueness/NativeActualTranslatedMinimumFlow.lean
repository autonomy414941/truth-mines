/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualTranslatedMinimumMeridian
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseMinimumRigidity
import Mathlib.Tactic

/-! Local optical normal flow of the same actual minimizing meridian
and its genuine minimum rigidity. Global continuation and splitting
remain separate. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual local normal family of the represented minimizer,
with the exact rate equations and zero-expansion conclusion. -/
structure ActualTranslatedCylinderLocalMinimumFlow {η Λ J a0 A:ℝ}
    (G:ActualTranslatedCylinderMinimumMeridian η Λ J a0 A) where
  δ:ℝ
  φ:OrbitPlane→OrbitPlane
  family:InfiniteStripOpticalFamily (translatedCylinderOpticalLog G.v) G.β φ δ
  signed_image:MapsTo φ (Icc 0 1×ˢIoo (-δ) δ) (translatedCylinderOrbitStrip η)
  initial_velocity:∀s∈Icc 0 1,
    planeD 1 φ (s,0)=opticalNormalVelocity 1 1 (translatedCylinderOpticalLog G.v) G.β s
  rates:∀z∈Ioo 0 1×ˢIoo (-δ) δ,
    InfiniteLapseFlowRates (G.v 2) (G.v 0) (translatedCylinderAxial G.v)
      (translatedCylinderTwist J G.v) φ z
  leaf_length:∀t∈Ioo (-δ) δ,
    (∫s in (0:ℝ)..1,infiniteLapseFlowDensity (G.v 2) (G.v 0) (translatedCylinderAxial G.v)
      (translatedCylinderTwist J G.v) φ (s,t))=G.D
  rigidity:∀z∈Ioo 0 1×ˢIoo (-δ) δ,
    infiniteLapseFlowDensity (G.v 2) (G.v 0) (translatedCylinderAxial G.v) (translatedCylinderTwist J G.v) φ z=
      infiniteLapseFlowDensity (G.v 2) (G.v 0) (translatedCylinderAxial G.v) (translatedCylinderTwist J G.v) φ (z.1,0)∧
    infiniteLapseFlowMean (G.v 2) (G.v 0) (translatedCylinderAxial G.v) (translatedCylinderTwist J G.v) φ z=0∧
    infiniteLapseFlowSecondFormSq (G.v 2) (G.v 0) (translatedCylinderAxial G.v) (translatedCylinderTwist J G.v) φ z=0∧
    infiniteLapseFlowTwistNormal (G.v 0) (translatedCylinderAxial G.v) (translatedCylinderTwist J G.v) φ z=0∧
    infiniteLapseFlowAngular (G.v 0) (translatedCylinderAxial G.v) φ z=0

/-- The same true initial minimum comparison for a prescribed actual
optical normal family. In particular, a native exponential witness
can be retained without identifying it with an earlier existential map. -/
theorem ActualTranslatedCylinderMinimumMeridian.local_minimum_flow_of_family
    {η Λ J a0 A δ₀:ℝ}
    (G:ActualTranslatedCylinderMinimumMeridian η Λ J a0 A)
    (hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    {δ:ℝ}{φ:OrbitPlane→OrbitPlane}
    (family:InfiniteStripOpticalFamily (translatedCylinderOpticalLog G.v) G.β φ δ)
    (image:MapsTo φ (Icc 0 1×ˢIoo (-δ) δ) (translatedCylinderOrbitStrip η))
    (initial:∀s∈Icc 0 1,planeD 1 φ (s,0)=opticalNormalVelocity 1 1 (translatedCylinderOpticalLog G.v) G.β s):
    ∃L:ActualTranslatedCylinderLocalMinimumFlow G,L.φ=φ∧L.δ=δ:=by
  let v:=G.v
  let O:=nativeCornerStrip (-η) (Real.pi+η)
  let F:=translatedCylinderComparisonFields J v
  have hv:=G.member.1
  have hf:=G.member.2.1
  obtain ⟨_,hr,_⟩:=actualTranslatedCylinderLimitFamily_boundary hΛ hJ hδ₀ hδπ hη hηπ ha0 G.member
  obtain ⟨_,_,_,_,_,hk⟩:=translatedCylinder_geometry_regular (J:=J) hη hηπ hv hf hr
  have Oo:IsOpen O:=nativeCornerStrip_open _ _
  have coordSmooth:ContDiff ℝ ∞ (fun z:E₂=>z 1):=(EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff
  have sineSmooth:ContDiff ℝ ∞ (fun z:E₂=>Real.sin (z 1)):=coordSmooth.sin
  have Vs:ContDiffOn ℝ ∞ (translatedCylinderAxial v) O:=
    (hv 1).mul sineSmooth.contDiffOn
  have ref:ContDiff ℝ ∞ (referenceTwist J∘euclideanPlane):=(referenceTwist_smooth J).comp euclideanPlane.contDiff
  have Ys:ContDiffOn ℝ ∞ (translatedCylinderTwist J v) O:=
    ref.contDiffOn.add ((sineSmooth.pow 4).contDiffOn.mul (hv 3))
  have substatic:=(actualTranslatedCylinderLimitFamily_equations hη ha0 G.member).2.1
  let P:=Ioo (0:ℝ) 1×ˢIoo (-δ) δ
  have hp(z:OrbitPlane)(hz:z∈P):microscopicEuclidean (φ z)∈nativeCornerStrip 0 Real.pi:=
    (family.interiorImage hz).2
  have hpO(z:OrbitPlane)(hz:z∈P):microscopicEuclidean (φ z)∈O:=
    (image ⟨Ioo_subset_Icc_self hz.1,hz.2⟩).2
  have pos(z:OrbitPlane)(hz:z∈P):
      0<v 0 (microscopicEuclidean (φ z))∧0<translatedCylinderAxial v (microscopicEuclidean (φ z)):=by
    have q:=hp z hz
    have hk:({microscopicEuclidean (φ z)}:Set E₂)⊆translatedCylinderPrincipal:=
      singleton_subset_iff.mpr (Ioo_subset_Icc_self q)
    obtain ⟨m,hm,H⟩:=hf _ isCompact_singleton hk
    have h:=H _ (mem_singleton _)
    exact ⟨hm.trans_le h.1,mul_pos (hm.trans_le h.2) (Real.sin_pos_of_pos_of_lt_pi q.1 q.2)⟩
  have rates(z:OrbitPlane)(hz:z∈P):InfiniteLapseFlowRates (v 2) (v 0) (translatedCylinderAxial v)
      (translatedCylinderTwist J v) φ z:=
    infiniteLapseFlow_rates_of_family Oo (hv 2) (hv 0) Vs Ys family hz (hpO z hz)
      (pos z hz).1 (pos z hz).2 (substatic _ (hp z hz))
  obtain ⟨As,_,_,_,_,factor⟩:=translatedCylinder_globalAreaFactor (J:=J) hη hηπ hv hf hr
  have hF:ContinuousOn (completionDensity F) infiniteAreaStrip:=by
    apply (((Real.contDiff_sin.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : OrbitPlane→ℝ))).mul As).continuous.continuousOn).congr
    exact factor
  have haxis(p:OrbitPlane)(_hp:p∈infiniteAreaStrip)(h:p.2=0∨p.2=Real.pi):F.axial p=0:=by
    change v 1 (microscopicEuclidean p)*Real.sin p.2=0
    rcases h with h|h
    · rw [h,Real.sin_zero,mul_zero]
    · rw [h,Real.sin_pi,mul_zero]
  obtain ⟨length,rigid⟩:=infiniteLapseFlow_minimum_rigidity family G.c_pos G.D_pos hF haxis
    (fun p hp=>(G.density_bounds p hp).1) hk (fun z hz=>(pos z hz).1) (fun z hz=>(pos z hz).2)
    rates G.γ G.γ_principal G.γ_isometric G.β_reparam G.β_length G.D_distance.ge
  exact ⟨{
    δ:=δ,φ:=φ,family:=family,signed_image:=image,initial_velocity:=initial,
    rates:=rates,leaf_length:=length,rigidity:=rigid},rfl,rfl⟩


theorem ActualTranslatedCylinderMinimumMeridian.exists_local_minimum_flow
    {η Λ J a0 A δ₀:ℝ}
    (G:ActualTranslatedCylinderMinimumMeridian η Λ J a0 A)
    (hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0):
    Nonempty (ActualTranslatedCylinderLocalMinimumFlow G):=by
  let b:=translatedCylinderOpticalLog G.v
  let O₀:=translatedCylinderOrbitStrip η
  obtain ⟨_,hr,_⟩:=actualTranslatedCylinderLimitFamily_boundary hΛ hJ hδ₀ hδπ hη hηπ ha0 G.member
  obtain ⟨_,_,_,bs,be,_⟩:=translatedCylinder_geometry_regular (J:=J) hη hηπ G.member.1 G.member.2.1 hr
  have O₀o:IsOpen O₀:=isOpen_univ.prod isOpen_Ioo
  have hβO:MapsTo G.β (Icc 0 1) O₀:=by
    intro t ht
    have hp:=(G.β_image ht).2
    exact ⟨mem_univ _,⟨by linarith [hp.1],by linarith [hp.2]⟩⟩
  have hβI:MapsTo G.β (Ioo 0 1) ((univ:Set ℝ)×ˢIoo 0 Real.pi):=
    fun _ ht=>⟨mem_univ _,(G.β_principal ht).2⟩
  have hβ0:(G.β 0).2=0:=by rw [G.β_zero]
  have hβ1:(G.β 1).2=Real.pi:=by rw [G.β_one]
  obtain ⟨δ,φ,family,image,initial⟩:=
    exists_infiniteStrip_optical_family (b:=b) (sign:=1) O₀o bs be (by norm_num)
      G.β_smooth G.β_regular hβO hβI hβ0 hβ1 G.β_dx0 G.β_dy0 G.β_dx1 G.β_dy1
  obtain ⟨L,_,_⟩:=G.local_minimum_flow_of_family hΛ hJ hδ₀ hδπ hη hηπ ha0 family image initial
  exact ⟨L⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
