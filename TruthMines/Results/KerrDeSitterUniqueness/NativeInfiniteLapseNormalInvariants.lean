/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseMinimumRigidity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeMetric
import Mathlib.Tactic

/-! Normal invariants of the genuine rigid infinite-strip family.
The angular principal curvature and physical normal twist imply
actual zero derivatives of the axial radius and the normalized
twist. The native normal-family metric pair then gives the unchanged
tangential metric and the lapse-squared normal coefficient. No
separation of the lapse or continuation of the family is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

local notation "Plane" => OrbitPlane
local notation "Ω" => (Set.prod (univ:Set ℝ) (Ioo 0 Real.pi))

section Family
variable {σ U V Y:E₂→ℝ}{β:ℝ→Plane}{φ:Plane→Plane}{δ:ℝ}
variable (family:InfiniteStripOpticalFamily
  (fun p=>σ (microscopicEuclidean p)-Real.log (U (microscopicEuclidean p))) β φ δ)
local notation "AF" => (infiniteLapseComparisonFields σ U V Y)
local notation "ell" => (infiniteLapseFlowDensity σ U V Y φ)
local notation "H" => (infiniteLapseFlowMean σ U V Y φ)
local notation "II" => (infiniteLapseFlowSecondFormSq σ U V Y φ)
local notation "Bn" => (infiniteLapseFlowTwistNormal U V Y φ)
local notation "ang" => (infiniteLapseFlowAngular U V φ)
local notation "J" => (Ioo (-δ) δ)
local notation "P" => (Set.prod (Ioo (0:ℝ) 1) J)
local notation "u" => (fun z:Plane=>U (microscopicEuclidean (φ z)))
local notation "v" => (fun z:Plane=>V (microscopicEuclidean (φ z)))
local notation "y" => (fun z:Plane=>Y (microscopicEuclidean (φ z)))
local notation "GM" => (fun (z:Plane)(i j:OrbitSlot)=>
  conformalAreaPair 1 (σ∘microscopicEuclidean) (φ z) (planeD i φ z) (planeD j φ z))

include family

/-- The actual axial and twist fields have zero ordinary time
derivative in the rigid normal family. The division in their physical
normal components is used only at a true positive interior radius. -/
theorem infiniteLapseFlow_normal_invariants {z:Plane}(hz:z∈P)
    (up:0<u z)(vp:0<v z)
    (hV:DifferentiableAt ℝ (V∘microscopicEuclidean) (φ z))
    (hY:DifferentiableAt ℝ (Y∘microscopicEuclidean) (φ z))
    (hA:ang z=0)(hB:Bn z=0):
    HasDerivAt (fun t=>v (z.1,t)) 0 z.2∧
      HasDerivAt (fun t=>y (z.1,t)) 0 z.2:=by
  have dφ:=planeD_time_section ((family.regular (z.1,z.2) ⟨Ioo_subset_Icc_self hz.1,hz.2⟩).differentiableAt (by norm_num))
  have df(f:Plane→ℝ)(hf:DifferentiableAt ℝ f (φ z)):
      HasDerivAt (fun t=>f (φ (z.1,t)))
        (u z*∑i:OrbitSlot,infiniteLapseFlowNormal U φ z i*orbitD i f (φ z)) z.2:=by
    have d:=hf.hasFDerivAt.comp_hasDerivAt z.2 dφ
    change HasDerivAt (fun t=>f (φ (z.1,t)))
      (fderiv ℝ f (φ z) (planeD 1 φ z)) z.2 at d
    have e:planeD 1 φ z=(planeD 1 φ z).1•planarBasis 0+(planeD 1 φ z).2•planarBasis 1:=by
      ext <;> simp [planarBasis]
    have L:fderiv ℝ f (φ z) (planeD 1 φ z)=
        u z*∑i:OrbitSlot,infiniteLapseFlowNormal U φ z i*orbitD i f (φ z):=by
      calc
        _=(planeD 1 φ z).1*orbitD 0 f (φ z)+(planeD 1 φ z).2*orbitD 1 f (φ z):=by
          conv_lhs=>rw [e,map_add,map_smul,map_smul]
          rfl
        _=_:=by
          rw [Fin.sum_univ_two]
          norm_num [infiniteLapseFlowNormal]
          field_simp [up.ne']
    rw [L] at d
    exact d
  have vD:=df (V∘microscopicEuclidean) hV
  have yD:=df (Y∘microscopicEuclidean) hY
  have hv:∑i:OrbitSlot,infiniteLapseFlowNormal U φ z i*
      orbitD i (V∘microscopicEuclidean) (φ z)=0:=
    (div_eq_zero_iff.mp hA).resolve_right vp.ne'
  have hy:∑i:OrbitSlot,infiniteLapseFlowNormal U φ z i*
      orbitD i (Y∘microscopicEuclidean) (φ z)=0:=by
    unfold infiniteLapseFlowTwistNormal at hB
    simp only [Fin.sum_univ_two] at hB ⊢
    field_simp [vp.ne'] at hB
    linarith only [hB]
  rw [hv,mul_zero] at vD
  rw [hy,mul_zero] at yD
  exact ⟨vD,yD⟩

/-- The actual horizontal physical metric of the family is orthogonal,
with normal coefficient exactly the lapse squared. -/
theorem infiniteLapseFlow_metric_orth {z:Plane}(hz:z∈P)(up:0<u z):
    GM z 0 1=0∧GM z 1 0=0∧GM z 1 1=(u z)^2:=by
  have h:=family.unit z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have o:=family.orth z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have E:Real.exp (2*(σ (microscopicEuclidean (φ z))-Real.log (u z)))=
      Real.exp (2*σ (microscopicEuclidean (φ z)))/(u z)^2:=by
    rw [show 2*(σ (microscopicEuclidean (φ z))-Real.log (u z))=
      2*σ (microscopicEuclidean (φ z))-2*Real.log (u z) by ring,
      Real.exp_sub,show 2*Real.log (u z)=(2:ℕ)*Real.log (u z) by norm_num,
      Real.exp_nat_mul,Real.exp_log up]
  simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply,E] at h o
  simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply,Function.comp_apply]
  constructor
  · field_simp [up.ne'] at o
    linear_combination o
  constructor
  · field_simp [up.ne'] at o
    linear_combination o
  · field_simp [up.ne'] at h
    linear_combination h

/-- The actual tangential coefficient is positive and its product by
the actual squared axial radius is the squared area density. -/
theorem infiniteLapseFlow_metric_ss {z:Plane}(hz:z∈P)(vp:0<v z):
    0<GM z 0 0∧ell z^2=(v z)^2*GM z 0 0:=by
  refine ⟨conformalAreaPair_positive one_ne_zero (σ∘microscopicEuclidean) (φ z) _
    (family.tangent_nonzero z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩),?_⟩
  unfold infiniteLapseFlowDensity
  rw [areaSpeed_sq 1 AF (show 0<(AF).axial (φ z) from vp)]
  rw [metric_pair_comparison]
  simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply,Function.comp_apply]
  change Real.exp (2*(σ (microscopicEuclidean (φ z))+Real.log (v z)))*_ = _
  rw [show 2*(σ (microscopicEuclidean (φ z))+Real.log (v z))=
    2*σ (microscopicEuclidean (φ z))+2*Real.log (v z) by ring,
    Real.exp_add,show 2*Real.log (v z)=(2:ℕ)*Real.log (v z) by norm_num,
    Real.exp_nat_mul,Real.exp_log vp]
  ring

/-- Given the verified pointwise minimum-rigidity identities of the
same normal family, its true tangential metric, radius and twist
are unchanged along the normal time. This does not separate the
normal lapse coefficient or assert a coordinate inverse. -/
theorem infiniteLapseFlow_metric_invariants_of_rigidity
    (up:∀z∈P,0<u z)(vp:∀z∈P,0<v z)
    (hV:∀z∈P,DifferentiableAt ℝ (V∘microscopicEuclidean) (φ z))
    (hY:∀z∈P,DifferentiableAt ℝ (Y∘microscopicEuclidean) (φ z))
    (rig:∀z∈P,ell z=ell (z.1,0)∧H z=0∧II z=0∧Bn z=0∧ang z=0)
    {z:Plane}(hz:z∈P):
    GM z 0 0=GM (z.1,0) 0 0∧v z=v (z.1,0)∧y z=y (z.1,0)∧
      0<GM z 0 0∧GM z 0 1=0∧GM z 1 0=0∧GM z 1 1=(u z)^2:=by
  have up'(q:Plane)(hq:q∈P):0<u q:=up q hq
  have N(q:Plane)(hq:q∈P):=
    infiniteLapseFlow_normal_invariants family hq (up' q hq) (vp q hq)
      (hV q hq) (hY q hq) (rig q hq).2.2.2.2 (rig q hq).2.2.2.1
  have vEq:v z=v (z.1,0):=
    RawCircular.tube_const_time (f:=v) family.time_pos (fun q hq=>(N q hq).1) hz
  have yEq:y z=y (z.1,0):=
    RawCircular.tube_const_time (f:=y) family.time_pos (fun q hq=>(N q hq).2) hz
  have h0:(0:ℝ)∈J:=⟨neg_lt_zero.mpr family.time_pos,family.time_pos⟩
  have s0:(z.1,0)∈P:=⟨hz.1,h0⟩
  have E:ell z=ell (z.1,0):=(rig z hz).1
  have C:ell z^2=v z^2*GM z 0 0:=(infiniteLapseFlow_metric_ss (Y:=Y) family hz (vp z hz)).2
  have C0:ell (z.1,0)^2=v (z.1,0)^2*GM (z.1,0) 0 0:=
    (infiniteLapseFlow_metric_ss (Y:=Y) family s0 (vp _ s0)).2
  rw [E,C0,←vEq] at C
  have G0:GM z 0 0=GM (z.1,0) 0 0:=
    (mul_left_cancel₀ (pow_ne_zero 2 (vp z hz).ne') C).symm
  exact ⟨G0,vEq,yEq,(infiniteLapseFlow_metric_ss (Y:=Y) family hz (vp z hz)).1,
    infiniteLapseFlow_metric_orth family hz (up' z hz)⟩

/-- The same actual minimum hypotheses and pointwise physical rates
supply the normal invariants of the genuine local metric pullback.
The normal coefficient remains the actual lapse squared, with no
factorization or global continuation conclusion. -/
theorem infiniteLapseFlow_metric_rigid {c D:ℝ}(hc:0<c)(hD:0<D)
    (hF:ContinuousOn (completionDensity AF) infiniteAreaStrip)
    (haxis:∀z∈infiniteAreaStrip,z.2=0∨z.2=Real.pi→(AF).axial z=0)
    (hlo:∀z∈infiniteAreaStrip,c*Real.sin z.2≤completionDensity AF z)
    (hk:ContDiffOn ℝ ∞ (AF).k Ω)
    (up:∀z∈P,0<u z)(vp:∀z∈P,0<v z)
    (rates:∀z∈P,InfiniteLapseFlowRates σ U V Y φ z)
    (γ:ℝ→Plane)(hγ:MapsTo γ (Ioo 0 D) Ω)
    (isom:∀s∈Ioo 0 D,∀t∈Ioo 0 D,
      finiteAreaDistance 1 AF infiniteAreaStrip (γ s) (γ t)=|s-t|)
    (rep:∀s∈Ioo 0 1,β s=γ ((Real.sqrt D*Real.sin ((Real.pi/2)*s))^2))
    (hβlen:(∫s in (0:ℝ)..1,areaSpeed 1 AF (β s) (deriv β s))=D)
    (hmin:D≤finiteAreaDistance 1 AF infiniteAreaStrip (0,0) (0,Real.pi))
    (hV:∀z∈P,DifferentiableAt ℝ (V∘microscopicEuclidean) (φ z))
    (hY:∀z∈P,DifferentiableAt ℝ (Y∘microscopicEuclidean) (φ z)):
    (∀t∈J,(∫s in (0:ℝ)..1,ell (s,t))=D)∧
      ∀z∈P,GM z 0 0=GM (z.1,0) 0 0∧v z=v (z.1,0)∧y z=y (z.1,0)∧
        0<GM z 0 0∧GM z 0 1=0∧GM z 1 0=0∧GM z 1 1=(u z)^2:=by
  obtain ⟨area,rig⟩:=infiniteLapseFlow_minimum_rigidity family hc hD hF haxis hlo hk
    up vp rates γ hγ isom rep hβlen hmin
  exact ⟨area,fun z hz=>infiniteLapseFlow_metric_invariants_of_rigidity family
    up vp hV hY rig hz⟩

end Family
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
