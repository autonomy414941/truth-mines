/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseFlowRates
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripSmoothMeridian
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.InitialAreaExpansion
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalMeridianSeparation
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripLocalLSC
import Mathlib.Tactic

/-! Equality in the genuine infinite-strip lapse-normal comparison.
The actual smooth reparametrization of the minimizing curve is initially
critical pointwise. Every true connecting leaf competes in the same
collapsed intrinsic metric. Applying the verified pointwise physical
rates in both directions forces its ordinary density and area to be
constant and its second form and normal twist to vanish. No splitting,
invariance of the original metric, or continuation is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped Topology ContDiff Interval ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

local notation "Plane" => OrbitPlane
local notation "Ω" => (Set.prod (univ:Set ℝ) (Ioo 0 Real.pi))

private theorem infinite_axis_distance_zero {F:AreaMetric.Fields}{p q:Plane}
    (hp:p∈infiniteAreaStrip)(hq:q∈infiniteAreaStrip)(he:p.2=q.2)
    (ha:∀z∈infiniteAreaStrip,z.2=p.2→F.axial z=0):
    finiteAreaDistance 1 F infiniteAreaStrip p q=0:=by
  have cv:Convex ℝ infiniteAreaStrip:=convex_univ.prod (convex_Icc _ _)
  let A:=infiniteAreaStrip∩{z:Plane|z.2=p.2}
  have pp:p∈A:=⟨hp,rfl⟩
  have qq:q∈A:=⟨hq,he.symm⟩
  have V(z:Plane)(hz:z∈A):F.axial z=0:=ha z hz.1 hz.2
  have E:=axis_distanceTo_eq_point (μ:=1) (F:=F) cv rfl V p pp
  have E':=axis_distanceTo_eq_point (μ:=1) (F:=F) cv rfl V p qq
  rw [E,areaDistance_self hp] at E'
  change (areaDistance 1 F infiniteAreaStrip p q).toReal=0
  rw [←E',ENNReal.toReal_zero]

/-- All true connecting endpoints represent the same two collapsed
axes. Thus the global intrinsic lower bound is valid for each leaf
even when its two endpoints move. -/
theorem infiniteAreaStrip_connecting_endpoints_lower {F:AreaMetric.Fields}{D:ℝ}
    (hF:ContinuousOn (completionDensity F) infiniteAreaStrip)
    (haxis:∀z∈infiniteAreaStrip,z.2=0∨z.2=Real.pi→F.axial z=0)
    (hmin:D≤finiteAreaDistance 1 F infiniteAreaStrip (0,0) (0,Real.pi))
    {p q:Plane}(hp:p∈infiniteAreaStrip)(hq:q∈infiniteAreaStrip)
    (p0:p.2=0)(qπ:q.2=Real.pi):
    D≤finiteAreaDistance 1 F infiniteAreaStrip p q:=by
  have hn:((0,0):Plane)∈infiniteAreaStrip:=⟨mem_univ _,⟨le_rfl,Real.pi_pos.le⟩⟩
  have hs:((0,Real.pi):Plane)∈infiniteAreaStrip:=⟨mem_univ _,⟨Real.pi_pos.le,le_rfl⟩⟩
  have a:=infinite_axis_distance_zero (F:=F) hn hp p0.symm
    (fun z hz h=>haxis z hz (Or.inl h))
  have b:=infinite_axis_distance_zero (F:=F) hq hs qπ
    (fun z hz h=>haxis z hz (Or.inr (h.trans qπ)))
  have A:=infiniteAreaStrip_real_triangle hF hn hp hs
  have B:=infiniteAreaStrip_real_triangle hF hp hq hs
  rw [a,zero_add] at A
  rw [b,add_zero] at B
  exact hmin.trans (A.trans B)

section Family
variable {σ U V Y:E₂→ℝ}{β:ℝ→Plane}{φ:Plane→Plane}{δ:ℝ}
variable (family:InfiniteStripOpticalFamily
  (fun p=>σ (microscopicEuclidean p)-Real.log (U (microscopicEuclidean p))) β φ δ)
local notation "AF" => (infiniteLapseComparisonFields σ U V Y)
local notation "l" => (infiniteLapseFlowDensity σ U V Y φ)
local notation "R" => (infiniteLapseFlowExpansion σ U V Y φ)
local notation "H" => (infiniteLapseFlowMean σ U V Y φ)
local notation "II" => (infiniteLapseFlowSecondFormSq σ U V Y φ)
local notation "Bn" => (infiniteLapseFlowTwistNormal U V Y φ)
local notation "ang" => (infiniteLapseFlowAngular U V φ)
local notation "J" => (Ioo (-δ) δ)
local notation "P" => (Set.prod (Ioo (0:ℝ) 1) J)
local notation "u" => (fun z:Plane=>U (microscopicEuclidean (φ z)))

include family

private theorem infinite_density_continuousOn
    (hF:ContinuousOn (completionDensity AF) infiniteAreaStrip){t:ℝ}(ht:t∈J):
    ContinuousOn (fun s=>l (s,t)) (Icc 0 1):=by
  have reg(s:ℝ)(hs:s∈Icc (0:ℝ) 1):ContDiffAt ℝ 1 (fun r=>φ (r,t)) s:=
    ((family.regular (s,t) ⟨hs,ht⟩).of_le (by norm_num)).comp s
      (contDiffAt_id.prodMk contDiffAt_const)
  have C:=speed_continuous 1 AF hF reg
    (fun s hs=>family.closedImage (show (s,t)∈Icc 0 1×ˢJ from ⟨hs,ht⟩))
  apply C.congr
  intro s hs
  unfold infiniteLapseFlowDensity
  dsimp only
  rw [(planeD_space_section ((family.regular (s,t) ⟨hs,ht⟩).differentiableAt (by norm_num))).deriv]

private theorem infinite_density_pos
    (vp:∀z∈P,0<V (microscopicEuclidean (φ z))){z:Plane}(hz:z∈P):
    0<l z:=by
  have v:0<(AF).axial (φ z):=vp z hz
  have sq:=areaSpeed_sq 1 AF v (planeD 0 φ z)
  have E:0<squaredMeridianSpeed 1 AF φ z:=
    squared_speed_positive one_ne_zero (family.tangent_nonzero z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩)
  change l z^2=squaredMeridianSpeed 1 AF φ z at sq
  have hn:0≤l z:=areaSpeed_nonneg _ _ _ _
  by_contra! N
  rw [le_antisymm N hn,zero_pow (by norm_num)] at sq
  linarith

/-- An actual leaf is an admissible arc joining the same two collapsed
axes. Its integrated density is exactly its ordinary arc length. -/
theorem infiniteLapseFlow_leaf_minimum {D:ℝ}
    (hF:ContinuousOn (completionDensity AF) infiniteAreaStrip)
    (haxis:∀z∈infiniteAreaStrip,z.2=0∨z.2=Real.pi→(AF).axial z=0)
    (hmin:D≤finiteAreaDistance 1 AF infiniteAreaStrip (0,0) (0,Real.pi))
    (hβlen:(∫s in (0:ℝ)..1,areaSpeed 1 AF (β s) (deriv β s))=D) :
    (∫s in (0:ℝ)..1,l (s,0))=D∧
      ∀t∈J,D≤∫s in (0:ℝ)..1,l (s,t):=by
  have h0:(0:ℝ)∈J:=⟨neg_lt_zero.mpr family.time_pos,family.time_pos⟩
  have ini:(∫s in (0:ℝ)..1,l (s,0))=D:=by
    rw [←hβlen]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    unfold infiniteLapseFlowDensity
    dsimp only
    rw [(family.initial s hs).1,(family.initial s hs).2]
  refine ⟨ini,?_⟩
  intro t ht
  have reg(s:ℝ)(hs:s∈Icc (0:ℝ) 1):ContDiffAt ℝ 1 (fun r=>φ (r,t)) s:=
    ((family.regular (s,t) ⟨hs,ht⟩).of_le (by norm_num)).comp s
      (contDiffAt_id.prodMk contDiffAt_const)
  have im:MapsTo (fun r=>φ (r,t)) (Icc 0 1) infiniteAreaStrip:=
    fun s hs=>family.closedImage (show (s,t)∈Icc 0 1×ˢJ from ⟨hs,ht⟩)
  have arc:=areaDistance_le (HasAreaChain.arc (μ:=1) (F:=AF) (fun s=>φ (s,t)) reg im)
  rw [areaArcLength_eq_integral 1 AF hF reg im] at arc
  have Eq:(∫s in (0:ℝ)..1,areaSpeed 1 AF (φ (s,t)) (deriv (fun r=>φ (r,t)) s))=
      ∫s in (0:ℝ)..1,l (s,t):=by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    unfold infiniteLapseFlowDensity
    dsimp only
    rw [(planeD_space_section ((family.regular (s,t) ⟨hs,ht⟩).differentiableAt (by norm_num))).deriv]
  rw [Eq] at arc
  have nn:0≤∫s in (0:ℝ)..1,l (s,t):=
    intervalIntegral.integral_nonneg zero_le_one (fun s _=>areaSpeed_nonneg _ _ _ _)
  have upper:finiteAreaDistance 1 AF infiniteAreaStrip (φ (0,t)) (φ (1,t))≤
      ∫s in (0:ℝ)..1,l (s,t):=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top arc).trans_eq (ENNReal.toReal_ofReal nn)
  exact (infiniteAreaStrip_connecting_endpoints_lower hF haxis hmin
    (im ⟨le_rfl,zero_le_one⟩) (im ⟨zero_le_one,le_rfl⟩)
    (family.axisEndpoints t ht).1 (family.axisEndpoints t ht).2).trans upper

/-- The actual initial meridian is pointwise critical without imposing
an initial mean-curvature hypothesis: the genuine unit intrinsic
geodesic has only tangential acceleration after its known
square-sine reparametrization. -/
theorem infiniteLapseFlow_initial_mean_zero {c D:ℝ}(hc:0<c)(hD:0<D)
    (hF:ContinuousOn (completionDensity AF) infiniteAreaStrip)
    (hlo:∀z∈infiniteAreaStrip,c*Real.sin z.2≤completionDensity AF z)
    (hk:ContDiffOn ℝ ∞ (AF).k Ω)
    (γ:ℝ→Plane)(hγ:MapsTo γ (Ioo 0 D) Ω)
    (isom:∀s∈Ioo 0 D,∀t∈Ioo 0 D,
      finiteAreaDistance 1 AF infiniteAreaStrip (γ s) (γ t)=|s-t|)
    (rep:∀s∈Ioo 0 1,β s=γ ((Real.sqrt D*Real.sin ((Real.pi/2)*s))^2)):
    ∀s∈Ioo 0 1,H (s,0)=0:=by
  intro s hs
  have h0:(0:ℝ)∈J:=⟨neg_lt_zero.mpr family.time_pos,family.time_pos⟩
  have p:=family.interiorImage (show (s,0)∈P from ⟨hs,h0⟩)
  have kd:DifferentiableAt ℝ (AF).k (φ (s,0)):=
    (hk.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds p)).differentiableAt (by simp)
  let g:=fun t:ℝ=>(Real.sqrt D*Real.sin ((Real.pi/2)*t))^2
  obtain ⟨gs,gimg,gp⟩:=parameter_jet hD
  have gi:g s∈Ioo 0 D:=gimg hs
  have geo:=infiniteAreaStrip_isometric_regular hc AF hF hlo hk γ hγ isom gi
  have eq:β=ᶠ[𝓝 s] fun t=>γ (g t):=
    (show ∀ᶠ t in 𝓝 s,t∈Ioo (0:ℝ) 1 from isOpen_Ioo.mem_nhds hs).mono (fun t ht=>rep t ht)
  obtain ⟨k,acc⟩:=actual_reparameterized_geodesic_acceleration
    (μ:=1) gs.contDiffAt (geo.1.of_le (by norm_num)) (gp s hs).ne' eq geo.2.2
  have ini:∀ᶠ t in 𝓝 s,φ (t,0)=β t∧planeD 0 φ (t,0)=deriv β t:=
    (show ∀ᶠ t in 𝓝 s,t∈Ioo (0:ℝ) 1 from isOpen_Ioo.mem_nhds hs).mono
      (fun t ht=>family.initial t (Ioo_subset_Icc_self ht))
  have ort:∀ᶠ z in 𝓝 ((s,0):Plane),flatPair 1 (planeD 0 φ z) (planeD 1 φ z)=0:=by
    filter_upwards [show ∀ᶠ z in 𝓝 ((s,0):Plane),z∈P from
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hs,h0⟩] with z hz
    have E:=family.orth z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
    simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply] at E
    exact (mul_eq_zero.mp E).resolve_left (Real.exp_ne_zero _)
  have E:=initial_area_expansion_zero one_ne_zero
    ((family.regular (s,0) ⟨Ioo_subset_Icc_self hs,h0⟩).of_le (by norm_num)) kd ini ort k acc
  unfold infiniteLapseFlowMean infiniteLapseFlowExpansion infiniteLapseFlowSquaredSpeed squaredMeridianSpeed
  rw [E,zero_div,mul_zero]

omit family in
private theorem infinite_expansion_antitone
    (rates:∀z∈P,InfiniteLapseFlowRates σ U V Y φ z){s:ℝ}(hs:s∈Ioo 0 1):
    AntitoneOn (fun t=>R (s,t)) J:=by
  have d(t:ℝ)(ht:t∈J):=(rates (s,t) ⟨hs,ht⟩).expansion_rate
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · exact fun t ht=>(d t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [isOpen_Ioo.interior_eq] at ht
    exact (d t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [isOpen_Ioo.interior_eq] at ht
    rw [(d t ht).deriv]
    unfold infiniteLapseFlowSecondFormSq
    nlinarith only [sq_nonneg (H (s,t)-ang (s,t)),sq_nonneg (ang (s,t)),sq_nonneg (Bn (s,t))]

private theorem infinite_density_le_initial
    (up:∀z∈P,0<u z)(vp:∀z∈P,0<V (microscopicEuclidean (φ z)))
    (rates:∀z∈P,InfiniteLapseFlowRates σ U V Y φ z)
    (hc:∀s∈Ioo 0 1,H (s,0)=0)
    {s t:ℝ}(hs:s∈Ioo 0 1)(ht:t∈J):
    l (s,t)≤l (s,0):=by
  have h0:(0:ℝ)∈J:=⟨neg_lt_zero.mpr family.time_pos,family.time_pos⟩
  have uPos(t:ℝ)(ht:t∈J):0<u (s,t):=up (s,t) ⟨hs,ht⟩
  have R0:R (s,0)=0:=(mul_eq_zero.mp (hc s hs)).resolve_left (uPos 0 h0).ne'
  have A:=infinite_expansion_antitone rates hs
  have d(t:ℝ)(ht:t∈J):=(rates (s,t) ⟨hs,ht⟩).density_rate
  rcases le_total 0 t with h|h
  · have sub:Icc (0:ℝ) t⊆J:=fun a ha=>⟨h0.1.trans_le ha.1,ha.2.trans_lt ht.2⟩
    have ant:AntitoneOn (fun a=>l (s,a)) (Icc 0 t):=by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun a ha=>(d a (sub ha)).continuousAt.continuousWithinAt
      · intro a ha
        rw [interior_Icc] at ha
        exact (d a (sub (Ioo_subset_Icc_self ha))).differentiableAt.differentiableWithinAt
      · intro a ha
        rw [interior_Icc] at ha
        have ha':=sub (Ioo_subset_Icc_self ha)
        rw [(d a ha').deriv]
        have ar:R (s,a)≤0:=(A h0 ha' ha.1.le).trans_eq R0
        unfold infiniteLapseFlowMean
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (uPos a ha').le
          (mul_nonpos_of_nonneg_of_nonpos (uPos a ha').le ar)) (infinite_density_pos family vp ⟨hs,ha'⟩).le
    exact ant ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  · have sub:Icc t (0:ℝ)⊆J:=fun a ha=>⟨ht.1.trans_le ha.1,ha.2.trans_lt h0.2⟩
    have mon:MonotoneOn (fun a=>l (s,a)) (Icc t 0):=by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun a ha=>(d a (sub ha)).continuousAt.continuousWithinAt
      · intro a ha
        rw [interior_Icc] at ha
        exact (d a (sub (Ioo_subset_Icc_self ha))).differentiableAt.differentiableWithinAt
      · intro a ha
        rw [interior_Icc] at ha
        have ha':=sub (Ioo_subset_Icc_self ha)
        rw [(d a ha').deriv]
        have ar:0≤R (s,a):=R0.ge.trans (A ha' h0 ha.2.le)
        unfold infiniteLapseFlowMean
        exact mul_nonneg (mul_nonneg (uPos a ha').le (mul_nonneg (uPos a ha').le ar))
          (infinite_density_pos family vp ⟨hs,ha'⟩).le
    exact mon ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

private theorem infinite_minimum_density_eq
    (hF:ContinuousOn (completionDensity AF) infiniteAreaStrip)
    (up:∀z∈P,0<u z)(vp:∀z∈P,0<V (microscopicEuclidean (φ z)))
    (rates:∀z∈P,InfiniteLapseFlowRates σ U V Y φ z)
    (hc:∀s∈Ioo 0 1,H (s,0)=0)
    (hm:∀t∈J,(∫s in (0:ℝ)..1,l (s,0))≤∫s in (0:ℝ)..1,l (s,t))
    {t:ℝ}(ht:t∈J):
    (∫s in (0:ℝ)..1,l (s,t))=(∫s in (0:ℝ)..1,l (s,0))∧
      ∀s∈Ioo 0 1,l (s,t)=l (s,0):=by
  have h0:(0:ℝ)∈J:=⟨neg_lt_zero.mpr family.time_pos,family.time_pos⟩
  let d:=fun s=>l (s,0)-l (s,t)
  have C:ContinuousOn d (Icc 0 1):=
    (infinite_density_continuousOn family hF h0).sub (infinite_density_continuousOn family hF ht)
  have I:IntegrableOn d (Ioo 0 1):=(C.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have nn:∀ᵐ s∂volume.restrict (Ioo (0:ℝ) 1),0≤d s:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>sub_nonneg.mpr
      (infinite_density_le_initial family up vp rates hc hs ht))
  have A:(∫s in Ioo (0:ℝ) 1,d s)=
      (∫s in (0:ℝ)..1,l (s,0))-(∫s in (0:ℝ)..1,l (s,t)):=by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_sub
      ((infinite_density_continuousOn family hF h0).intervalIntegrable_of_Icc zero_le_one)
      ((infinite_density_continuousOn family hF ht).intervalIntegrable_of_Icc zero_le_one)
  have z:(∫s in Ioo (0:ℝ) 1,d s)=0:=
    le_antisymm (A.trans_le (sub_nonpos.mpr (hm t ht))) (integral_nonneg_of_ae nn)
  refine ⟨by linarith only [A,z],?_⟩
  have ae:d=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun _=>0:=
    (integral_eq_zero_iff_of_nonneg_ae nn I).mp z
  have Eq:=Measure.eqOn_open_of_ae_eq ae isOpen_Ioo
    (C.mono Ioo_subset_Icc_self) continuous_const.continuousOn
  intro s hs
  exact (sub_eq_zero.mp (Eq hs)).symm

/-- Genuine local equality in both directions of the normal flow
through the actual minimizing meridian. Every connecting leaf has
the original area; all physical curvature and normal twist quantities
in the verified pointwise rate identity vanish on the principal
parameter strip. -/
theorem infiniteLapseFlow_minimum_rigidity {c D:ℝ}(hc:0<c)(hD:0<D)
    (hF:ContinuousOn (completionDensity AF) infiniteAreaStrip)
    (haxis:∀z∈infiniteAreaStrip,z.2=0∨z.2=Real.pi→(AF).axial z=0)
    (hlo:∀z∈infiniteAreaStrip,c*Real.sin z.2≤completionDensity AF z)
    (hk:ContDiffOn ℝ ∞ (AF).k Ω)
    (up:∀z∈P,0<u z)(vp:∀z∈P,0<V (microscopicEuclidean (φ z)))
    (rates:∀z∈P,InfiniteLapseFlowRates σ U V Y φ z)
    (γ:ℝ→Plane)(hγ:MapsTo γ (Ioo 0 D) Ω)
    (isom:∀s∈Ioo 0 D,∀t∈Ioo 0 D,
      finiteAreaDistance 1 AF infiniteAreaStrip (γ s) (γ t)=|s-t|)
    (rep:∀s∈Ioo 0 1,β s=γ ((Real.sqrt D*Real.sin ((Real.pi/2)*s))^2))
    (hβlen:(∫s in (0:ℝ)..1,areaSpeed 1 AF (β s) (deriv β s))=D)
    (hmin:D≤finiteAreaDistance 1 AF infiniteAreaStrip (0,0) (0,Real.pi)):
    (∀t∈J,(∫s in (0:ℝ)..1,l (s,t))=D)∧
    ∀z∈P,l z=l (z.1,0)∧H z=0∧II z=0∧Bn z=0∧ang z=0:=by
  obtain ⟨ini,m⟩:=infiniteLapseFlow_leaf_minimum family hF haxis hmin hβlen
  have hm(t:ℝ)(ht:t∈J):(∫s in (0:ℝ)..1,l (s,0))≤∫s in (0:ℝ)..1,l (s,t):=
    ini.trans_le (m t ht)
  have crit:=infiniteLapseFlow_initial_mean_zero family hc hD hF hlo hk γ hγ isom rep
  have Eq(t:ℝ)(ht:t∈J):=infinite_minimum_density_eq family hF up vp rates crit hm ht
  refine ⟨fun t ht=>(Eq t ht).1.trans ini,?_⟩
  have Hzero(z:Plane)(hz:z∈P):H z=0:=by
    have d:HasDerivAt (fun t=>l (z.1,t)) 0 z.2:=
      (hasDerivAt_const z.2 (l (z.1,0))).congr_of_eventuallyEq
        ((show ∀ᶠ t in 𝓝 z.2,t∈J from isOpen_Ioo.mem_nhds hz.2).mono
          (fun t ht=>(Eq t ht).2 z.1 hz.1))
    have E:u z*H z*l z=0:=(rates z hz).density_rate.unique d
    exact (mul_eq_zero.mp ((mul_eq_zero.mp E).resolve_right (infinite_density_pos family vp hz).ne')).resolve_left
      (up z hz).ne'
  intro z hz
  have Rzero(t:ℝ)(ht:t∈J):R (z.1,t)=0:=
    (mul_eq_zero.mp (Hzero (z.1,t) ⟨hz.1,ht⟩)).resolve_left (up (z.1,t) ⟨hz.1,ht⟩).ne'
  have d:HasDerivAt (fun t=>R (z.1,t)) 0 z.2:=
    (hasDerivAt_const z.2 (0:ℝ)).congr_of_eventuallyEq
      ((show ∀ᶠ t in 𝓝 z.2,t∈J from isOpen_Ioo.mem_nhds hz.2).mono
        (fun t ht=>Rzero t ht))
  have E:=(rates z hz).expansion_rate.unique d
  have A:0≤II z:=by unfold infiniteLapseFlowSecondFormSq;positivity
  have B:0≤(Bn z)^2:=sq_nonneg _
  have hII:II z=0:=by linarith only [E,A,B]
  have hBn:Bn z=0:=by nlinarith only [E,A,B]
  have hAng:ang z=0:=by
    unfold infiniteLapseFlowSecondFormSq at hII
    nlinarith only [hII,sq_nonneg (H z-ang z)]
  exact ⟨(Eq z.2 hz.2).2 z.1 hz.1,Hzero z hz,hII,hBn,hAng⟩

end Family
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
