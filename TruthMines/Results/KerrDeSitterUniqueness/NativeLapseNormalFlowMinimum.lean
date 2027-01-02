/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseNormalFlowExistence
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.InitialAreaExpansion
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.CompactAreaDistance
import Mathlib.Tactic

/-! # Equality in the actual lapse-normal area comparison

An initially critical, locally area-minimizing meridian admits no
decrease under the normal variation. The pointwise focusing identity
gives the opposite inequality, in both time directions. Positivity
of the lapse and area density away from the axes then forces the
physical second form and the normal twist component to vanish
throughout the short strip.
-/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

variable {S : Space} (W : GlobalTwist S)
variable {β : ℝ→OrbitPlane} {φ : OrbitPlane→OrbitPlane} {δ : ℝ}
variable (F : LapseNormalFamily S β φ δ)
include F

theorem LapseNormalFamily.density_continuousOn {t : ℝ} (ht : t∈Ioo (-δ) δ) :
    ContinuousOn (fun s=>lapseFlowDensity S W φ (s,t)) (Icc 0 1) := by
  have I : Continuous (completionDensity (comparisonFields S W)) :=
    (V_smooth S).continuous.mul (Real.continuous_exp.comp S.a_smooth.continuous)
  have r(s:ℝ)(hs:s∈Icc 0 1):ContDiffAt ℝ 1 (fun u=>φ (u,t)) s :=
    ((F.regular (s,t) ⟨hs,ht⟩).of_le (by norm_num:(1:ℕ∞ω)≤3)).comp s
      (contDiffAt_id.prodMk contDiffAt_const)
  have H:=speed_continuous S.μ (comparisonFields S W) I.continuousOn r
    (fun s hs=>F.closedImage (show (s,t)∈Icc 0 1×ˢIoo (-δ) δ from ⟨hs,ht⟩))
  apply H.congr
  intro s hs
  unfold lapseFlowDensity
  dsimp only
  rw [(planeD_space_section ((F.regular (s,t) ⟨hs,ht⟩).differentiableAt (by norm_num))).deriv]

theorem LapseNormalFamily.density_pos {z:OrbitPlane} (hz:z∈Ioo 0 1×ˢIoo (-δ) δ) :
    0<lapseFlowDensity S W φ z := by
  have v:0<(comparisonFields S W).axial (φ z):=V_pos S (F.interiorImage hz)
  have h:=areaSpeed_sq S.μ (comparisonFields S W) v (planeD 0 φ z)
  have E:0<squaredMeridianSpeed S.μ (comparisonFields S W) φ z :=
    squared_speed_positive S.μ_pos.ne' (F.tangent_nonzero z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩)
  have he : lapseFlowDensity S W φ z ^ 2 = squaredMeridianSpeed S.μ (comparisonFields S W) φ z := h
  have hn : 0≤lapseFlowDensity S W φ z := areaSpeed_nonneg _ _ _ _
  by_contra! H
  have z0:=le_antisymm H hn
  rw [z0,zero_pow (by norm_num)] at he
  linarith

/-- The ordinary reparametrized geodesic equation of the initial area
metric imposes zero initial physical mean curvature. -/
theorem LapseNormalFamily.initial_mean_zero
    (hβ : ∀ s∈Ioo 0 1,∃ c:ℝ,HasDerivAt (deriv β)
      (c•deriv β s+conformalAcceleration S.μ (comparisonFields S W).k (β s) (deriv β s)) s) :
    ∀ s∈Ioo 0 1,lapseFlowMean S W φ (s,0)=0 := by
  intro s hs
  have h0 : (0:ℝ)∈Ioo (-δ) δ := ⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  have p:=F.interiorImage (show (s,0)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨hs,h0⟩)
  have kD:DifferentiableAt ℝ (comparisonFields S W).k (φ (s,0)) :=
    S.a_smooth.differentiable (by simp) _ |>.add
      (((V_smooth S).differentiable (by simp) _).log (V_pos S p).ne')
  have ini:∀ᶠ u in 𝓝 s,φ (u,0)=β u∧planeD 0 φ (u,0)=deriv β u :=
    (show ∀ᶠ u in 𝓝 s,u∈Ioo 0 1 from isOpen_Ioo.mem_nhds hs).mono
      fun u hu=>F.initial u (Ioo_subset_Icc_self hu)
  have ort:∀ᶠ z in 𝓝 ((s,0):OrbitPlane),flatPair S.μ (planeD 0 φ z) (planeD 1 φ z)=0 := by
    filter_upwards [show ∀ᶠ z in 𝓝 ((s,0):OrbitPlane), z∈Ioo 0 1×ˢIoo (-δ) δ from
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hs,h0⟩] with z hz
    have H:=F.orth z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
    simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply] at H
    exact (mul_eq_zero.mp H).resolve_left (Real.exp_ne_zero _)
  obtain ⟨c,acc⟩:=hβ s hs
  have E:=initial_area_expansion_zero S.μ_pos.ne'
    ((F.regular (s,0) ⟨Ioo_subset_Icc_self hs,h0⟩).of_le (by norm_num)) kD ini ort c acc
  unfold lapseFlowMean lapseFlowExpansion lapseFlowSquaredSpeed squaredMeridianSpeed
  rw [E,zero_div,mul_zero]

private theorem LapseNormalFamily.expansion_antitone {s:ℝ} (hs:s∈Ioo 0 1) :
    AntitoneOn (fun t=>lapseFlowExpansion S W φ (s,t)) (Ioo (-δ) δ) := by
  have d(t:ℝ)(ht:t∈Ioo (-δ) δ):= (F.flow_rates W (show (s,t)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨hs,ht⟩)).1
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · exact fun t ht=>(d t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [isOpen_Ioo.interior_eq] at ht
    exact (d t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [isOpen_Ioo.interior_eq] at ht
    rw [(d t ht).deriv]
    unfold lapseFlowSecondFormSq
    nlinarith only [sq_nonneg (lapseFlowMean S W φ (s,t)-lapseFlowAngular S φ (s,t)),
      sq_nonneg (lapseFlowAngular S φ (s,t)),sq_nonneg (lapseFlowTwistNormal S W φ (s,t))]

/-- Pointwise area density cannot increase away from a critical leaf. -/
theorem LapseNormalFamily.density_le_initial
    (hc:∀ s∈Ioo 0 1,lapseFlowMean S W φ (s,0)=0)
    {s t:ℝ} (hs:s∈Ioo 0 1)(ht:t∈Ioo (-δ) δ) :
    lapseFlowDensity S W φ (s,t)≤lapseFlowDensity S W φ (s,0) := by
  have h0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  have u(t:ℝ)(ht:t∈Ioo (-δ) δ):0<S.U (φ (s,t)):=U_pos S (F.interiorImage ⟨hs,ht⟩)
  have R0:lapseFlowExpansion S W φ (s,0)=0 :=
    (mul_eq_zero.mp (hc s hs)).resolve_left (u 0 h0).ne'
  have A:=F.expansion_antitone W hs
  have D(t:ℝ)(ht:t∈Ioo (-δ) δ):= (F.flow_rates W (show (s,t)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨hs,ht⟩)).2
  rcases le_total 0 t with h|h
  · have sub:Icc (0:ℝ) t⊆Ioo (-δ) δ:=fun a ha=>⟨h0.1.trans_le ha.1,ha.2.trans_lt ht.2⟩
    have ant:AntitoneOn (fun a=>lapseFlowDensity S W φ (s,a)) (Icc 0 t):=by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun a ha=>(D a (sub ha)).continuousAt.continuousWithinAt
      · intro a ha
        rw [interior_Icc] at ha
        exact (D a (sub (Ioo_subset_Icc_self ha))).differentiableAt.differentiableWithinAt
      · intro a ha
        rw [interior_Icc] at ha
        have ha' := sub (Ioo_subset_Icc_self ha)
        rw [(D a ha').deriv]
        have ar:lapseFlowExpansion S W φ (s,a)≤0 := (A h0 ha' ha.1.le).trans_eq R0
        unfold lapseFlowMean
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (u a ha').le
          (mul_nonpos_of_nonneg_of_nonpos (u a ha').le ar)) (F.density_pos W ⟨hs,ha'⟩).le
    exact ant ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  · have sub:Icc t (0:ℝ)⊆Ioo (-δ) δ:=fun a ha=>⟨ht.1.trans_le ha.1,ha.2.trans_lt h0.2⟩
    have mon:MonotoneOn (fun a=>lapseFlowDensity S W φ (s,a)) (Icc t 0):=by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun a ha=>(D a (sub ha)).continuousAt.continuousWithinAt
      · intro a ha
        rw [interior_Icc] at ha
        exact (D a (sub (Ioo_subset_Icc_self ha))).differentiableAt.differentiableWithinAt
      · intro a ha
        rw [interior_Icc] at ha
        have ha' := sub (Ioo_subset_Icc_self ha)
        rw [(D a ha').deriv]
        have ar:0≤lapseFlowExpansion S W φ (s,a) := R0.ge.trans (A ha' h0 ha.2.le)
        unfold lapseFlowMean
        exact mul_nonneg (mul_nonneg (u a ha').le (mul_nonneg (u a ha').le ar))
          (F.density_pos W ⟨hs,ha'⟩).le
    exact mon ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

/-- The local minimum hypothesis is an actual area integral comparison
on the constructed family. It forces equality of every interior
area density, not just equality almost everywhere. -/
theorem LapseNormalFamily.minimum_density_eq
    (hc:∀ s∈Ioo 0 1,lapseFlowMean S W φ (s,0)=0)
    (hm:∀ t∈Ioo (-δ) δ,
      (∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))≤
        ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t))
    {t:ℝ}(ht:t∈Ioo (-δ) δ) :
    (∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t))=
      (∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0)) ∧
    ∀ s∈Ioo 0 1,lapseFlowDensity S W φ (s,t)=lapseFlowDensity S W φ (s,0) := by
  have h0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  let d:=fun s=>lapseFlowDensity S W φ (s,0)-lapseFlowDensity S W φ (s,t)
  have C:ContinuousOn d (Icc 0 1):=(F.density_continuousOn W h0).sub (F.density_continuousOn W ht)
  have I:IntegrableOn d (Ioo 0 1):=(C.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have nn:∀ᵐ s∂volume.restrict (Ioo (0:ℝ) 1),0≤d s:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>sub_nonneg.mpr (F.density_le_initial W hc hs ht))
  have A:(∫s in Ioo (0:ℝ) 1,d s)=
      (∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))-
      (∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t)) := by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_sub
      ((F.density_continuousOn W h0).intervalIntegrable_of_Icc zero_le_one)
      ((F.density_continuousOn W ht).intervalIntegrable_of_Icc zero_le_one)
  have z:(∫s in Ioo (0:ℝ) 1,d s)=0:=
    le_antisymm (A.trans_le (sub_nonpos.mpr (hm t ht))) (integral_nonneg_of_ae nn)
  refine ⟨by linarith only [A,z],?_⟩
  have ae:d=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun _=>0:=
    (integral_eq_zero_iff_of_nonneg_ae nn I).mp z
  have Eq:=Measure.eqOn_open_of_ae_eq ae isOpen_Ioo
    (C.mono Ioo_subset_Icc_self) continuous_const.continuousOn
  intro s hs
  exact (sub_eq_zero.mp (Eq hs)).symm

/-- Equality on every leaf of a genuine local minimizing lapse-normal
strip; in particular its physical principal curvatures vanish, and
so does the normal component of the twist one-form. -/
theorem LapseNormalFamily.minimum_rigidity
    (hc:∀ s∈Ioo 0 1,lapseFlowMean S W φ (s,0)=0)
    (hm:∀ t∈Ioo (-δ) δ,
      (∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))≤
        ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t)) :
    (∀ t∈Ioo (-δ) δ,(∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t))=
      ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0)) ∧
    ∀ z∈Ioo 0 1×ˢIoo (-δ) δ,lapseFlowMean S W φ z=0 ∧
      lapseFlowSecondFormSq S W φ z=0 ∧ lapseFlowTwistNormal S W φ z=0 ∧
      lapseFlowAngular S φ z=0 := by
  have Eq(t:ℝ)(ht:t∈Ioo (-δ) δ):= F.minimum_density_eq W hc hm ht
  refine ⟨fun t ht=>(Eq t ht).1,?_⟩
  have H(z:OrbitPlane)(hz:z∈Ioo 0 1×ˢIoo (-δ) δ):lapseFlowMean S W φ z=0:=by
    have d:HasDerivAt (fun t=>lapseFlowDensity S W φ (z.1,t)) 0 z.2 :=
      (hasDerivAt_const z.2 (lapseFlowDensity S W φ (z.1,0))).congr_of_eventuallyEq
        ((show ∀ᶠ t in 𝓝 z.2,t∈Ioo (-δ) δ from isOpen_Ioo.mem_nhds hz.2).mono
          fun t ht=>(Eq t ht).2 z.1 hz.1)
    have E: S.U (φ z)*lapseFlowMean S W φ z*lapseFlowDensity S W φ z=0 :=
      (F.flow_rates W hz).2.unique d
    exact (mul_eq_zero.mp ((mul_eq_zero.mp E).resolve_right (F.density_pos W hz).ne')).resolve_left
      (U_pos S (F.interiorImage hz)).ne'
  intro z hz
  have R(t:ℝ)(ht:t∈Ioo (-δ) δ):lapseFlowExpansion S W φ (z.1,t)=0:=
    (mul_eq_zero.mp (H (z.1,t) ⟨hz.1,ht⟩)).resolve_left
      (U_pos S (F.interiorImage (show (z.1,t)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨hz.1,ht⟩))).ne'
  have d:HasDerivAt (fun t=>lapseFlowExpansion S W φ (z.1,t)) 0 z.2 :=
    (hasDerivAt_const z.2 (0:ℝ)).congr_of_eventuallyEq
      ((show ∀ᶠ t in 𝓝 z.2,t∈Ioo (-δ) δ from isOpen_Ioo.mem_nhds hz.2).mono fun t ht=>R t ht)
  have E:= (F.flow_rates W hz).1.unique d
  have A:0≤lapseFlowSecondFormSq S W φ z:=by unfold lapseFlowSecondFormSq; positivity
  have B:0≤(lapseFlowTwistNormal S W φ z)^2:=sq_nonneg _
  have hII:lapseFlowSecondFormSq S W φ z=0:=by linarith only [E,A,B]
  have hB:lapseFlowTwistNormal S W φ z=0:=by nlinarith only [E,A,B]
  have hAngular:lapseFlowAngular S φ z=0:=by
    unfold lapseFlowSecondFormSq at hII
    nlinarith only [hII,sq_nonneg (lapseFlowMean S W φ z-lapseFlowAngular S φ z)]
  exact ⟨H z hz,hII,hB,hAngular⟩


/-- Every leaf is a genuine admissible smooth arc in the completed area
metric; its arc length is the actual integrated density. -/
theorem LapseNormalFamily.areaArcLength_leaf {t:ℝ} (ht:t∈Ioo (-δ) δ) :
    areaArcLength S.μ (comparisonFields S W) (fun s=>φ (s,t)) =
      ENNReal.ofReal (∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t)) := by
  have I:Continuous (completionDensity (comparisonFields S W)) :=
    (V_smooth S).continuous.mul (Real.continuous_exp.comp S.a_smooth.continuous)
  have reg(s:ℝ)(hs:s∈Icc 0 1):ContDiffAt ℝ 1 (fun u=>φ (u,t)) s :=
    ((F.regular (s,t) ⟨hs,ht⟩).of_le (by norm_num:(1:ℕ∞ω)≤3)).comp s
      (contDiffAt_id.prodMk contDiffAt_const)
  have im:MapsTo (fun s=>φ (s,t)) (Icc 0 1) closedOrbitRect2:=
    fun s hs=>F.closedImage (show (s,t)∈Icc 0 1×ˢIoo (-δ) δ from ⟨hs,ht⟩)
  rw [areaArcLength_eq_integral S.μ (comparisonFields S W) I.continuousOn reg im]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  unfold lapseFlowDensity
  dsimp only
  rw [(planeD_space_section ((F.regular (s,t) ⟨hs,ht⟩).differentiableAt (by norm_num))).deriv]

theorem LapseNormalFamily.finiteAreaDistance_leaf_le {t:ℝ} (ht:t∈Ioo (-δ) δ) :
    finiteAreaDistance S.μ (comparisonFields S W) closedOrbitRect2 (φ (0,t)) (φ (1,t)) ≤
      ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t) := by
  have r(s:ℝ)(hs:s∈Icc 0 1):ContDiffAt ℝ 1 (fun u=>φ (u,t)) s :=
    ((F.regular (s,t) ⟨hs,ht⟩).of_le (by norm_num:(1:ℕ∞ω)≤3)).comp s
      (contDiffAt_id.prodMk contDiffAt_const)
  have im:MapsTo (fun s=>φ (s,t)) (Icc 0 1) closedOrbitRect2:=
    fun s hs=>F.closedImage (show (s,t)∈Icc 0 1×ˢIoo (-δ) δ from ⟨hs,ht⟩)
  have b:=areaDistance_le (μ:=S.μ) (F:=comparisonFields S W) (.arc (fun s=>φ (s,t)) r im)
  rw [F.areaArcLength_leaf W ht] at b
  have nn:0≤∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t):=
    intervalIntegral.integral_nonneg zero_le_one (fun s _=>areaSpeed_nonneg _ _ _ _)
  unfold finiteAreaDistance
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top b).trans_eq (ENNReal.toReal_ofReal nn)

/-- An actual globally shortest arc between the two collapsed polar
axes satisfies the minimum hypothesis, even though the endpoints
are allowed to move along those same axes during the flow. -/
theorem LapseNormalFamily.minimum_of_axis_distance
    (hedge:∀ t∈Ioo (-δ) δ,(φ (0,t)).2=0∧(φ (1,t)).2=Real.pi)
    (hmin:∀ a∈closedOrbitRect2,∀ b∈closedOrbitRect2,a.2=0→b.2=Real.pi→
      (∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))≤
        finiteAreaDistance S.μ (comparisonFields S W) closedOrbitRect2 a b) :
    ∀ t∈Ioo (-δ) δ,
      (∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))≤
        ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t) := by
  intro t ht
  exact (hmin _ (F.closedImage (show (0,t)∈Icc 0 1×ˢIoo (-δ) δ from ⟨⟨le_rfl,zero_le_one⟩,ht⟩))
    _ (F.closedImage (show (1,t)∈Icc 0 1×ˢIoo (-δ) δ from ⟨⟨zero_le_one,le_rfl⟩,ht⟩))
    (hedge t ht).1 (hedge t ht).2).trans (F.finiteAreaDistance_leaf_le W ht)

/-- In a rigid short strip the axial radius and the actual globally
normalized twist are constant along each true normal trajectory. -/
theorem LapseNormalFamily.normal_invariants
    {z:OrbitPlane}(hz:z∈Ioo 0 1×ˢIoo (-δ) δ)
    (hA:lapseFlowAngular S φ z=0)(hB:lapseFlowTwistNormal S W φ z=0) :
    HasDerivAt (fun t=>S.V (φ (z.1,t))) 0 z.2 ∧
      HasDerivAt (fun t=>W.Y (φ (z.1,t))) 0 z.2 := by
  have hp:=F.interiorImage hz
  have u0: S.U (φ z)≠0 := (U_pos S hp).ne'
  have v0: S.V (φ z)≠0 := (V_pos S hp).ne'
  have dφ:=planeD_time_section ((F.regular (z.1,z.2) ⟨Ioo_subset_Icc_self hz.1,hz.2⟩).differentiableAt (by norm_num))
  have df(f:OrbitPlane→ℝ)(hf:DifferentiableAt ℝ f (φ z)):
      HasDerivAt (fun t=>f (φ (z.1,t)))
        (S.U (φ z)*∑ i:OrbitSlot,lapseFlowNormal S φ z i*orbD i f (φ z)) z.2 := by
    have H:=hf.hasFDerivAt.comp_hasDerivAt z.2 dφ
    change HasDerivAt (fun t=>f (φ (z.1,t))) (fderiv ℝ f (φ z) (planeD 1 φ z)) z.2 at H
    have E:planeD 1 φ z=(planeD 1 φ z).1•planarBasis 0+(planeD 1 φ z).2•planarBasis 1 := by
      ext <;> simp [planarBasis]
    have L:fderiv ℝ f (φ z) (planeD 1 φ z)=
        S.U (φ z)*∑ i:OrbitSlot,lapseFlowNormal S φ z i*orbD i f (φ z) := by
      calc
        _ = (planeD 1 φ z).1*orbD 0 f (φ z)+(planeD 1 φ z).2*orbD 1 f (φ z) := by
          conv_lhs => rw [E,map_add,map_smul,map_smul]
          rfl
        _ = _ := by
          rw [Fin.sum_univ_two]
          norm_num [lapseFlowNormal]
          field_simp [u0]
    rw [L] at H
    exact H
  have vD:=df S.V ((V_smooth S).differentiable (by simp) _)
  have yD:=df W.Y (W.smooth.differentiable (by simp) _)
  have hV : ∑ i:OrbitSlot,lapseFlowNormal S φ z i*orbD i S.V (φ z)=0 :=
    (div_eq_zero_iff.mp hA).resolve_right v0
  have hY : ∑ i:OrbitSlot,lapseFlowNormal S φ z i*orbD i W.Y (φ z)=0 := by
    unfold lapseFlowTwistNormal spatialTwistB at hB
    simp only [Fin.sum_univ_two] at hB ⊢
    field_simp [v0] at hB
    linarith only [hB]
  rw [hV,mul_zero] at vD
  rw [hY,mul_zero] at yD
  exact ⟨vD,yD⟩

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
