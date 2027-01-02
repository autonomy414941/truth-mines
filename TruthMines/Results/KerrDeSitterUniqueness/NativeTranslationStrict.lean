/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslationIntegrated
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! # The strictly negative translated horizon index

Vanishing of the nonnegative native bulk square forces the genuine
longitudinal derivatives of the metric and twist to vanish. Thus a
non-longitudinally-independent exterior has a strictly negative
weighted sum of the two original horizon second variations.
The actual graph-minimality theorem then gives strict area ordering
and instability of the larger horizon. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem energy_zero_components (μ:ℝ)(F:Fields){z:OrbitPlane}
    (hρ:0<F.ρ z)(hΛ:0<F.Λpot z)(h:energyDensity μ F z=0):
    F.Z z=0∧F.P z=F.s z∧∀i,C1 μ F i z=0∧C2 μ F i z=0:=by
  unfold energyDensity at h
  have H:= (mul_eq_zero.mp h).resolve_left hρ.ne'
  let K:=∑ i:Fin 2,((C1 μ F i z)^2+(C2 μ F i z)^2+4*(W μ F i z)^2)
  have K0:0≤K:=Finset.sum_nonneg (fun _ _=>by positivity)
  have P0:0≤2*F.Λpot z*((F.P z-F.s z)^2+(F.Z z)^2):=by positivity
  have P:2*F.Λpot z*((F.P z-F.s z)^2+(F.Z z)^2)=0:=by
    change K+2*F.Λpot z*((F.P z-F.s z)^2+(F.Z z)^2)=0 at H
    linarith
  have PP:((F.P z-F.s z)^2+(F.Z z)^2)=0:=
    (mul_eq_zero.mp P).resolve_left (mul_ne_zero (by norm_num) hΛ.ne')
  have Z0:F.Z z=0:=by nlinarith only [PP,sq_nonneg (F.P z-F.s z)]
  have PS:F.P z=F.s z:=by nlinarith only [PP,sq_nonneg (F.Z z)]
  have Kz:K=0:=by
    change K+2*F.Λpot z*((F.P z-F.s z)^2+(F.Z z)^2)=0 at H
    rw [P,add_zero] at H
    exact H
  unfold K at Kz
  simp only [Fin.sum_univ_two] at Kz
  have Z10:C1 μ F 0 z=0:=by
    nlinarith only [Kz,sq_nonneg (C1 μ F 0 z),sq_nonneg (C1 μ F 1 z),
      sq_nonneg (C2 μ F 0 z),sq_nonneg (C2 μ F 1 z),sq_nonneg (W μ F 0 z),sq_nonneg (W μ F 1 z)]
  have Z11:C1 μ F 1 z=0:=by
    nlinarith only [Kz,sq_nonneg (C1 μ F 0 z),sq_nonneg (C1 μ F 1 z),
      sq_nonneg (C2 μ F 0 z),sq_nonneg (C2 μ F 1 z),sq_nonneg (W μ F 0 z),sq_nonneg (W μ F 1 z)]
  have Z20:C2 μ F 0 z=0:=by
    nlinarith only [Kz,sq_nonneg (C1 μ F 0 z),sq_nonneg (C1 μ F 1 z),
      sq_nonneg (C2 μ F 0 z),sq_nonneg (C2 μ F 1 z),sq_nonneg (W μ F 0 z),sq_nonneg (W μ F 1 z)]
  have Z21:C2 μ F 1 z=0:=by
    nlinarith only [Kz,sq_nonneg (C1 μ F 0 z),sq_nonneg (C1 μ F 1 z),
      sq_nonneg (C2 μ F 0 z),sq_nonneg (C2 μ F 1 z),sq_nonneg (W μ F 0 z),sq_nonneg (W μ F 1 z)]
  refine ⟨Z0,PS,fun i=>?_⟩
  fin_cases i
  · exact ⟨Z10,Z20⟩
  · exact ⟨Z11,Z21⟩

private theorem nativeTranslation_components (S:Space)(T:GlobalTwist S)
    (he:∀p∈Exterior,energyDensity S.μ (nativeTranslationFields S T) p=0)
    {p:OrbitPlane}(hp:p∈Exterior):
    let F:=nativeTranslationFields S T
    F.Z p=0∧F.P p=F.s p∧∀i,C1 S.μ F i p=0∧C2 S.μ F i p=0:=by
  let F:=nativeTranslationFields S T
  have hρ:0<F.ρ p:=by
    change 0<(nativeRegularFields S T).rho p
    rw [nativeRegularFields_rho]
    exact mul_pos (U_pos S hp) (V_pos S hp)
  have hΛ:0<F.Λpot p:=by
    change 0<targetPotential (actualTargetBackground S T) p
    unfold targetPotential actualTargetBackground
    positivity [S.Λ_pos]
  exact energy_zero_components S.μ F hρ hΛ (he p hp)

private theorem nativeP_eq_regular (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    (nativeTranslationFields S T).P p=translationRegularP S.μ (nativeRegularFields S T) p:=by
  unfold nativeTranslationFields
  rw [actualTargetBackground_eq_regular]
  exact (translation_fields_regular S.μ (nativeRegularFields S T) S.Λ T.J hp).1

theorem translation_zero_longitudinal (S:Space)(T:GlobalTwist S)
    (he:∀p∈Exterior,energyDensity S.μ (nativeTranslationFields S T) p=0):
    ∀p∈Exterior,dxConformal S.V p=0∧dxConformal S.a p=0∧dxConformal T.Y p=0:=by
  let F:=nativeRegularFields S T
  let H:=nativeTranslationFields S T
  have ho:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have Pz:∀p∈Exterior,H.P p=0:=by
    intro p hp
    let f:=fun x:ℝ=>translationRegularP S.μ F (x,p.2)
    have fs:ContDiff ℝ ∞ f:=(translationRegularP_smooth S.μ F).comp
      (contDiff_id.prodMk contDiff_const)
    have fd:∀x∈Ioo (0:ℝ) Real.pi,deriv f x=0:=by
      intro x hx
      have hxp:(x,p.2)∈Exterior:=⟨hx,hp.2⟩
      have C:=nativeTranslation_components S T he hxp
      change H.Z (x,p.2)=0∧H.P (x,p.2)=H.s (x,p.2)∧
        ∀i,C1 S.μ H i (x,p.2)=0∧C2 S.μ H i (x,p.2)=0 at C
      have E: H.P=ᶠ[𝓝 (x,p.2)] translationRegularP S.μ F:=by
        filter_upwards [ho.mem_nhds hxp] with q hq
        exact nativeP_eq_regular S T hq
      have hD: d S.μ 0 H.P (x,p.2)=0:=by
        have h: C1 S.μ H 0 (x,p.2)=0:=(C.2.2 0).1
        unfold C1 at h
        rw [C.1,mul_zero,add_zero] at h
        exact h
      rw [d_local_eq S.μ 0 E,d0] at hD
      change S.μ⁻¹*orbD 0 (translationRegularP S.μ F) (x,p.2)=0 at hD
      have R:orbD 0 (translationRegularP S.μ F) (x,p.2)=0:=
        (mul_eq_zero.mp hD).resolve_left (inv_ne_zero S.μ_pos.ne')
      exact (sliceX_hasDeriv (translationRegularP_smooth S.μ F) x p.2).deriv.trans R
    obtain ⟨c,hc⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
      (convex_Ioo (0:ℝ) Real.pi).isPreconnected
      (fs.differentiable (by simp)).differentiableOn fd
    have E:EqOn f (fun _=>c) (Ioo 0 Real.pi):=hc
    have E':=E.closure fs.continuous continuous_const
    rw [closure_Ioo Real.pi_pos.ne] at E'
    have f0:f 0=0:=by
      unfold f translationRegularP
      rw [d0]
      change S.μ⁻¹*orbD 0 F.a (0,p.2)=0
      rw [reflected_derivativeX_zero F.a_smooth F.a_reflected (p:=(0,p.2)) (by simp),mul_zero]
    have c0:c=0:=
      (E' (show (0:ℝ)∈Icc 0 Real.pi by simp [Real.pi_pos.le])).symm.trans f0
    rw [nativeP_eq_regular S T hp]
    have ep:=E' (Ioo_subset_Icc_self hp.1)
    change translationRegularP S.μ F (p.1,p.2)=c at ep
    simpa [c0] using ep
  intro p hp
  have C:=nativeTranslation_components S T he hp
  change H.Z p=0∧H.P p=H.s p∧∀i,C1 S.μ H i p=0∧C2 S.μ H i p=0 at C
  have hP:=Pz p hp
  have hS:H.s p=0:=C.2.1.symm.trans hP
  have hV:=V_pos S hp
  have vD : d S.μ 0 F.logAxial p=d S.μ 0 F.axial p/F.axial p:=by
    have D:=((F.axial_smooth.differentiable (by simp) p).hasFDerivAt.log
      (F.axial_pos hp).ne')
    change HasFDerivAt F.logAxial _ p at D
    unfold d directional
    rw [D.fderiv]
    simp [div_eq_mul_inv,mul_comm]
  change d S.μ 0 F.logAxial p=0 at hP
  rw [vD] at hP
  have Vd:d S.μ 0 F.axial p=0:=(div_eq_zero_iff.mp hP).resolve_right (F.axial_pos hp).ne'
  change d S.μ 0 F.conformalLogField p=0 at hS
  unfold RegularTrialFields.conformalLogField at hS
  have lg:= (F.logAxial_smoothOn.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  rw [d_sumTwo S.μ 0 lg (F.b_smooth.differentiable (by simp) p)] at hS
  have hp':d S.μ 0 F.logAxial p=0:=by rw [vD,Vd,zero_div]
  rw [hp',zero_add] at hS
  have hY: d S.μ 0 T.Y p=0:=by
    have HZ:=C.1
    change d S.μ 0 T.Y p/(2*Real.exp (2*F.logAxial p))=0 at HZ
    exact (div_eq_zero_iff.mp HZ).resolve_right (by positivity)
  change d S.μ 0 S.a p=0 at hS
  rw [nativeRegularFields_axial S T] at Vd
  rw [d0] at Vd hS hY
  exact ⟨(mul_eq_zero.mp Vd).resolve_left (inv_ne_zero S.μ_pos.ne'),
    (mul_eq_zero.mp hS).resolve_left (inv_ne_zero S.μ_pos.ne'),
    (mul_eq_zero.mp hY).resolve_left (inv_ne_zero S.μ_pos.ne')⟩

theorem nativeTranslation_integral_pos (S:Space)(T:GlobalTwist S)
    (hn:¬∀p∈Exterior,dxConformal S.V p=0∧dxConformal S.a p=0∧dxConformal T.Y p=0):
    0<∫p in closedOrbitRect2,nativeRegularTranslationDiv S T p:=by
  let f:=nativeRegularTranslationDiv S T
  have fc:=nativeRegularTranslationDiv_continuous S T
  have K:IsCompact closedOrbitRect2:=isCompact_Icc.prod isCompact_Icc
  have hm:MeasurableSet closedOrbitRect2:=K.isClosed.measurableSet
  have I:IntegrableOn f closedOrbitRect2:=fc.continuousOn.integrableOn_compact K
  have hn0:∀ᵐp∂volume.restrict closedOrbitRect2,0≤f p:=
    (ae_restrict_mem hm).mono (fun p hp=>nativeRegularTranslationDiv_nonneg S T hp)
  have nn:0≤∫p in closedOrbitRect2,f p:=integral_nonneg_of_ae hn0
  by_contra! h
  have hz:(∫p in closedOrbitRect2,f p)=0:=le_antisymm h nn
  have he:f=ᵐ[volume.restrict closedOrbitRect2] fun _=>0:=
    (integral_eq_zero_iff_of_nonneg_ae hn0 I).mp hz
  have sub:Exterior⊆closedOrbitRect2:=fun q hq=>⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩
  have H:f=ᵐ[volume.restrict Exterior] fun _=>0:=
    ae_restrict_of_ae_restrict_of_subset sub he
  have E:=Measure.eqOn_open_of_ae_eq H (isOpen_Ioo.prod isOpen_Ioo)
    fc.continuousOn continuous_const.continuousOn
  apply hn
  apply translation_zero_longitudinal S T
  intro p hp
  rw [←nativeTranslation_div_square S T hp]
  exact E hp

theorem nativeTranslation_weightedIndex_negative (S:Space)(T:GlobalTwist S)
    (hn:¬∀p∈Exterior,dxConformal S.V p=0∧dxConformal S.a p=0∧dxConformal T.Y p=0):
    surfaceGravityProfile S (0,0)*horizonGraphIndex S 0 (fun _=>1)+
      surfaceGravityProfile S (Real.pi,0)*horizonGraphIndex S Real.pi (fun _=>1)<0:=by
  have H:=nativeTranslation_integral S T
  have P:=mul_pos (mul_pos (by norm_num : (0:ℝ)<2) S.μ_pos) (nativeTranslation_integral_pos S T hn)
  linarith

/-- The lesser true horizon is stable, and the larger one is
unstable already on the native constant test. They cannot have
equal area in the non-longitudinally-independent sector. -/
theorem nativeTranslation_strict_area_order (S:Space)(T:GlobalTwist S)
    (hn:¬∀p∈Exterior,dxConformal S.V p=0∧dxConformal S.a p=0∧dxConformal T.Y p=0):
    (S.horizonAreaLeft<S.horizonAreaRight∧horizonGraphIndex S Real.pi (fun _=>1)<0) ∨
      (S.horizonAreaRight<S.horizonAreaLeft∧horizonGraphIndex S 0 (fun _=>1)<0):=by
  have H:=nativeTranslation_weightedIndex_negative S T hn
  have κ0:=surfaceGravityProfile_pos S (0,0)
  have κπ:=surfaceGravityProfile_pos S (Real.pi,0)
  have L: S.horizonAreaLeft≤S.horizonAreaRight→0≤horizonGraphIndex S 0 (fun _=>1):=by
    intro h
    have m:minimumHorizon S 0:=⟨Or.inl rfl,by rw [min_eq_left h];rfl⟩
    exact horizonGraphIndex_nonneg S m contDiff_const
  have R: S.horizonAreaRight≤S.horizonAreaLeft→0≤horizonGraphIndex S Real.pi (fun _=>1):=by
    intro h
    have m:minimumHorizon S Real.pi:=⟨Or.inr rfl,by rw [min_eq_right h];rfl⟩
    exact horizonGraphIndex_nonneg S m contDiff_const
  rcases lt_trichotomy S.horizonAreaLeft S.horizonAreaRight with h|h|h
  · refine Or.inl ⟨h,?_⟩
    by_contra! h'
    exact (not_lt_of_ge (add_nonneg (mul_nonneg κ0.le (L h.le)) (mul_nonneg κπ.le h'))) H
  · exact False.elim ((not_lt_of_ge (add_nonneg (mul_nonneg κ0.le (L h.le))
      (mul_nonneg κπ.le (R h.symm.le)))) H)
  · refine Or.inr ⟨h,?_⟩
    by_contra! h'
    exact (not_lt_of_ge (add_nonneg (mul_nonneg κ0.le h') (mul_nonneg κπ.le (R h.le)))) H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
