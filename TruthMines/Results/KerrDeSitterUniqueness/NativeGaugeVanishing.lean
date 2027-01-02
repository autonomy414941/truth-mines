/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeGaugeBulkIdentity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslationStrict
import Mathlib.Tactic

/-! # Vanishing of the gauge-fixed target variation

A nonnegative weighted horizon index in the two-ended gauge
forces the bulk square to vanish. The scalar variation is constant
in the normal direction and its prescribed zero boundary trace
makes that constant zero. The remaining radius variation is kept
for the scalar kernel problem.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeVariation_components (S:Space)(Q:GlobalTwist S)(L:RegularVariation)
    {p:OrbitPlane}(hp:p∈Exterior)
    (he:energyDensity S.μ (L.fields (actualTargetBackground S Q)) p=0):
    L.Z p=0∧L.P p=L.s p∧∀i,
      C1 S.μ (L.fields (actualTargetBackground S Q)) i p=0∧
      C2 S.μ (L.fields (actualTargetBackground S Q)) i p=0:=by
  let V:=L.fields (actualTargetBackground S Q)
  have hρ:0<V.ρ p:=by
    change 0<(nativeRegularFields S Q).rho p
    rw [nativeRegularFields_rho]
    exact mul_pos (U_pos S hp) (V_pos S hp)
  have hΛ:0<V.Λpot p:=by
    change 0<targetPotential (actualTargetBackground S Q) p
    unfold targetPotential actualTargetBackground
    positivity [S.Λ_pos]
  exact energy_zero_components S.μ V hρ hΛ he

theorem nativeGauge_target_vanish (S:Space)(Q:GlobalTwist S)(L:RegularVariation)
    {D0 Dπ:ℝ→ℝ}(h0:HorizonGaugeTrace S L 0 D0)(hπ:HorizonGaugeTrace S L Real.pi Dπ)
    (hAxis:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→L.s (x,y)=2*L.P (x,y))
    (hEq:∀p∈Exterior,EquationsAt S.μ (L.fields (actualTargetBackground S Q)) p)
    (hJ:0≤surfaceGravityProfile S (0,0)*horizonGraphIndex S 0 D0+
      surfaceGravityProfile S (Real.pi,0)*horizonGraphIndex S Real.pi Dπ):
    ∀p∈Exterior,L.P p=0∧L.Z p=0∧L.s p=0:=by
  let V:=L.fields (actualTargetBackground S Q)
  let f:=nativeVariationDiv L S Q
  have fc:=nativeVariationDiv_continuous L S Q
  have fpos:∀p∈Exterior,0≤f p:=by
    intro p hp
    change 0≤nativeVariationDiv L S Q p
    rw [nativeVariation_div_energy L S Q hp (hEq p hp)]
    have hρ:0<V.ρ p:=by
      change 0<(nativeRegularFields S Q).rho p
      rw [nativeRegularFields_rho]
      exact mul_pos (U_pos S hp) (V_pos S hp)
    have hΛ:0<V.Λpot p:=by
      change 0<targetPotential (actualTargetBackground S Q) p
      unfold targetPotential actualTargetBackground
      positivity [S.Λ_pos]
    exact energy_nonneg S.μ V hρ.le hΛ.le
  have fposAll:∀p∈closedOrbitRect2,0≤f p:=
    continuousOn_orbitRect_nonneg_of_Ioo_nonneg Real.pi_pos Real.pi_pos fc.continuousOn fpos
  have hInt:=nativeGauge_bulk_integral S Q L h0 hπ hAxis
  have hI:0≤∫p in closedOrbitRect2,f p:=
    integral_nonneg_of_ae ((ae_restrict_mem (isCompact_Icc.prod isCompact_Icc).isClosed.measurableSet).mono fposAll)
  have hzero:(∫p in closedOrbitRect2,f p)=0:=by
    by_contra h
    have H:0<∫p in closedOrbitRect2,f p:=lt_of_le_of_ne hI (Ne.symm h)
    have P:=mul_pos (mul_pos (by norm_num : (0:ℝ)<2) S.μ_pos) H
    change 2*S.μ*(∫p in closedOrbitRect2,f p)+_+_=0 at hInt
    linarith
  have f0:=nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero Real.pi_pos Real.pi_pos
      fc.continuousOn fposAll hzero
  have C:∀p∈Exterior,L.Z p=0∧L.P p=L.s p∧∀i,C1 S.μ V i p=0∧C2 S.μ V i p=0:=by
    intro p hp
    have e:f p=0:=f0 p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    have H:=nativeVariation_div_energy L S Q hp (hEq p hp)
    exact nativeVariation_components S Q L hp (H.symm.trans e)
  have C0:∀p∈Exterior,L.P p=0:=by
    intro p hp
    let g:=fun x:ℝ=>L.P (x,p.2)
    have gs:ContDiff ℝ ∞ g:=L.P_smooth.comp (contDiff_id.prodMk contDiff_const)
    have D:∀x∈Ioo (0:ℝ) Real.pi,deriv g x=0:=by
      intro x hx
      have hx':(x,p.2)∈Exterior:=⟨hx,hp.2⟩
      have h:=((C (x,p.2) hx').2.2 0).1
      unfold C1 at h
      change d S.μ 0 L.P (x,p.2)+2*B S.μ V 0 (x,p.2)*L.Z (x,p.2)=0 at h
      rw [(C (x,p.2) hx').1,mul_zero,add_zero,d0] at h
      have hd:orbD 0 L.P (x,p.2)=0:=(mul_eq_zero.mp h).resolve_left (inv_ne_zero S.μ_pos.ne')
      exact (sliceX_hasDeriv L.P_smooth x p.2).deriv.trans hd
    obtain ⟨c,hc⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
      (convex_Ioo (0:ℝ) Real.pi).isPreconnected (gs.differentiable (by simp)).differentiableOn D
    have H:EqOn g (fun _=>c) (Ioo 0 Real.pi):=hc
    have HH:=H.closure gs.continuous continuous_const
    rw [closure_Ioo Real.pi_pos.ne] at HH
    have rel:EqOn g (fun x=>L.s (x,p.2)) (Ioo 0 Real.pi):=
      fun x hx=>(C (x,p.2) ⟨hx,hp.2⟩).2.1
    have rel0:=rel.closure gs.continuous
      (L.s_smooth.comp (contDiff_id.prodMk contDiff_const)).continuous
    rw [closure_Ioo Real.pi_pos.ne] at rel0
    have at0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
    have g0:g 0=0:=(rel0 at0).trans (h0.s_zero p.2 (Ioo_subset_Icc_self hp.2))
    have c0:c=0:=(HH at0).symm.trans g0
    exact (H hp.1).trans c0
  intro p hp
  exact ⟨C0 p hp,(C p hp).1,(C p hp).2.1.symm.trans (C0 p hp)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
