/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadiusGroundState
import Mathlib.Tactic

/-! # Simplicity of the native radius Dirichlet kernel

The finite-rectangle ground-state transformation uses the actual
positive Einstein radius. The smooth quotient handles all four
corners, including the product of the two vanishing sine factors.
No spectral simplicity assumption is needed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem integral_divergence_boundary (μ:ℝ)(flux:Fin 2→OrbitPlane→ℝ)
    (fs:∀i,ContDiff ℝ ∞ (flux i)):
    (∫p in closedOrbitRect2,divergence μ flux p)=
      μ⁻¹*(∫y in (0:ℝ)..Real.pi,flux 0 (Real.pi,y)-flux 0 (0,y))+
      (∫x in (0:ℝ)..Real.pi,flux 1 (x,Real.pi)-flux 1 (x,0)):=by
  have D:closedOrbitRect2=orbitRect (0:ℝ) Real.pi 0 Real.pi:=rfl
  have X:=rect_integral_dxConformal_eq_boundary (U:=Set.univ) Real.pi_pos.le Real.pi_pos.le
    isOpen_univ (subset_univ _) (G:=flux 0) ((fs 0).of_le (by simp)).contDiffOn
  have Y:=rect_integral_dyConformal_eq_boundary (U:=Set.univ) Real.pi_pos.le Real.pi_pos.le
    isOpen_univ (subset_univ _) (G:=flux 1) ((fs 1).of_le (by simp)).contDiffOn
  rw [←D] at X Y
  have K:IsCompact closedOrbitRect2:=isCompact_Icc.prod isCompact_Icc
  have xc:Continuous (dxConformal (flux 0)):=
    (((fs 0).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous
  have yc:Continuous (dyConformal (flux 1)):=
    (((fs 1).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous
  have Xc:IntegrableOn (fun p=>μ⁻¹*dxConformal (flux 0) p) closedOrbitRect2:=
    (continuous_const.mul xc).continuousOn.integrableOn_compact K
  have Yc:IntegrableOn (dyConformal (flux 1)) closedOrbitRect2:=yc.continuousOn.integrableOn_compact K
  have ex:divergence μ flux=fun p=>μ⁻¹*dxConformal (flux 0) p+dyConformal (flux 1) p:=by
    funext p
    unfold divergence
    simp only [Fin.sum_univ_two,d0,d1]
  rw [ex,integral_add Xc Yc,integral_const_mul,X,Y]

theorem integral_divergence_zero_boundary (μ:ℝ)(flux:Fin 2→OrbitPlane→ℝ)
    (fs:∀i,ContDiff ℝ ∞ (flux i))
    (h0:∀y∈Icc (0:ℝ) Real.pi,flux 0 (Real.pi,y)=flux 0 (0,y))
    (h1:∀x∈Icc (0:ℝ) Real.pi,flux 1 (x,Real.pi)=flux 1 (x,0)):
    (∫p in closedOrbitRect2,divergence μ flux p)=0:=by
  have X0:(∫y in (0:ℝ)..Real.pi,flux 0 (Real.pi,y)-flux 0 (0,y))=0:=by
    calc _=∫y in (0:ℝ)..Real.pi,(0:ℝ):=by
          apply intervalIntegral.integral_congr
          intro y hy
          exact sub_eq_zero.mpr (h0 y (by simpa [uIcc_of_le Real.pi_pos.le] using hy))
      _=0:=intervalIntegral.integral_zero
  have Y0:(∫x in (0:ℝ)..Real.pi,flux 1 (x,Real.pi)-flux 1 (x,0))=0:=by
    calc _=∫x in (0:ℝ)..Real.pi,(0:ℝ):=by
          apply intervalIntegral.integral_congr
          intro x hx
          exact sub_eq_zero.mpr (h1 x (by simpa [uIcc_of_le Real.pi_pos.le] using hx))
      _=0:=intervalIntegral.integral_zero
  rw [integral_divergence_boundary μ flux fs,X0,Y0,mul_zero,add_zero]

theorem nativeRadius_dirichlet_kernel (S:Space)(Q:GlobalTwist S)(L:RegularVariation)
    (hBoundary:∀y∈Icc (0:ℝ) Real.pi,L.v (0,y)=0∧L.v (Real.pi,y)=0)
    (hTarget:∀p∈Exterior,L.P p=0∧L.s p=0)
    (hEq:∀p∈Exterior,EquationsAt S.μ (L.fields (actualTargetBackground S Q)) p):
    ∃c:ℝ,∀p∈closedOrbitRect2,L.v p=c*(nativeRegularFields S Q).rho p:=by
  let F:=nativeRegularFields S Q
  let A:=actualTargetBackground S Q
  let V:=L.fields A
  obtain ⟨h,hs,hfac⟩:=exists_nativeRadiusRatio S Q L hBoundary
  let ρ:=F.rho
  let v:=L.v
  let G:=radiusGreenFlux S.μ ρ v
  let H:=fun i p=>h p*G i p
  have Gs(i:Fin 2):ContDiff ℝ ∞ (G i):=radiusGreenFlux_smooth S.μ F.rho_smooth L.v_smooth i
  have Hs(i:Fin 2):ContDiff ℝ ∞ (H i):=hs.mul (Gs i)
  have div0(p:OrbitPlane)(hp:p∈Exterior):divergence S.μ G p=0:=by
    rw [radiusGreen_div S.μ F.rho_smooth L.v_smooth]
    have R:= (actualTargetBackground_equations S Q hp).1
    have E:= (hEq p hp).2.2.2
    change laplacian S.μ ρ p+2*V.Λpot p*ρ p=0 at R
    change laplacian S.μ v p+2*V.Λpot p*v p= -4*V.Λpot p*ρ p*(L.s p-L.P p) at E
    rw [(hTarget p hp).1,(hTarget p hp).2,sub_self,mul_zero] at E
    change ρ p*laplacian S.μ v p-v p*laplacian S.μ ρ p=0
    linear_combination ρ p*E-v p*R
  have fac:∀p∈Exterior,v p=ρ p*h p:=fun p hp=>hfac p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  have henergy(p:OrbitPlane)(hp:p∈Exterior):
      divergence S.μ H p=ρ p^2*(∑i,(d S.μ i h p)^2):=
    radiusRatio_energy_div S.μ F.rho_smooth L.v_smooth hs hp fac (div0 p hp)
  have Hb(i:Fin 2)(p:OrbitPlane)(hx:Real.sin p.1=0∨Real.sin p.2=0)(hp:p∈closedOrbitRect2):H i p=0:=by
    have r0:ρ p=0:=by
      rcases hx with h|h
      · simp [ρ,RegularTrialFields.rho,RegularTrialFields.H,h]
      · simp [ρ,RegularTrialFields.rho,h]
    have v0:v p=0:=by
      change L.v p=0
      rw [hfac p hp]
      change ρ p*h p=0
      rw [r0,zero_mul]
    simp [H,G,radiusGreenFlux,r0,v0]
  have J:=integral_divergence_zero_boundary S.μ H Hs
    (fun y hy=>by rw [Hb 0 (Real.pi,y) (Or.inl (by simp)) ⟨⟨Real.pi_pos.le,le_rfl⟩,hy⟩,
      Hb 0 (0,y) (Or.inl (by simp)) ⟨⟨le_rfl,Real.pi_pos.le⟩,hy⟩])
    (fun x hx=>by rw [Hb 1 (x,Real.pi) (Or.inr (by simp)) ⟨hx,⟨Real.pi_pos.le,le_rfl⟩⟩,
      Hb 1 (x,0) (Or.inr (by simp)) ⟨hx,⟨le_rfl,Real.pi_pos.le⟩⟩])
  have dc:Continuous (divergence S.μ H):=by
    unfold divergence
    simp only [Fin.sum_univ_two]
    exact (regularVariation_d_smooth S.μ 0 (Hs 0)).continuous.add
      (regularVariation_d_smooth S.μ 1 (Hs 1)).continuous
  have hpos:∀p∈closedOrbitRect2,0≤divergence S.μ H p:=
    continuousOn_orbitRect_nonneg_of_Ioo_nonneg Real.pi_pos Real.pi_pos dc.continuousOn
      (fun p hp=>by rw [henergy p hp]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))
  have Hz:=nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero Real.pi_pos Real.pi_pos dc.continuousOn hpos J
  have fd(p:OrbitPlane)(hp:p∈Exterior):fderiv ℝ h p=0:=by
    have H0:=Hz p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    rw [henergy p hp] at H0
    have hρ:0<ρ p:=by
      change 0<F.rho p
      rw [nativeRegularFields_rho]
      exact mul_pos (U_pos S hp) (V_pos S hp)
    have E: (d S.μ 0 h p)^2+(d S.μ 1 h p)^2=0:=by
      have hz: (∑i,(d S.μ i h p)^2)=0:=(mul_eq_zero.mp H0).resolve_left (pow_ne_zero 2 hρ.ne')
      simpa [Fin.sum_univ_two] using hz
    have hdx:d S.μ 0 h p=0:=by nlinarith only [E,sq_nonneg (d S.μ 1 h p)]
    have hdy:d S.μ 1 h p=0:=by nlinarith only [E,sq_nonneg (d S.μ 0 h p)]
    rw [d0] at hdx
    have hx0:dxConformal h p=0:=(mul_eq_zero.mp hdx).resolve_left (inv_ne_zero S.μ_pos.ne')
    apply ContinuousLinearMap.ext
    intro w
    change (fderiv ℝ h p) w=0
    have ev:w=w.1•(1,0)+w.2•(0,1):=by ext <;> simp
    rw [ev,map_add,map_smul,map_smul]
    change w.1*dxConformal h p+w.2*dyConformal h p=0
    rw [hx0,show dyConformal h p=0 from hdy,mul_zero,mul_zero,add_zero]
  obtain ⟨c,hc⟩:=(isOpen_Ioo.prod isOpen_Ioo).exists_is_const_of_fderiv_eq_zero
    ((convex_Ioo (0:ℝ) Real.pi).prod (convex_Ioo 0 Real.pi)).isPreconnected
      (hs.differentiable (by simp)).differentiableOn fd
  have Hc:EqOn h (fun _=>c) Exterior:=hc
  have C:∀p∈closedOrbitRect2,h p=c:=
    continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos hs.continuous.continuousOn
      continuous_const.continuousOn Hc
  refine ⟨c,fun p hp=>?_⟩
  rw [hfac p hp,C p hp,mul_comm]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
