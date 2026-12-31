/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularLinearizedVariation
import Mathlib.Tactic

/-! # The fixed-charge first law on the actual orbit rectangle

The Green current has smooth polar extension even though the target
coordinate log V itself is singular. Its axis flux vanishes by the
linearized strut-free condition. The remaining horizon flux is the
literal first variation of the area density multiplied by the native
positive surface gravity.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable (μ:ℝ)(F:RegularTrialFields)(L:RegularVariation)

theorem firstLawFlux_div_zero (Λ J:ℝ){p:OrbitPlane}(hp:p∈Exterior)
    (ha:TargetEquationsAt μ (regularTargetBackground F Λ J) p)
    (he:EquationsAt μ (L.fields (regularTargetBackground F Λ J)) p):
    divergence μ (firstLawFlux μ F L J) p=0:=by
  let A:=regularTargetBackground F Λ J
  let G:=L.fields A
  have ho:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have ps:ContDiffAt ℝ ∞ A.p p:=F.logAxial_smoothOn.contDiffAt (ho.mem_nhds hp)
  have Ys:ContDiffAt ℝ ∞ A.Y p:=(F.twist_smooth J).contDiffAt
  have ρs:ContDiff ℝ ∞ G.ρ:=F.rho_smooth
  have ss:ContDiff ℝ ∞ G.s:=L.s_smooth
  have Ts (i:Fin 2):ContDiffAt ℝ ∞ (T μ G i) p:=
    ((d_smoothAt μ i ps).mul L.P_smooth.contDiffAt).add
      ((targetB_smoothAt μ A i ps Ys).mul L.Z_smooth.contDiffAt)
  have H (i:Fin 2):d μ i (firstLawFlux μ F L J i) p =
      d μ i (fun q=>G.ρ q*T μ G i q) p+
      (1/2:ℝ)*(G.ρ p*d μ i (d μ i G.s) p-G.s p*d μ i (d μ i G.ρ) p):=by
    have E:firstLawFlux μ F L J i=ᶠ[𝓝 p]
        fun q=>G.ρ q*T μ G i q+(1/2:ℝ)*(G.ρ q*d μ i G.s q-G.s q*d μ i G.ρ q):=by
      filter_upwards [ho.mem_nhds hp] with q hq
      exact firstLawFlux_eq μ F L Λ J i hq
    rw [d_local_eq μ i E]
    have hρ:=ρs.differentiable (by simp) p
    have hs:=ss.differentiable (by simp) p
    have hdρ: DifferentiableAt ℝ (d μ i G.ρ) p:=
      (regularVariation_d_smooth μ i ρs).differentiable (by simp) p
    have hds: DifferentiableAt ℝ (d μ i G.s) p:=
      (regularVariation_d_smooth μ i ss).differentiable (by simp) p
    have hρT:DifferentiableAt ℝ (fun q=>G.ρ q*T μ G i q) p:=hρ.mul ((Ts i).differentiableAt (by simp))
    have hz:DifferentiableAt ℝ (fun q=>G.ρ q*d μ i G.s q-G.s q*d μ i G.ρ q) p:=
      (hρ.mul hds).sub (hs.mul hdρ)
    rw [d_sumTwo μ i (f:=fun q=>G.ρ q*T μ G i q) (g:=fun q=>(1/2:ℝ)*(G.ρ q*d μ i G.s q-G.s q*d μ i G.ρ q)) hρT ((differentiableAt_const (c:=(1/2:ℝ))).mul hz)]
    rw [d_scale μ i (1/2) hz,d_difference μ i (f:=fun q=>G.ρ q*d μ i G.s q) (g:=fun q=>G.s q*d μ i G.ρ q) (hρ.mul hds) (hs.mul hdρ),
      d_product μ i (f:=G.ρ) (g:=d μ i G.s) hρ hds,d_product μ i (f:=G.s) (g:=d μ i G.ρ) hs hdρ]
    ring
  have he' : divergence μ (fun i q=>G.ρ q*T μ G i q) p=
    -(G.ρ p/2)*(laplacian μ G.s p+2*G.Λpot p*G.s p):=he.2.2.1
  have hρ' : laplacian μ G.ρ p+2*G.Λpot p*G.ρ p=0:=ha.1
  calc
    divergence μ (firstLawFlux μ F L J) p=
        divergence μ (fun i q=>G.ρ q*T μ G i q) p+
        (1/2:ℝ)*(G.ρ p*laplacian μ G.s p-G.s p*laplacian μ G.ρ p):=by
      unfold laplacian divergence
      simp only [Fin.sum_univ_two,H]
      ring
    _=0:=by
      rw [he']
      linear_combination -(G.s p/2)*hρ'

def horizonAreaDifferential (S:Space)(L:RegularVariation)(x:ℝ):ℝ:=
  2*Real.pi*∫y in (0:ℝ)..Real.pi,meridianDensity S (x,y)*L.s (x,y)

theorem nativeFixedSpin_firstLaw (S:Space)(Q:GlobalTwist S)(L:RegularVariation)
    (hEq:∀p∈Exterior,EquationsAt S.μ (L.fields (actualTargetBackground S Q)) p)
    (hAxis:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→L.s (x,y)=2*L.P (x,y)):
    surfaceGravityProfile S (0,0)*horizonAreaDifferential S L 0+
      surfaceGravityProfile S (Real.pi,0)*horizonAreaDifferential S L Real.pi=0:=by
  let F:=nativeRegularFields S Q
  let flux:=firstLawFlux S.μ F L Q.J
  have E:=actualTargetBackground_eq_regular S Q
  have div0:∀p∈Exterior,divergence S.μ flux p=0:=by
    intro p hp
    apply firstLawFlux_div_zero S.μ F L S.Λ Q.J hp
    · rw [←E]; exact actualTargetBackground_equations S Q hp
    · rw [←E]; exact hEq p hp
  have c0:ContDiff ℝ ∞ (flux 0):=firstLawFlux_smooth S.μ F L Q.J 0
  have c1:ContDiff ℝ ∞ (flux 1):=firstLawFlux_smooth S.μ F L Q.J 1
  have D:closedOrbitRect2=orbitRect (0:ℝ) Real.pi 0 Real.pi:=rfl
  have dc:Continuous (divergence S.μ flux):=by
    unfold divergence
    simp only [Fin.sum_univ_two]
    exact (regularVariation_d_smooth S.μ 0 c0).continuous.add
      (regularVariation_d_smooth S.μ 1 c1).continuous
  have divAll:∀p∈closedOrbitRect2,divergence S.μ flux p=0:=
    continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos
      dc.continuousOn continuous_const.continuousOn div0
  have I0:(∫p in closedOrbitRect2,divergence S.μ flux p)=0:=by
    calc _=∫p in closedOrbitRect2,(0:ℝ):=setIntegral_congr_fun
          (isCompact_Icc.prod isCompact_Icc).isClosed.measurableSet divAll
      _=0:=integral_zero _ _
  have X:=rect_integral_dxConformal_eq_boundary (U:=Set.univ) Real.pi_pos.le Real.pi_pos.le
      isOpen_univ (subset_univ _) (G:=flux 0) (c0.of_le (by simp)).contDiffOn
  have Y:=rect_integral_dyConformal_eq_boundary (U:=Set.univ) Real.pi_pos.le Real.pi_pos.le
      isOpen_univ (subset_univ _) (G:=flux 1) (c1.of_le (by simp)).contDiffOn
  rw [←D] at X Y
  have K:IsCompact closedOrbitRect2:=isCompact_Icc.prod isCompact_Icc
  have xc:Continuous (dxConformal (flux 0)):=
    ((c0.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous
  have yc:Continuous (dyConformal (flux 1)):=
    ((c1.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous
  have Xc:IntegrableOn (fun p=>S.μ⁻¹*dxConformal (flux 0) p) closedOrbitRect2:=
    (continuous_const.mul xc).continuousOn.integrableOn_compact K
  have Yc:IntegrableOn (dyConformal (flux 1)) closedOrbitRect2:=yc.continuousOn.integrableOn_compact K
  have ex:divergence S.μ flux=fun p=>S.μ⁻¹*dxConformal (flux 0) p+dyConformal (flux 1) p:=by
    funext p
    unfold divergence
    simp only [Fin.sum_univ_two,d0,d1]
  have Y0:(∫x in (0:ℝ)..Real.pi,flux 1 (x,Real.pi)-flux 1 (x,0))=0:=by
    calc _=∫x in (0:ℝ)..Real.pi,(0:ℝ):=by
          apply intervalIntegral.integral_congr
          intro x hx
          have H:x∈Icc (0:ℝ) Real.pi:=by simpa [uIcc_of_le Real.pi_pos.le] using hx
          change firstLawFlux S.μ F L Q.J 1 (x,Real.pi)-firstLawFlux S.μ F L Q.J 1 (x,0)=0
          rw [firstLawFlux_axis S.μ F L Q.J (by simp : Real.sin (x,Real.pi).2=0)
              (hAxis x H Real.pi (Or.inr rfl)),
            firstLawFlux_axis S.μ F L Q.J (by simp : Real.sin (x,0).2=0)
              (hAxis x H 0 (Or.inl rfl)),sub_self]
      _=0:=intervalIntegral.integral_zero
  have X0:(∫y in (0:ℝ)..Real.pi,flux 0 (Real.pi,y)-flux 0 (0,y))=
      (1/2:ℝ)*(surfaceGravityProfile S (Real.pi,0)*(∫y in (0:ℝ)..Real.pi,
        meridianDensity S (Real.pi,y)*L.s (Real.pi,y))+
      surfaceGravityProfile S (0,0)*(∫y in (0:ℝ)..Real.pi,meridianDensity S (0,y)*L.s (0,y))) := by
    have E0:(∫y in (0:ℝ)..Real.pi,flux 0 (Real.pi,y)-flux 0 (0,y))=
      ∫y in (0:ℝ)..Real.pi,((1/2:ℝ)*surfaceGravityProfile S (Real.pi,0))*
        (meridianDensity S (Real.pi,y)*L.s (Real.pi,y))+
      ((1/2:ℝ)*surfaceGravityProfile S (0,0))*(meridianDensity S (0,y)*L.s (0,y)):=by
      apply intervalIntegral.integral_congr
      intro y hy
      have H:y∈Icc (0:ℝ) Real.pi:=by simpa [uIcc_of_le Real.pi_pos.le] using hy
      change firstLawFlux S.μ F L Q.J 0 (Real.pi,y)-firstLawFlux S.μ F L Q.J 0 (0,y)=_
      rw [nativeFirstLawFlux_horizon L S Q (Or.inr rfl) H,nativeFirstLawFlux_horizon L S Q (Or.inl rfl) H,
        Real.cos_pi,Real.cos_zero]
      ring
    let Dens:=fun x y:ℝ=>meridianDensity S (x,y)*L.s (x,y)
    have denC(x:ℝ):Continuous (Dens x):=
      ((meridianDensity_smooth S).mul L.s_smooth |>.comp (contDiff_const.prodMk contDiff_id)).continuous
    have Iπ:IntervalIntegrable (fun y=>((1/2:ℝ)*surfaceGravityProfile S (Real.pi,0))*Dens Real.pi y) volume 0 Real.pi:=
      (continuous_const.mul (denC Real.pi)).intervalIntegrable _ _
    have Ileft:IntervalIntegrable (fun y=>((1/2:ℝ)*surfaceGravityProfile S (0,0))*Dens 0 y) volume 0 Real.pi:=
      (continuous_const.mul (denC 0)).intervalIntegrable _ _
    rw [E0,intervalIntegral.integral_add Iπ Ileft,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    ring
  rw [ex,integral_add Xc Yc,integral_const_mul,X,Y,Y0,add_zero,X0] at I0
  have H:= (mul_eq_zero.mp I0).resolve_left (inv_ne_zero S.μ_pos.ne')
  unfold horizonAreaDifferential
  linear_combination 4*Real.pi*H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
