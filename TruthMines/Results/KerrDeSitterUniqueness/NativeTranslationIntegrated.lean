/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslationBoundary
public import TruthMines.Results.KerrDeSitterUniqueness.IntegralDivergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Integrated native translation square

The smooth flux extension permits integration on the actual closed
rectangle without losing any polar terms. The two horizon
contributions are the constant-test Jacobi forms with their
positive surface gravities. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeTranslationFields (S:Space)(T:GlobalTwist S):Fields:=
  translationFields S.μ (actualTargetBackground S T)

theorem nativeTranslation_equations (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:z∈Exterior):
    EquationsAt S.μ (nativeTranslationFields S T) z:=by
  let A:=actualTargetBackground S T
  let F:=nativeRegularFields S T
  let P:=d S.μ 0 A.p
  let Z:=targetB S.μ A 0
  let s:=d S.μ 0 A.q
  let v:=d S.μ 0 A.ρ
  have ho:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have ρs:ContDiffOn ℝ ∞ A.ρ Exterior:=F.rho_smooth.contDiffOn
  have ps:ContDiffOn ℝ ∞ A.p Exterior:=F.logAxial_smoothOn
  have qs:ContDiffOn ℝ ∞ A.q Exterior:=F.conformalLogField_smoothOn
  have Ys:ContDiffOn ℝ ∞ A.Y Exterior:=T.smooth.contDiffOn
  have r0:=ρs.contDiffAt (ho.mem_nhds hz)
  have p0:=ps.contDiffAt (ho.mem_nhds hz)
  have y0:=Ys.contDiffAt (ho.mem_nhds hz)
  have hρ:0<A.ρ z:=by
    change 0<(nativeRegularFields S T).rho z
    rw [nativeRegularFields_rho]
    exact mul_pos (U_pos S hz) (V_pos S hz)
  have H:=translation_directEquations S.μ A ho ρs ps qs Ys
    (fun q hq=>actualTargetBackground_equations S T hq) hz
  exact direct_to_covariant S.μ A hρ r0 p0 y0 (d_smoothAt S.μ 0 p0)
    (targetB_smoothAt S.μ A 0 p0 y0) (d_smoothAt S.μ 0 r0)
    (actualTargetBackground_equations S T hz) H

def nativeRegularTranslationDiv (S:Space)(T:GlobalTwist S)(p:OrbitPlane):ℝ:=
  divergence S.μ (regularTranslationFlux S.μ (nativeRegularFields S T) T.J) p

theorem nativeRegularTranslationDiv_continuous (S:Space)(T:GlobalTwist S):
    Continuous (nativeRegularTranslationDiv S T):=by
  have C (i:Fin 2):Continuous (d S.μ i (regularTranslationFlux S.μ (nativeRegularFields S T) T.J i)):=
    ((regularTranslationFlux_smooth S.μ (nativeRegularFields S T) T.J i).fderiv_right
      (m:=∞) (by simp) |>.clm_apply contDiff_const).continuous
  unfold nativeRegularTranslationDiv divergence
  simp only [Fin.sum_univ_two]
  exact (C 0).add (C 1)

theorem nativeTranslation_div_square (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:z∈Exterior):
    nativeRegularTranslationDiv S T z=energyDensity S.μ (nativeTranslationFields S T) z:=by
  let T':=nativeTranslationFields S T
  let A:=actualTargetBackground S T
  let F:=nativeRegularFields S T
  have ho:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have ρs:ContDiffAt ℝ ∞ A.ρ z:=F.rho_smooth.contDiffAt
  have ps:ContDiffAt ℝ ∞ A.p z:=F.logAxial_smoothOn.contDiffAt (ho.mem_nhds hz)
  have qs:ContDiffAt ℝ ∞ A.q z:=F.conformalLogField_smoothOn.contDiffAt (ho.mem_nhds hz)
  have Ys:ContDiffAt ℝ ∞ A.Y z:=T.smooth.contDiffAt
  have P0:ContDiffAt ℝ ∞ T'.P z:=d_smoothAt S.μ 0 ps
  have Z0:ContDiffAt ℝ ∞ T'.Z z:=targetB_smoothAt S.μ A 0 ps Ys
  have s0:ContDiffAt ℝ ∞ T'.s z:=d_smoothAt S.μ 0 qs
  have v0:ContDiffAt ℝ ∞ T'.v z:=d_smoothAt S.μ 0 ρs
  have hρ:0<T'.ρ z:=by
    change 0<(nativeRegularFields S T).rho z
    rw [nativeRegularFields_rho]
    exact mul_pos (U_pos S hz) (V_pos S hz)
  have H:=bulk_divergence_identity S.μ T' hρ (ρs.of_le (by simp)) (ps.of_le (by simp))
    (Ys.of_le (by simp)) (P0.of_le (by simp)) (Z0.of_le (by simp))
    (s0.of_le (by simp)) (v0.of_le (by simp)) (nativeTranslation_equations S T hz)
  change _=energyDensity S.μ T' z
  rw [←H]
  unfold nativeRegularTranslationDiv divergence
  apply Finset.sum_congr rfl
  intro i _
  apply d_local_eq S.μ i
  filter_upwards [ho.mem_nhds hz] with q hq
  rw [regularTranslationFlux_eq S.μ F S.Λ T.J i hq]
  change bulkFlux S.μ (translationFields S.μ (regularTargetBackground F S.Λ T.J)) i q=
    bulkFlux S.μ (translationFields S.μ (actualTargetBackground S T)) i q
  rw [actualTargetBackground_eq_regular]

theorem nativeRegularTranslationDiv_nonneg (S:Space)(T:GlobalTwist S)
    {z:OrbitPlane}(hz:z∈closedOrbitRect2):0≤nativeRegularTranslationDiv S T z:=by
  have H:Exterior⊆{p|0≤nativeRegularTranslationDiv S T p}:=by
    intro p hp
    change 0≤nativeRegularTranslationDiv S T p
    rw [nativeTranslation_div_square S T hp]
    apply energy_nonneg
    · change 0≤(nativeRegularFields S T).rho p
      rw [nativeRegularFields_rho]
      exact mul_nonneg (U_pos S hp).le (V_pos S hp).le
    · change 0≤targetPotential (actualTargetBackground S T) p
      unfold targetPotential actualTargetBackground
      exact mul_nonneg S.Λ_pos.le (Real.exp_nonneg _)
  have C:IsClosed {p|0≤nativeRegularTranslationDiv S T p}:=
    isClosed_le continuous_const (nativeRegularTranslationDiv_continuous S T)
  have E:=closure_minimal H C
  have eq:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  rw [eq] at E
  exact E hz

theorem graphIndex_constant_test (S:Space)(x:ℝ):
    horizonGraphIndex S x (fun _=>1)=∫y in (0:ℝ)..Real.pi,graphJacobiPotential S x y:=by
  unfold horizonGraphIndex graphJacobiPotential
  simp

/-- The exact integrated translation identity with physical modulus and
both genuine horizon surface gravities. -/
theorem nativeTranslation_integral (S:Space)(T:GlobalTwist S):
    2*S.μ*(∫p in closedOrbitRect2,nativeRegularTranslationDiv S T p)+
      surfaceGravityProfile S (0,0)*horizonGraphIndex S 0 (fun _=>1)+
      surfaceGravityProfile S (Real.pi,0)*horizonGraphIndex S Real.pi (fun _=>1)=0:=by
  let F:=nativeRegularFields S T
  let flux:=regularTranslationFlux S.μ F T.J
  have c0:ContDiff ℝ ∞ (flux 0):=regularTranslationFlux_smooth S.μ F T.J 0
  have c1:ContDiff ℝ ∞ (flux 1):=regularTranslationFlux_smooth S.μ F T.J 1
  have D:closedOrbitRect2=orbitRect (0:ℝ) Real.pi 0 Real.pi:=rfl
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
  have ex: nativeRegularTranslationDiv S T=
      fun p=>S.μ⁻¹*dxConformal (flux 0) p+dyConformal (flux 1) p:=by
    funext p
    unfold nativeRegularTranslationDiv divergence
    simp only [Fin.sum_univ_two,d0,d1]
    rfl
  have Y0: (∫x in (0:ℝ)..Real.pi,flux 1 (x,Real.pi)-flux 1 (x,0))=0:=by
    calc _=∫x in (0:ℝ)..Real.pi,(0:ℝ):=by
          apply intervalIntegral.integral_congr
          intro x hx
          have H:x∈Icc (0:ℝ) Real.pi:=by simpa [uIcc_of_le Real.pi_pos.le] using hx
          change regularTranslationFlux S.μ F T.J 1 (x,Real.pi)-
            regularTranslationFlux S.μ F T.J 1 (x,0)=0
          rw [nativeTranslationFlux_axis_all S T H (Or.inr rfl),
            nativeTranslationFlux_axis_all S T H (Or.inl rfl),sub_self]
      _=0:=intervalIntegral.integral_zero
  have X0:(∫y in (0:ℝ)..Real.pi,flux 0 (Real.pi,y)-flux 0 (0,y))=
      -(1/2:ℝ)*(surfaceGravityProfile S (Real.pi,0)*horizonGraphIndex S Real.pi (fun _=>1)+
        surfaceGravityProfile S (0,0)*horizonGraphIndex S 0 (fun _=>1)):=by
    rw [graphIndex_constant_test,graphIndex_constant_test]
    have E:(∫y in (0:ℝ)..Real.pi,flux 0 (Real.pi,y)-flux 0 (0,y))=
        ∫y in (0:ℝ)..Real.pi,(-(1/2:ℝ)*surfaceGravityProfile S (Real.pi,0))*graphJacobiPotential S Real.pi y+
          (-(1/2:ℝ)*surfaceGravityProfile S (0,0))*graphJacobiPotential S 0 y:=by
      apply intervalIntegral.integral_congr
      intro y hy
      have H:y∈Icc (0:ℝ) Real.pi:=by simpa [uIcc_of_le Real.pi_pos.le] using hy
      change regularTranslationFlux S.μ F T.J 0 (Real.pi,y)-regularTranslationFlux S.μ F T.J 0 (0,y)=_
      rw [nativeTranslationFlux_horizon S T (Or.inr rfl) H,nativeTranslationFlux_horizon S T (Or.inl rfl) H,
        Real.cos_pi,Real.cos_zero]
      ring
    have Iπ:IntervalIntegrable (fun y=>(-(1/2:ℝ)*surfaceGravityProfile S (Real.pi,0))*graphJacobiPotential S Real.pi y) volume 0 Real.pi:=
      (continuous_const.mul (graphJacobiPotential_smooth S Real.pi).continuous).intervalIntegrable _ _
    have I0:IntervalIntegrable (fun y=>(-(1/2:ℝ)*surfaceGravityProfile S (0,0))*graphJacobiPotential S 0 y) volume 0 Real.pi:=
      (continuous_const.mul (graphJacobiPotential_smooth S 0).continuous).intervalIntegrable _ _
    rw [E,intervalIntegral.integral_add Iπ I0,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    ring
  rw [ex,integral_add Xc Yc,integral_const_mul,X,Y,Y0,X0,add_zero]
  field_simp [S.μ_pos.ne']
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
