/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularVariationBulk
import Mathlib.Tactic

/-! # The gauged linearized bulk identity

The three horizon trace equations are the actual scalar values
and linearized Jacobi normal derivative after two-ended conformal
gauge fixing. This module integrates the exact smooth current;
the construction of the gauge and of its boundary traces is
kept separate.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The two-ended gauge conditions on one horizon. The displacement
is measured inward at both ends; the separate cos x factor converts
physical x derivative to inward normal derivative. -/
structure HorizonGaugeTrace (S:Space)(L:RegularVariation)(x:ℝ)(D:ℝ→ℝ):Prop where
  smooth : ContDiff ℝ ∞ D
  s_zero : ∀y∈Icc (0:ℝ) Real.pi,L.s (x,y)=0
  v_value : ∀y∈Icc (0:ℝ) Real.pi,
    L.v (x,y)=surfaceGravityProfile S (x,0)*meridianDensity S (x,y)*D y
  normal : ∀y∈Icc (0:ℝ) Real.pi,
    meridianDensity S (x,y)*d S.μ 0 L.s (x,y)=Real.cos x*graphJacobiResidual S x D y

theorem nativeVariationFlux_gauged_horizon (S:Space)(Q:GlobalTwist S)(L:RegularVariation)
    {x y:ℝ}{D:ℝ→ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Icc 0 Real.pi)
    (h:HorizonGaugeTrace S L x D):
    regularVariationFlux S.μ (nativeRegularFields S Q) L Q.J 0 (x,y)=
      (1/2:ℝ)*Real.cos x*surfaceGravityProfile S (x,0)*graphJacobiResidual S x D y*D y:=by
  rw [nativeVariationFlux_horizon L S Q hx (h.s_zero y hy),h.v_value y hy]
  calc _=(1/2:ℝ)*surfaceGravityProfile S (x,0)*
      (meridianDensity S (x,y)*d S.μ 0 L.s (x,y))*D y:=by ring
    _=_:=by rw [h.normal y hy];ring

theorem integral_Jacobi_residual_test (S:Space)(x:ℝ){D:ℝ→ℝ}(hs:ContDiff ℝ ∞ D):
    (∫y in (0:ℝ)..Real.pi,graphJacobiResidual S x D y*D y)=horizonGraphIndex S x D:=by
  rw [←graphJacobiBilinear_eq_residual S x hs hs]
  unfold graphJacobiBilinear horizonGraphIndex graphJacobiWeight graphJacobiPotential
  apply intervalIntegral.integral_congr
  intro y _
  ring

theorem nativeGauge_bulk_integral (S:Space)(Q:GlobalTwist S)(L:RegularVariation)
    {D0 Dπ:ℝ→ℝ}(h0:HorizonGaugeTrace S L 0 D0)(hπ:HorizonGaugeTrace S L Real.pi Dπ)
    (hAxis:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→L.s (x,y)=2*L.P (x,y)):
    2*S.μ*(∫p in closedOrbitRect2,nativeVariationDiv L S Q p)+
      surfaceGravityProfile S (0,0)*horizonGraphIndex S 0 D0+
      surfaceGravityProfile S (Real.pi,0)*horizonGraphIndex S Real.pi Dπ=0:=by
  let F:=nativeRegularFields S Q
  let flux:=regularVariationFlux S.μ F L Q.J
  have c0:ContDiff ℝ ∞ (flux 0):=regularVariationFlux_smooth S.μ F L Q.J 0
  have c1:ContDiff ℝ ∞ (flux 1):=regularVariationFlux_smooth S.μ F L Q.J 1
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
  have ex:nativeVariationDiv L S Q=fun p=>S.μ⁻¹*dxConformal (flux 0) p+dyConformal (flux 1) p:=by
    funext p
    unfold nativeVariationDiv divergence
    simp only [Fin.sum_univ_two,d0,d1]
    rfl
  have Y0:(∫x in (0:ℝ)..Real.pi,flux 1 (x,Real.pi)-flux 1 (x,0))=0:=by
    calc _=∫x in (0:ℝ)..Real.pi,(0:ℝ):=by
          apply intervalIntegral.integral_congr
          intro x hx
          have H:x∈Icc (0:ℝ) Real.pi:=by simpa [uIcc_of_le Real.pi_pos.le] using hx
          change regularVariationFlux S.μ F L Q.J 1 (x,Real.pi)-
            regularVariationFlux S.μ F L Q.J 1 (x,0)=0
          rw [regularVariationFlux_axis S.μ F L Q.J (by simp : Real.sin (x,Real.pi).2=0)
            (hAxis x H Real.pi (Or.inr rfl)),regularVariationFlux_axis S.μ F L Q.J
            (by simp : Real.sin (x,0).2=0) (hAxis x H 0 (Or.inl rfl)),sub_self]
      _=0:=intervalIntegral.integral_zero
  have X0:(∫y in (0:ℝ)..Real.pi,flux 0 (Real.pi,y)-flux 0 (0,y))=
      -(1/2:ℝ)*(surfaceGravityProfile S (Real.pi,0)*horizonGraphIndex S Real.pi Dπ+
        surfaceGravityProfile S (0,0)*horizonGraphIndex S 0 D0):=by
    have E:(∫y in (0:ℝ)..Real.pi,flux 0 (Real.pi,y)-flux 0 (0,y))=
        ∫y in (0:ℝ)..Real.pi,(-(1/2:ℝ)*surfaceGravityProfile S (Real.pi,0))*
          (graphJacobiResidual S Real.pi Dπ y*Dπ y)+
          (-(1/2:ℝ)*surfaceGravityProfile S (0,0))*(graphJacobiResidual S 0 D0 y*D0 y):=by
      apply intervalIntegral.integral_congr
      intro y hy
      have H:y∈Icc (0:ℝ) Real.pi:=by simpa [uIcc_of_le Real.pi_pos.le] using hy
      change regularVariationFlux S.μ F L Q.J 0 (Real.pi,y)-regularVariationFlux S.μ F L Q.J 0 (0,y)=_
      rw [nativeVariationFlux_gauged_horizon S Q L (Or.inr rfl) H hπ,
        nativeVariationFlux_gauged_horizon S Q L (Or.inl rfl) H h0,Real.cos_pi,Real.cos_zero]
      ring
    have Iπ:IntervalIntegrable (fun y=>(-(1/2:ℝ)*surfaceGravityProfile S (Real.pi,0))*
        (graphJacobiResidual S Real.pi Dπ y*Dπ y)) volume 0 Real.pi:=
      (continuous_const.mul ((graphJacobiResidual_smooth S Real.pi hπ.smooth).continuous.mul
        hπ.smooth.continuous)).intervalIntegrable _ _
    have I0:IntervalIntegrable (fun y=>(-(1/2:ℝ)*surfaceGravityProfile S (0,0))*
        (graphJacobiResidual S 0 D0 y*D0 y)) volume 0 Real.pi:=
      (continuous_const.mul ((graphJacobiResidual_smooth S 0 h0.smooth).continuous.mul
        h0.smooth.continuous)).intervalIntegrable _ _
    rw [E,intervalIntegral.integral_add Iπ I0,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      integral_Jacobi_residual_test S Real.pi hπ.smooth,integral_Jacobi_residual_test S 0 h0.smooth]
    ring
  rw [ex,integral_add Xc Yc,integral_const_mul,X,Y,Y0,X0,add_zero]
  field_simp [S.μ_pos.ne']
  ring

/-- The true integral of the target-square density in the gauged
linearization. This equality has no boundary contributions from
the polar rods. -/
theorem nativeGauge_energy_identity (S:Space)(Q:GlobalTwist S)(L:RegularVariation)
    {D0 Dπ:ℝ→ℝ}(h0:HorizonGaugeTrace S L 0 D0)(hπ:HorizonGaugeTrace S L Real.pi Dπ)
    (hAxis:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→L.s (x,y)=2*L.P (x,y))
    (hEq:∀p∈Exterior,EquationsAt S.μ (L.fields (actualTargetBackground S Q)) p):
    2*S.μ*(∫p in Exterior,energyDensity S.μ (L.fields (actualTargetBackground S Q)) p)+
      surfaceGravityProfile S (0,0)*horizonGraphIndex S 0 D0+
      surfaceGravityProfile S (Real.pi,0)*horizonGraphIndex S Real.pi Dπ=0:=by
  have H:=nativeGauge_bulk_integral S Q L h0 hπ hAxis
  have E:(∫p in Exterior,energyDensity S.μ (L.fields (actualTargetBackground S Q)) p)=
      ∫p in closedOrbitRect2,nativeVariationDiv L S Q p:=by
    calc
      _=∫p in Exterior,nativeVariationDiv L S Q p:=by
        exact setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet
          (fun p hp=>(nativeVariation_div_energy L S Q hp (hEq p hp)).symm)
      _=_:=setIntegral_Ioo_prod_eq_orbitRect 0 Real.pi 0 Real.pi _
  rw [E]
  exact H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
