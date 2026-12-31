/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonJacobiPositiveKernel
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonDisplacementODE
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAreaSector
import Mathlib.Tactic

/-! # Elimination of both horizon displacement traces

The unstable horizon admits no nonzero sign-definite null Jacobi
field. The remaining trace is eliminated by the genuine Green
identity with the positive Einstein radius. Its only scalar
kernel thereafter is the constant radius rescaling.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem graphJacobiResidual_neg (S:Space)(x:ℝ){D:ℝ→ℝ}(ds:ContDiff ℝ ∞ D)(y:ℝ):
    graphJacobiResidual S x (fun t=> -D t) y= -graphJacobiResidual S x D y:=by
  unfold graphJacobiResidual
  have hd(t:ℝ):deriv (fun t=> -D t) t= -deriv D t:=((ds.differentiable (by simp) t).hasDerivAt.neg).deriv
  simp_rw [hd,mul_neg]
  have ds':ContDiff ℝ ∞ (deriv D):=(contDiff_infty_iff_deriv.mp ds).2
  have E:deriv (fun t=> -(graphJacobiWeight S x t*deriv D t)) y=
      -deriv (fun t=>graphJacobiWeight S x t*deriv D t) y:=
    ((((graphJacobiWeight_smooth S x).mul ds').differentiable (by simp) y).hasDerivAt.neg).deriv
  rw [E]
  ring

theorem unstable_displacement_zero (S:Space)(Q:GlobalTwist S)(x:ℝ){D:ℝ→ℝ}
    (ds:ContDiff ℝ ∞ D)(hn:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (x,y)≠0)
    (htrace:HorizonTwistNormalTrace S Q x D)
    (hker:∀y∈Icc (0:ℝ) Real.pi,graphJacobiResidual S x D y=0)
    (hneg:horizonGraphIndex S x (fun _=>1)<0):
    ∀y∈Icc (0:ℝ) Real.pi,D y=0:=by
  have E:∀y∈Ioo (0:ℝ) Real.pi,D y=0:=by
    rcases horizonDisplacement_sign S Q x ds hn htrace with hz|hp|hm
    · exact hz
    · exact False.elim ((not_lt_of_ge (positiveJacobi_constantIndex_nonneg S x ds hp hker)) hneg)
    · have H:0≤horizonGraphIndex S x (fun _=>1):=
        positiveJacobi_constantIndex_nonneg S x ds.neg (fun y hy=>neg_pos.mpr (hm y hy))
          (fun y hy=>by rw [graphJacobiResidual_neg S x ds y,hker y hy,neg_zero])
      exact False.elim ((not_lt_of_ge H) hneg)
  have H:EqOn D (fun _=>0) (Ioo (0:ℝ) Real.pi):=E
  have EE:=H.closure ds.continuous continuous_const
  rw [closure_Ioo Real.pi_pos.ne] at EE
  exact EE

theorem positiveDensity_displacement_integral (S:Space)(x:ℝ){D:ℝ→ℝ}
    (ds:ContDiff ℝ ∞ D)(hp:∀y∈Ioo (0:ℝ) Real.pi,0<D y):
    0<∫y in (0:ℝ)..Real.pi,(meridianDensity S (x,y))^2*D y:=by
  have Hc:Continuous (fun y=>(meridianDensity S (x,y))^2*D y):=
    (((meridianDensity_smooth S).comp (contDiff_const.prodMk contDiff_id)).continuous.pow 2).mul ds.continuous
  have Dnn:∀y∈Icc (0:ℝ) Real.pi,0≤D y:=by
    have H:∀y∈closure (Ioo (0:ℝ) Real.pi),0≤D y:=
      closure_minimal (show Ioo (0:ℝ) Real.pi⊆D ⁻¹' Ici 0 from fun y hy=>(hp y hy).le)
        (isClosed_Ici.preimage ds.continuous)
    rwa [closure_Ioo Real.pi_pos.ne] at H
  apply intervalIntegral.integral_pos Real.pi_pos Hc.continuousOn
  · exact fun y hy=>mul_nonneg (sq_nonneg _) (Dnn y (Ioc_subset_Icc_self hy))
  · refine ⟨Real.pi/2,⟨(half_pos Real.pi_pos).le,(half_lt_self Real.pi_pos).le⟩,?_⟩
    have W:0<meridianDensity S (x,Real.pi/2):=by
      unfold meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
      rw [Real.sin_pi_div_two,one_mul]
      exact mul_pos (vProfile_pos S _) (Real.exp_pos _)
    exact mul_pos (sq_pos_of_pos W) (hp _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩)

theorem displacement_zero_of_weighted_integral (S:Space)(Q:GlobalTwist S)(x:ℝ){D:ℝ→ℝ}
    (ds:ContDiff ℝ ∞ D)(hn:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (x,y)≠0)
    (htrace:HorizonTwistNormalTrace S Q x D)
    (hInt:(∫y in (0:ℝ)..Real.pi,(meridianDensity S (x,y))^2*D y)=0):
    ∀y∈Icc (0:ℝ) Real.pi,D y=0:=by
  have H:∀y∈Ioo (0:ℝ) Real.pi,D y=0:=by
    rcases horizonDisplacement_sign S Q x ds hn htrace with hz|hp|hm
    · exact hz
    · exact False.elim ((ne_of_gt (positiveDensity_displacement_integral S x ds hp)) hInt)
    · have P:=positiveDensity_displacement_integral S x ds.neg (fun y hy=>neg_pos.mpr (hm y hy))
      simp_rw [mul_neg,intervalIntegral.integral_neg,hInt,neg_zero] at P
      exact False.elim ((lt_irrefl (0:ℝ)) P)
  have E:EqOn D (fun _=>0) (Ioo (0:ℝ) Real.pi):=H
  have EE:=E.closure ds.continuous continuous_const
  rw [closure_Ioo Real.pi_pos.ne] at EE
  exact EE

theorem nativeRadiusGreen_horizon (S:Space)(Q:GlobalTwist S)(L:RegularVariation)
    {x y:ℝ}{D:ℝ→ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Icc (0:ℝ) Real.pi)
    (h:HorizonGaugeTrace S L x D):
    radiusGreenFlux S.μ (nativeRegularFields S Q).rho L.v 0 (x,y)=
      -Real.cos x*(surfaceGravityProfile S (x,0))^2*(meridianDensity S (x,y))^2*D y:=by
  let F:=nativeRegularFields S Q
  have z:Real.sin x=0:=by rcases hx with H|H <;> simp [H]
  have r0:F.rho (x,y)=0:=by simp [RegularTrialFields.rho,RegularTrialFields.H,z]
  have dρ:=nativeTranslationV_horizon S Q hx hy
  change d S.μ 0 F.rho (x,y)=_ at dρ
  change radiusGreenFlux S.μ F.rho L.v 0 (x,y)=_
  unfold radiusGreenFlux
  rw [r0,h.v_value y hy,dρ]
  ring

theorem nativeGauge_radius_boundary_balance (S:Space)(Q:GlobalTwist S)(L:RegularVariation)
    {D0 Dπ:ℝ→ℝ}(h0:HorizonGaugeTrace S L 0 D0)(hπ:HorizonGaugeTrace S L Real.pi Dπ)
    (hTarget:∀p∈Exterior,L.P p=0∧L.s p=0)
    (hEq:∀p∈Exterior,EquationsAt S.μ (L.fields (actualTargetBackground S Q)) p):
    (surfaceGravityProfile S (0,0))^2*(∫y in (0:ℝ)..Real.pi,(meridianDensity S (0,y))^2*D0 y)+
    (surfaceGravityProfile S (Real.pi,0))^2*(∫y in (0:ℝ)..Real.pi,(meridianDensity S (Real.pi,y))^2*Dπ y)=0:=by
  let F:=nativeRegularFields S Q
  let V:=L.fields (actualTargetBackground S Q)
  let G:=radiusGreenFlux S.μ F.rho L.v
  have Gs(i:Fin 2):ContDiff ℝ ∞ (G i):=radiusGreenFlux_smooth S.μ F.rho_smooth L.v_smooth i
  have div0(p:OrbitPlane)(hp:p∈Exterior):divergence S.μ G p=0:=by
    rw [radiusGreen_div S.μ F.rho_smooth L.v_smooth]
    have R:= (actualTargetBackground_equations S Q hp).1
    have E:= (hEq p hp).2.2.2
    change laplacian S.μ F.rho p+2*V.Λpot p*F.rho p=0 at R
    change laplacian S.μ L.v p+2*V.Λpot p*L.v p= -4*V.Λpot p*F.rho p*(L.s p-L.P p) at E
    rw [(hTarget p hp).1,(hTarget p hp).2,sub_self,mul_zero] at E
    linear_combination F.rho p*E-L.v p*R
  have dc:Continuous (divergence S.μ G):=by
    unfold divergence
    simp only [Fin.sum_univ_two]
    exact (regularVariation_d_smooth S.μ 0 (Gs 0)).continuous.add
      (regularVariation_d_smooth S.μ 1 (Gs 1)).continuous
  have dAll:∀p∈closedOrbitRect2,divergence S.μ G p=0:=
    continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos dc.continuousOn
      continuous_const.continuousOn div0
  have I0:(∫p in closedOrbitRect2,divergence S.μ G p)=0:=by
    calc
      _=∫p in closedOrbitRect2,(0:ℝ):=by
        exact setIntegral_congr_fun (isCompact_Icc.prod isCompact_Icc).isClosed.measurableSet dAll
      _=0:=integral_zero _ _
  have Y:(∫x in (0:ℝ)..Real.pi,G 1 (x,Real.pi)-G 1 (x,0))=0:=by
    calc _=∫x in (0:ℝ)..Real.pi,(0:ℝ):=by
          apply intervalIntegral.integral_congr
          intro x _
          change radiusGreenFlux S.μ F.rho L.v 1 (x,Real.pi)-
            radiusGreenFlux S.μ F.rho L.v 1 (x,0)=0
          simp [radiusGreenFlux,RegularTrialFields.rho,RegularVariation.v]
      _=0:=intervalIntegral.integral_zero
  have X:(∫y in (0:ℝ)..Real.pi,G 0 (Real.pi,y)-G 0 (0,y))=
      (surfaceGravityProfile S (Real.pi,0))^2*(∫y in (0:ℝ)..Real.pi,(meridianDensity S (Real.pi,y))^2*Dπ y)+
      (surfaceGravityProfile S (0,0))^2*(∫y in (0:ℝ)..Real.pi,(meridianDensity S (0,y))^2*D0 y):=by
    have E:(∫y in (0:ℝ)..Real.pi,G 0 (Real.pi,y)-G 0 (0,y))=
        ∫y in (0:ℝ)..Real.pi,(surfaceGravityProfile S (Real.pi,0))^2*
          ((meridianDensity S (Real.pi,y))^2*Dπ y)+
          (surfaceGravityProfile S (0,0))^2*((meridianDensity S (0,y))^2*D0 y):=by
      apply intervalIntegral.integral_congr
      intro y hy
      have H:y∈Icc (0:ℝ) Real.pi:=by simpa [uIcc_of_le Real.pi_pos.le] using hy
      change radiusGreenFlux S.μ F.rho L.v 0 (Real.pi,y)-
        radiusGreenFlux S.μ F.rho L.v 0 (0,y)=_
      rw [nativeRadiusGreen_horizon S Q L (Or.inr rfl) H hπ,nativeRadiusGreen_horizon S Q L (Or.inl rfl) H h0,
        Real.cos_pi,Real.cos_zero]
      ring
    have Iπ:IntervalIntegrable (fun y=>(surfaceGravityProfile S (Real.pi,0))^2*
        ((meridianDensity S (Real.pi,y))^2*Dπ y)) volume 0 Real.pi:=
      (continuous_const.mul (((meridianDensity_smooth S).comp (contDiff_const.prodMk contDiff_id)).continuous.pow 2
        |>.mul hπ.smooth.continuous)).intervalIntegrable _ _
    have Ileft:IntervalIntegrable (fun y=>(surfaceGravityProfile S (0,0))^2*
        ((meridianDensity S (0,y))^2*D0 y)) volume 0 Real.pi:=
      (continuous_const.mul (((meridianDensity_smooth S).comp (contDiff_const.prodMk contDiff_id)).continuous.pow 2
        |>.mul h0.smooth.continuous)).intervalIntegrable _ _
    rw [E,intervalIntegral.integral_add Iπ Ileft,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rw [integral_divergence_boundary S.μ G Gs,X,Y,add_zero] at I0
  have H: (surfaceGravityProfile S (Real.pi,0))^2*(∫y in (0:ℝ)..Real.pi,(meridianDensity S (Real.pi,y))^2*Dπ y)+
      (surfaceGravityProfile S (0,0))^2*(∫y in (0:ℝ)..Real.pi,(meridianDensity S (0,y))^2*D0 y)=0:=
    (mul_eq_zero.mp I0).resolve_left (inv_ne_zero S.μ_pos.ne')
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
