/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFrozenVariationalDecay
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCampanatoRepresentative
import Mathlib.Tactic

/-! # Actual Hölder data in the scalar frozen-ball recurrence

Restrict the genuine weak equation to each ball contained in the
original domain, and estimate the coefficient and forcing errors
from their actual Hölder inequalities. This is the input to
Ambrosio §10.3 and §10.5, not an assumed gradient bound. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.Campanato

namespace TruthMines.Results.KerrDeSitterUniqueness.FrozenComparison

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem test_gradient_integral_global {S V:Set E3}{φ:E3→ℝ}
    (hV:V⊆S)(hφ:IsSmoothTestOn V φ)(g:Fin 3→E3→ℝ):
    (∫z in S,∑i:Fin 3,g i z*partialDeriv i φ z)=
      ∫z,∑i:Fin 3,g i z*partialDeriv i φ z:=by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  apply Finset.sum_eq_zero
  intro i _
  rw [(hφ.partialDeriv_test i).eq_zero_of_notMem (fun h=>hz (hV h)),mul_zero]

private theorem holder_closedBall_forcing_bound {U:Set E3}{x:E3}{r α:ℝ}(hr:0<r)(hα:0<α)
    (hsub:closedBall x r⊆U)(f:E3→E3)(B:ℝ≥0)
    (hf:MemLp f 2 (volume.restrict (closedBall x r)))
    (hF:HolderOnWith B ⟨α,hα.le⟩ f U):
    (∫z in closedBall x r,‖f z-f x‖^2)≤
      (4*Real.pi/3)*(B:ℝ)^2*r^(3+2*α):=by
  let μ:=volume.restrict (closedBall x r)
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hi:Integrable (fun z=>‖f z-f x‖^2) μ:=
    (hf.sub (memLp_const _)).norm.integrable_sq
  have H:(∫z,‖f z-f x‖^2 ∂μ)≤∫_,((B:ℝ)*r^α)^2 ∂μ:=by
    apply integral_mono_ae hi (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    have h:=hF.dist_le_of_le (hsub hz) (hsub (mem_closedBall_self hr.le)) (mem_closedBall.mp hz)
    rw [dist_eq_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hvol:volume.real (closedBall x r)=(4*Real.pi/3)*r^3:=by
    rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal (by positivity)]
    ring
  calc
    _≤∫_,((B:ℝ)*r^α)^2 ∂μ:=H
    _=volume.real (closedBall x r)*((B:ℝ)*r^α)^2:=by
      rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    _=_:=by
      rw [hvol,mul_pow,←Real.rpow_natCast (r^α) 2,←Real.rpow_mul hr.le,
        Real.rpow_add hr,show α*(↑(2:ℕ):ℝ)=2*α by norm_num;ring]
      have h3:r^(3:ℝ)=r^3:=by rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
      rw [h3]
      ring

set_option maxHeartbeats 500000 in
/-- On every actual closed ball in the original weak domain,
the previous frozen recurrence has the explicit Hölder-data
error (unit three-ball volume, squared Hölder constants).
Both the ordinary total energy and the mean oscillation are
returned, with a common constant independent of the data. -/
theorem scalar_frozen_holder_ball_decay_three:
    ∃C≥0,∀(U:Set E3){α lam M:ℝ}(hα:0<α),0<lam→0≤M→
      ∀(a:E3→ℝ)(u:E3→ℝ)(Du F:Fin 3→E3→ℝ)(A B:ℝ≥0),
      AEStronglyMeasurable a (volume.restrict U)→
      (∀z∈U,|a z|≤M)→(∀z∈U,lam≤a z)→
      HolderOnWith A ⟨α,hα.le⟩ a U→
      HolderOnWith B ⟨α,hα.le⟩ (weakGradientVector3 F) U→
      HasH1GradOn U u Du→(∀i,MemLp (F i) 2 (volume.restrict U))→
      (∀φ:E3→ℝ,IsSmoothTestOn U φ→
        (∫z in U,∑i:Fin 3,a z*Du i z*partialDeriv i φ z)=
          ∫z in U,∑i:Fin 3,F i z*partialDeriv i φ z)→
      ∀(x:E3){r:ℝ},0<r→closedBall x r⊆U→
      let d:=weakGradientVector3 Du
      let J:ℝ:=(4*Real.pi/3)*(B:ℝ)^2*r^(3+2*α)+
        (A:ℝ)^2*r^(2*α)*(∫z in closedBall x r,‖d z‖^2)
      ∀ρ:ℝ,0<ρ→ρ≤r→
        (∫z in closedBall x ρ,‖d z‖^2)≤
          4*C*(ρ/r)^3*(∫z in closedBall x r,‖d z‖^2)+(8*C+4)/lam^2*J ∧
        ballL2Oscillation d x ρ≤4*C*(ρ/r)^5*ballL2Oscillation d x r+(8*C+4)/lam^2*J:=by
  obtain ⟨C,hC,H⟩:=scalar_frozen_variational_decay_three
  refine ⟨C,hC,?_⟩
  intro U α lam M hα hlam hM a u Du F A B ha hab hla hA hB hu hF hweak x r hr hsub d J ρ hρ hρr
  have hxU:=hsub (mem_closedBall_self hr.le)
  have hball:ball x r⊆U:=ball_subset_closedBall.trans hsub
  have hweak' (φ:E3→ℝ)(hφ:IsSmoothTestOn (ball x r) φ):
      (∫z in ball x r,∑i:Fin 3,a z*Du i z*partialDeriv i φ z)=
        ∫z in ball x r,∑i:Fin 3,F i z*partialDeriv i φ z:=by
    have H0:=hweak φ (hφ.mono hball)
    rw [test_gradient_integral_global hball hφ (fun i z=>a z*Du i z),
      test_gradient_integral_global hball hφ F] at H0
    rw [test_gradient_integral_global (Subset.rfl) hφ (fun i z=>a z*Du i z),
      test_gradient_integral_global (Subset.rfl) hφ F]
    exact H0
  let ω:ℝ:=(A:ℝ)*r^α
  have hω:0≤ω:=by dsimp [ω];positivity
  have hmod:∀z∈ball x r,|a x-a z|≤ω:=by
    intro z hz
    have H0:=hA.dist_le_of_le hxU (hball hz) (show dist x z≤r by rw [dist_comm];exact (mem_ball.mp hz).le)
    change |a x-a z|≤(A:ℝ)*r^α
    change dist (a x) (a z)≤(A:ℝ)*r^α at H0
    exact (by simpa only [Real.dist_eq] using H0)
  obtain ⟨hd,H0⟩:=H x hr hlam hω hM a
    (ha.mono_measure (Measure.restrict_mono hball le_rfl))
    (fun z hz=>hab z (hball hz)) (hla x hxU) hmod u Du F
    (hu.mono hball) (fun i=>(hF i).mono_measure (Measure.restrict_mono hball le_rfl)) hweak'
  let f:=weakGradientVector3 F
  have hf:MemLp f 2 (volume.restrict (closedBall x r)):=
    (weakGradientVector3_memLp hF).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hFosc:=holder_closedBall_forcing_bound hr hα hsub f B hf hB
  have hω2:ω^2=(A:ℝ)^2*r^(2*α):=by
    dsimp [ω]
    rw [mul_pow,←Real.rpow_natCast (r^α) 2,←Real.rpow_mul hr.le,show α*(↑(2:ℕ):ℝ)=2*α by norm_num;ring]
  have hJ:(∫z in closedBall x r,‖f z-f x‖^2)+ω^2*(∫z in closedBall x r,‖d z‖^2)≤J:=by
    rw [hω2]
    exact add_le_add hFosc le_rfl
  have hJ' :=mul_le_mul_of_nonneg_left hJ (show 0≤(8*C+4)/lam^2 by positivity)
  have hD:=H0 ρ hρ hρr
  exact ⟨hD.1.trans (add_le_add le_rfl hJ'),hD.2.trans (add_le_add le_rfl hJ')⟩

end TruthMines.Results.KerrDeSitterUniqueness.FrozenComparison
end
