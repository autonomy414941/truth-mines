/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularUniformInputs
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxialFlatKernelMasses
import Mathlib.Tactic

/-! # Actual smaller scale inside an admitted near-axis patch

Use the radius R=4r. The unchanged smooth raw logarithm and twist are
composed with dilation by 1/4; the second-order sources carry the
factor 1/16. The real meridional moments on B3 follow from the larger
admitted B1, with true zero extensions for the Newton inputs. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def quarterAngularPull {n:ℕ}(f:EuclideanSpace ℝ (Fin n)→ℝ)(z:EuclideanSpace ℝ (Fin n)):ℝ:=
  f ((1/4:ℝ)•z)

def quarterAngularSource {n:ℕ}(f:EuclideanSpace ℝ (Fin n)→ℝ)(z:EuclideanSpace ℝ (Fin n)):ℝ:=
  (1/16:ℝ)*f ((1/4:ℝ)•z)

def angularMeridianBall (i:Bool)(s:ℝ):Set E₂ :=
  ball 0 s∩{z|i=true → 0≤z 0}

theorem angularMeridianBall_measurable (i:Bool)(s:ℝ):MeasurableSet (angularMeridianBall i s):=by
  cases i
  · simpa [angularMeridianBall] using (measurableSet_ball : MeasurableSet (ball (0:E₂) s))
  · simpa [angularMeridianBall] using (measurableSet_ball.inter
      (isClosed_le continuous_const (EuclideanSpace.proj (0:Fin 2)).continuous).measurableSet :
      MeasurableSet (ball (0:E₂) s∩{z:E₂|0≤z 0}))

theorem quarterAngular_ball {n:ℕ}{z:EuclideanSpace ℝ (Fin n)}(hz:z∈ball 0 4):
    (1/4:ℝ)•z∈ball 0 1:=by
  rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/4:ℝ))]
  linarith [mem_ball_zero_iff.mp hz]

theorem quarterAngular_meridian (i:Bool){z:E₂}(hz:z∈angularMeridianBall i 3):
    (1/4:ℝ)•z∈nearAngularUnitMeridian i:=by
  refine ⟨quarterAngular_ball (ball_subset_ball (by norm_num) hz.1),?_⟩
  intro h
  exact mul_nonneg (by norm_num) (hz.2 h)

theorem quarterAngular_log_grad_norm {n:ℕ}{q:EuclideanSpace ℝ (Fin n)→ℝ}{z:EuclideanSpace ℝ (Fin n)}
    (qs:ContDiff ℝ ∞ q)(hp:0<q ((1/4:ℝ)•z)):
    ‖fderiv ℝ (fun x=>Real.log (quarterAngularPull q x)) z‖=
      (1/4:ℝ)*‖fderiv ℝ (fun x=>Real.log (q x)) ((1/4:ℝ)•z)‖:=by
  let τ:ℝ:=1/4
  have H:HasFDerivAt (fun x:EuclideanSpace ℝ (Fin n)=>τ•x) (τ•ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z:=
    (τ•ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt
  have hd:DifferentiableAt ℝ (fun x=>Real.log (q x)) (τ•z):=
    ((qs.differentiable (by simp) _).hasFDerivAt.log hp.ne').differentiableAt
  have J:HasFDerivAt (fun x=>Real.log (quarterAngularPull q x))
      (τ•fderiv ℝ (fun x=>Real.log (q x)) (τ•z)) z:=by
    have G:=hd.hasFDerivAt.comp z H
    have E: (fderiv ℝ (fun x=>Real.log (q x)) (τ•z)).comp (τ•ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))=
        τ•fderiv ℝ (fun x=>Real.log (q x)) (τ•z):=by
      ext x; simp
    rw [E] at G
    exact G
  rw [J.fderiv,norm_smul,Real.norm_of_nonneg (show 0≤τ by norm_num)]

def quarterAngularB (i:Bool)(q:E₂→ℝ):E₂→ℝ:=
  (angularMeridianBall i 3).indicator (fun z=>‖fderiv ℝ (fun x=>Real.log (quarterAngularPull q x)) z‖)

def quarterAngularV (i:Bool)(Q:E₂→ℝ):E₂→ℝ:=
  (angularMeridianBall i 3).indicator (fun z=>|quarterAngularSource Q z|)

private theorem flatPotentialMomentFive_indicator {D:Set E₂}(hD:MeasurableSet D)
    {F:E₂→ℝ}(hF:∀z,0≤F z)(hI:IntegrableOn (fun z=>(F z)^5) D):
    flatPotentialMomentFive (D.indicator F)=ENNReal.ofReal (∫z in D,(F z)^5):=by
  have E(z:E₂):(ENNReal.ofReal (D.indicator F z))^(5:ℝ)=D.indicator (fun z=>ENNReal.ofReal ((F z)^5)) z:=by
    by_cases hz:z∈D
    · rw [indicator_of_mem hz,indicator_of_mem hz,ENNReal.ofReal_rpow_of_nonneg (hF z) (by norm_num)]
      norm_num
    · simp [hz,ENNReal.zero_rpow_of_pos (by norm_num : 0<(5:ℝ))]
  unfold flatPotentialMomentFive
  simp_rw [E]
  rw [lintegral_indicator hD,←ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall fun z=>pow_nonneg (hF z) _)]

/-- Genuine fifth moment of the zero-extended smaller-scale slope. -/
theorem quarterAngularB_moment (i:Bool){q:E₂→ℝ}{Nb:ℝ}
    (qs:ContDiff ℝ ∞ q)(hp:∀z∈nearAngularUnitMeridian i,0<q z)
    (hI:IntegrableOn (fun z=>‖fderiv ℝ (fun x=>Real.log (q x)) z‖^5) (nearAngularUnitMeridian i))
    (hN:(∫z in nearAngularUnitMeridian i,‖fderiv ℝ (fun x=>Real.log (q x)) z‖^5)≤Nb):
    Measurable (quarterAngularB i q) ∧ (∀z,0≤quarterAngularB i q z) ∧
    flatPotentialMomentFive (quarterAngularB i q)≤ENNReal.ofReal (Nb/64) :=by
  let D:=angularMeridianBall i 3
  let F:=fun z=>‖fderiv ℝ (fun x=>Real.log (q x)) z‖^5
  let G:=fun z=>‖fderiv ℝ (fun x=>Real.log (quarterAngularPull q x)) z‖
  have hD:=angularMeridianBall_measurable i 3
  have hGm:Measurable G:=(measurable_fderiv ℝ _).norm
  have hG0(z:E₂):0≤G z:=norm_nonneg _
  have Eq:EqOn (fun z=>(G z)^5) (fun z=>(1/4:ℝ)^5*F ((1/4:ℝ)•z)) D:=by
    intro z hz
    change ‖fderiv ℝ (fun x=>Real.log (quarterAngularPull q x)) z‖^5=_
    rw [quarterAngular_log_grad_norm qs (hp _ (quarterAngular_meridian i hz)),mul_pow]
  obtain ⟨HI,HB⟩:=scaledMeridian_integral_le (by norm_num : 0<(1/4:ℝ))
    (MeasurableEquiv.refl E₂) (MeasurePreserving.id volume)
    hD (nearAngularUnitMeridian_measurable i) F (fun z=>pow_nonneg (norm_nonneg _) _) hI
    (fun _ hz=>quarterAngular_meridian i hz)
  have HIt:IntegrableOn (fun z=>(1/4:ℝ)^5*F ((1/4:ℝ)•z)) D:=HI.const_mul _
  have hI':IntegrableOn (fun z=>(G z)^5) D:=HIt.congr_fun Eq.symm hD
  have hM:(∫z in D,(G z)^5)≤Nb/64:=by
    rw [setIntegral_congr_fun hD Eq,integral_const_mul]
    calc
      _≤(1/4:ℝ)^5*(((1/4:ℝ)^2)⁻¹*(∫z in nearAngularUnitMeridian i,F z)):=
        mul_le_mul_of_nonneg_left HB (by norm_num)
      _=(1/64:ℝ)*(∫z in nearAngularUnitMeridian i,F z):=by ring
      _≤Nb/64:=by linarith
  refine ⟨hGm.indicator hD,fun z=>?_,?_⟩
  · unfold quarterAngularB
    exact indicator_nonneg (fun z _=>norm_nonneg _) z
  · change flatPotentialMomentFive (D.indicator G)≤_
    rw [flatPotentialMomentFive_indicator hD hG0 hI']
    exact ENNReal.ofReal_le_ofReal hM

/-- Genuine three-halves moment of the zero-extended smaller-scale
potential, plus a finite per-field cap on its compact containing disk. -/
theorem quarterAngularV_moment (i:Bool){Q:E₂→ℝ}{NQ:ℝ}
    (Qc:Continuous Q)
    (hI:IntegrableOn (fun z=>|Q z|^(3/2:ℝ)) (nearAngularUnitMeridian i))
    (hN:(∫z in nearAngularUnitMeridian i,|Q z|^(3/2:ℝ))≤NQ):
    Measurable (quarterAngularV i Q) ∧ (∀z,0≤quarterAngularV i Q z) ∧
    flatPotentialMomentThreeHalves (quarterAngularV i Q)≤ENNReal.ofReal (NQ/4) ∧
    ∃K≥0,∀z,quarterAngularV i Q z≤K:=by
  let D:=angularMeridianBall i 3
  let F:=fun z=>|Q z|^(3/2:ℝ)
  let G:=fun z=>|quarterAngularSource Q z|
  have hD:=angularMeridianBall_measurable i 3
  have hGc:Continuous G:=by
    change Continuous (fun x:E₂=>|(1/16:ℝ)*Q ((1/4:ℝ)•x)|)
    exact (continuous_const.mul (Qc.comp (continuous_id.const_smul (1/4:ℝ)))).abs
  have hG0(z:E₂):0≤G z:=abs_nonneg _
  have Eq:EqOn (fun z=>(G z)^(3/2:ℝ)) (fun z=>(1/64:ℝ)*F ((1/4:ℝ)•z)) D:=by
    intro z hz
    change |(1/16:ℝ)*Q ((1/4:ℝ)•z)|^(3/2:ℝ)=(1/64:ℝ)*F ((1/4:ℝ)•z)
    rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(1/16:ℝ)),Real.mul_rpow (by norm_num) (abs_nonneg _)]
    have E:((1/16:ℝ))^(3/2:ℝ)=1/64:=by
      rw [show (1/16:ℝ)=(1/4:ℝ)^2 by norm_num,←Real.rpow_natCast,
        ←Real.rpow_mul (by norm_num : 0≤(1/4:ℝ))]
      norm_num
    rw [E]
  obtain ⟨HI,HB⟩:=scaledMeridian_integral_le (by norm_num : 0<(1/4:ℝ))
    (MeasurableEquiv.refl E₂) (MeasurePreserving.id volume) hD (nearAngularUnitMeridian_measurable i)
    F (fun z=>Real.rpow_nonneg (abs_nonneg _) _) hI (fun _ hz=>quarterAngular_meridian i hz)
  have HIt:IntegrableOn (fun z=>(1/64:ℝ)*F ((1/4:ℝ)•z)) D:=HI.const_mul _
  have hI':IntegrableOn (fun z=>(G z)^(3/2:ℝ)) D:=HIt.congr_fun Eq.symm hD
  have hM:(∫z in D,(G z)^(3/2:ℝ))≤NQ/4:=by
    rw [setIntegral_congr_fun hD Eq,integral_const_mul]
    calc
      _≤(1/64:ℝ)*(((1/4:ℝ)^2)⁻¹*(∫z in nearAngularUnitMeridian i,F z)):=
        mul_le_mul_of_nonneg_left HB (by norm_num)
      _=(1/4:ℝ)*(∫z in nearAngularUnitMeridian i,F z):=by ring
      _≤NQ/4:=by linarith
  obtain ⟨K,HK⟩:=(isCompact_closedBall (0:E₂) 3).exists_bound_of_continuousOn hGc.continuousOn
  refine ⟨hGc.measurable.indicator hD,fun z=>?_,?_,max K 0,le_max_right _ _,?_⟩
  · unfold quarterAngularV
    exact indicator_nonneg (fun z _=>abs_nonneg _) z
  · change flatPotentialMomentThreeHalves (D.indicator G)≤_
    rw [flatPotentialMomentThreeHalves_indicator hD hG0 hI']
    exact ENNReal.ofReal_le_ofReal hM
  · intro z
    by_cases hz:z∈D
    · change D.indicator G z≤_
      rw [indicator_of_mem hz]
      exact (le_abs_self _).trans ((HK z (ball_subset_closedBall hz.1)).trans (le_max_left _ _))
    · exact (show D.indicator G z≤max K 0 by rw [indicator_of_notMem hz];exact le_max_right _ _)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
