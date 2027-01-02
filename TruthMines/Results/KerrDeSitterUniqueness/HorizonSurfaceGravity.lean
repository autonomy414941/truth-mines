module

public import TruthMines.Results.KerrDeSitterUniqueness.ScalarEinsteinEquations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! # Actual horizon surface gravity and positive horizon masses

The mixed horizontal Einstein equation, multiplied by the genuine
vanishing lapse, is smooth up to the horizon. Its remaining
tangential equation is exactly the constancy of the normal lapse
derivative measured in proper distance. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

theorem U_dx (S:Space)(p:OrbitPlane):
    orbD 0 S.U p=Real.cos p.1*S.u₀ p+Real.sin p.1*orbD 0 S.u₀ p:=by
  have s:ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.sin p.1):=Real.contDiff_sin.comp contDiff_fst
  have e:orbD 0 (fun p:OrbitPlane=>Real.sin p.1) p=Real.cos p.1:=
    (sliceX_hasDeriv s p.1 p.2).unique (Real.hasDerivAt_sin p.1)
  change orbD 0 (fun p=>Real.sin p.1*S.u₀ p) p=_
  rw [orbD_mul s S.u₀_smooth,e]

theorem U_dy (S:Space)(p:OrbitPlane):
    orbD 1 S.U p=Real.sin p.1*orbD 1 S.u₀ p:=by
  have s:ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.sin p.1):=Real.contDiff_sin.comp contDiff_fst
  have e:orbD 1 (fun p:OrbitPlane=>Real.sin p.1) p=0:=
    (sliceY_hasDeriv s p.1 p.2).unique (hasDerivAt_const p.2 (Real.sin p.1))
  change orbD 1 (fun p=>Real.sin p.1*S.u₀ p) p=_
  rw [orbD_mul s S.u₀_smooth,e,zero_mul,zero_add]

theorem U_dxy (S:Space)(p:OrbitPlane):
    orbDD 0 1 S.U p=Real.cos p.1*orbD 1 S.u₀ p+Real.sin p.1*orbDD 0 1 S.u₀ p:=by
  have E:orbD 1 S.U=fun q=>Real.sin q.1*orbD 1 S.u₀ q:=funext (U_dy S)
  have s:ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.sin p.1):=Real.contDiff_sin.comp contDiff_fst
  have e:orbD 0 (fun p:OrbitPlane=>Real.sin p.1) p=Real.cos p.1:=
    (sliceX_hasDeriv s p.1 p.2).unique (Real.hasDerivAt_sin p.1)
  unfold orbDD
  rw [E,orbD_mul s (orbD_smooth S.u₀_smooth 1),e]

private def mixedHess (S:Space)(f:OrbitPlane→ℝ)(p:OrbitPlane):ℝ :=
  orbDD 0 1 f p-orbD 1 S.a p*orbD 0 f p-orbD 0 S.a p*orbD 1 f p

private theorem mixedHess_smooth (S:Space){f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (mixedHess S f):=
  (((orbD_smooth (orbD_smooth hf 1) 0).sub
    ((orbD_smooth S.a_smooth 1).mul (orbD_smooth hf 0))).sub
    ((orbD_smooth S.a_smooth 0).mul (orbD_smooth hf 1)))

private def horizonMixedResidual (S:Space)(p:OrbitPlane):ℝ :=
  -(S.V p*mixedHess S S.U p)-S.U p*mixedHess S S.V p+
    S.V p^3*(Real.sin p.1)^2*Real.sin p.2*dragXQuotient S p*dragYQuotient S p/(2*S.u₀ p)

private theorem horizonMixedResidual_smooth (S:Space):ContDiff ℝ ∞ (horizonMixedResidual S):=by
  have A:=((V_smooth S).mul (mixedHess_smooth S (U_smooth S))).neg.sub
    ((U_smooth S).mul (mixedHess_smooth S (V_smooth S)))
  have B:ContDiff ℝ ∞ (fun p:OrbitPlane=>S.V p^3*(Real.sin p.1)^2*Real.sin p.2*
      dragXQuotient S p*dragYQuotient S p):=
    (((((V_smooth S).pow 3).mul ((Real.contDiff_sin.comp contDiff_fst).pow 2)).mul
      (Real.contDiff_sin.comp contDiff_snd)).mul (dragXQuotient_smooth S)).mul (dragYQuotient_signed S).smooth
  exact A.add (B.div (contDiff_const.mul S.u₀_smooth)
    (fun p=>mul_ne_zero (by norm_num) (uProfile_pos S p).ne'))

private theorem horizonMixedResidual_zero (S:Space)(p:OrbitPlane)(hp:p∈closedOrbitRect2):
    horizonMixedResidual S p=0:=by
  have E:EqOn (horizonMixedResidual S) (fun _=>0) Exterior:=by
    intro q hq
    have H:=horiz01 S hq
    change -(mixedHess S S.U q)/S.U q-mixedHess S S.V q/S.V q+
      S.V q^2*orbD 0 S.drag q*orbD 1 S.drag q/(2*S.U q^2)=0 at H
    have sx:Real.sin q.1≠0:=(Real.sin_pos_of_pos_of_lt_pi hq.1.1 hq.1.2).ne'
    rw [dragX_factor,dragY_factor] at H
    calc
      horizonMixedResidual S q =
        S.U q*S.V q*(-(mixedHess S S.U q)/S.U q-mixedHess S S.V q/S.V q+
          S.V q^2*(Real.sin q.1*dragXQuotient S q)*
            (Real.sin q.1^2*Real.sin q.2*dragYQuotient S q)/(2*S.U q^2)):=by
        unfold horizonMixedResidual TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
        field_simp [sx,(uProfile_pos S q).ne',(V_pos S hq).ne']
      _=0:=by rw [H,mul_zero]
  have cl:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    simp only [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  have H:=E.of_subset_closure (horizonMixedResidual_smooth S).continuous.continuousOn
    continuous_const.continuousOn (show Exterior⊆closedOrbitRect2 from by rw [←cl];exact subset_closure)
    (by rw [cl])
  exact H hp

theorem horizon_uProfile_deriv (S:Space){x y:ℝ}(hx:x=0∨x=Real.pi)
    (hy:y∈Ioo (0:ℝ) Real.pi):
    orbD 1 S.u₀ (x,y)=S.u₀ (x,y)*orbD 1 S.a (x,y):=by
  have sx:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
  have cx:Real.cos x≠0:=by rcases hx with h|h <;> simp [h]
  have xm:x∈Icc (0:ℝ) Real.pi:=by rcases hx with h|h <;> simp [h,Real.pi_pos.le]
  have u0:S.U (x,y)=0:=by simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U,sx]
  have V0:0<S.V (x,y):=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)
  have H:=horizonMixedResidual_zero S (x,y) ⟨xm,Ioo_subset_Icc_self hy⟩
  unfold horizonMixedResidual mixedHess at H
  rw [u0,U_dx,U_dy,U_dxy] at H
  simp only [sx,zero_mul,add_zero,mul_zero,sub_zero,pow_two,zero_div] at H
  have E:-(S.V (x,y)*Real.cos x*(orbD 1 S.u₀ (x,y)-S.u₀ (x,y)*orbD 1 S.a (x,y)))=0:=by
    linear_combination H
  exact sub_eq_zero.mp (((mul_eq_zero.mp (neg_eq_zero.mp E)).resolve_left (mul_ne_zero V0.ne' cx)))

/-- The magnitude of the normal lapse derivative measured in the
proper-distance conformal chart, at either horizon. -/
def surfaceGravityProfile (S:Space)(p:OrbitPlane):ℝ :=
  S.u₀ p*Real.exp (-S.a p)*S.μ⁻¹

theorem surfaceGravityProfile_smooth (S:Space):ContDiff ℝ ∞ (surfaceGravityProfile S):=
  (S.u₀_smooth.mul S.a_smooth.neg.exp).mul contDiff_const

theorem surfaceGravityProfile_pos (S:Space)(p:OrbitPlane):0<surfaceGravityProfile S p:=
  mul_pos (mul_pos (uProfile_pos S p) (Real.exp_pos _)) (inv_pos.mpr S.μ_pos)

private theorem surfaceGravityProfile_deriv (S:Space){p:OrbitPlane}:
    orbD 1 (surfaceGravityProfile S) p=
      (orbD 1 S.u₀ p-S.u₀ p*orbD 1 S.a p)*Real.exp (-S.a p)*S.μ⁻¹:=by
  change orbD 1 (fun p=>S.u₀ p*Real.exp (-S.a p)*S.μ⁻¹) p=_
  rw [orbD_mul (S.u₀_smooth.mul S.a_smooth.neg.exp) contDiff_const,
    orbD_mul S.u₀_smooth S.a_smooth.neg.exp,orbD_exp S.a_smooth.neg,orbD_neg S.a_smooth]
  have C:orbD 1 (fun _=>S.μ⁻¹) p=0:=by simp [orbD]
  rw [C,mul_zero,add_zero]
  ring

theorem horizon_surfaceGravity_constant (S:Space){x:ℝ}(hx:x=0∨x=Real.pi)
    {y:ℝ}(hy:y∈Icc (0:ℝ) Real.pi):
    surfaceGravityProfile S (x,y)=surfaceGravityProfile S (x,0):=by
  have F:Continuous (fun y:ℝ=>orbD 1 (surfaceGravityProfile S) (x,y)):=
    (orbD_smooth (surfaceGravityProfile_smooth S) 1).continuous.comp
      (continuous_const.prodMk continuous_id)
  have E:EqOn (fun y:ℝ=>orbD 1 (surfaceGravityProfile S) (x,y)) (fun _=>0) (Ioo 0 Real.pi):=by
    intro t ht
    change orbD 1 (surfaceGravityProfile S) (x,t)=0
    rw [surfaceGravityProfile_deriv,horizon_uProfile_deriv S hx ht,sub_self,zero_mul,zero_mul]
  have H:=E.of_subset_closure F.continuousOn continuous_const.continuousOn
    (Ioo_subset_Icc_self) (by rw [closure_Ioo Real.pi_pos.ne])
  apply constant_of_has_deriv_right_zero (f:=fun t=>surfaceGravityProfile S (x,t))
    (((surfaceGravityProfile_smooth S).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn) _ y hy
  intro t ht
  have h:orbD 1 (surfaceGravityProfile S) (x,t)=0:=H (Ico_subset_Icc_self ht)
  exact (h ▸ sliceY_hasDeriv (surfaceGravityProfile_smooth S) x t).hasDerivWithinAt

theorem horizonArea_pos (S:Space)(x:ℝ):
    0<2*Real.pi*∫ y in (0:ℝ)..Real.pi,S.V (x,y)*Real.exp (S.a (x,y)):=by
  apply mul_pos (by positivity)
  apply intervalIntegral.integral_pos Real.pi_pos
  · exact (((V_smooth S).continuous.mul (Real.continuous_exp.comp S.a_smooth.continuous)).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  · intro y hy
    exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le hy.2)
      (vProfile_pos S (x,y)).le) (Real.exp_pos _).le
  · refine ⟨Real.pi/2,⟨by positivity,by linarith [Real.pi_pos]⟩,?_⟩
    exact mul_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos Real.pi_pos)
      (half_lt_self Real.pi_pos)) (vProfile_pos S (x,Real.pi/2))) (Real.exp_pos _)

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
