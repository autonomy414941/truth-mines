/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTimeScaleSpace
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderBorderRows
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAffineFamily
public import TruthMines.Results.KerrDeSitterUniqueness.NativeModelGaugeRigidity
import all TruthMines.Results.KerrDeSitterUniqueness.RegularTwistProfile
import Mathlib.Tactic

/-! Canonical mean-zero gauge of the actual spacetime and its
ordinary native EvenPeriodic2 Holder coordinates. The time scale
is removed by an actual positive coordinate rescaling, preserving
the literal twist and spin, both areas and the model predicate. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

namespace TruthMines.Results.KerrDeSitterUniqueness.TimeScale

theorem rescale_twistX (S:Space){c:ℝ}(hc:0<c)(p:OrbitPlane):
    twistX (rescale S c hc) p=twistX S p:=by
  have he(p:OrbitPlane)(hs:Real.sin p.1≠0):
      twistX (rescale S c hc) p=twistX S p:=by
    rw [twistX_eq _ hs,twistX_eq _ hs,rescale_orbitD]
    change S.μ*((rescale S c hc).V p^3/(rescale S c hc).U p)*(c*orbD 1 S.drag p)=
      S.μ*(S.V p^3/S.U p)*orbD 1 S.drag p
    rw [rescale_V,rescale_U]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    field_simp [hc.ne']
  have E:EqOn (fun x=>twistX (rescale S c hc) (x,p.2)) (fun x=>twistX S (x,p.2))
      {x:ℝ|Real.sin x≠0}:=fun x hx=>he (x,p.2) hx
  exact (E.closure ((twistX_signed (rescale S c hc)).smooth.continuous.comp
      (continuous_id.prodMk continuous_const))
      ((twistX_signed S).smooth.continuous.comp (continuous_id.prodMk continuous_const)))
      (sine_nonzero_dense p.1)

theorem rescale_twistY (S:Space){c:ℝ}(hc:0<c)(p:OrbitPlane):
    twistY (rescale S c hc) p=twistY S p:=by
  have he(p:OrbitPlane)(hs:Real.sin p.1≠0):
      twistY (rescale S c hc) p=twistY S p:=by
    rw [twistY_eq _ hs,twistY_eq _ hs,rescale_orbitD]
    change -(S.μ⁻¹*((rescale S c hc).V p^3/(rescale S c hc).U p))*(c*orbD 0 S.drag p)=
      -(S.μ⁻¹*(S.V p^3/S.U p))*orbD 0 S.drag p
    rw [rescale_V,rescale_U]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    field_simp [hc.ne']
  have E:EqOn (fun x=>twistY (rescale S c hc) (x,p.2)) (fun x=>twistY S (x,p.2))
      {x:ℝ|Real.sin x≠0}:=fun x hx=>he (x,p.2) hx
  exact (E.closure ((twistY_signed (rescale S c hc)).smooth.continuous.comp
      (continuous_id.prodMk continuous_const))
      ((twistY_signed S).smooth.continuous.comp (continuous_id.prodMk continuous_const)))
      (sine_nonzero_dense p.1)

/-- The same genuine signed twist, transported through the actual
time coordinate rescaling. -/
def rescaleTwist (S:Space)(T:GlobalTwist S){c:ℝ}(hc:0<c):
    GlobalTwist (rescale S c hc) where
  Y:=T.Y
  J:=T.J
  smooth:=T.smooth
  dx:=fun p=>by rw [T.dx,rescale_twistX]
  dy:=fun p=>by rw [T.dy,rescale_twistY]
  axisLeft:=T.axisLeft
  axisRight:=T.axisRight
  komar:=fun x hx=>by rw [rescale_komar,T.komar x hx]

theorem globalTwist_values_unique (S:Space)(T Q:GlobalTwist S):
    T.J=Q.J ∧ T.Y=Q.Y:=by
  have hmid:Real.pi/2∈Ioo 0 Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hJ:T.J=Q.J:=(T.komar _ hmid).symm.trans (Q.komar _ hmid)
  refine ⟨hJ,?_⟩
  funext p
  have hd(y:ℝ):HasDerivAt (fun t=>T.Y (p.1,t)-Q.Y (p.1,t)) 0 y:=by
    have H:=(sliceY_hasDeriv T.smooth p.1 y).sub (sliceY_hasDeriv Q.smooth p.1 y)
    rwa [T.dy,Q.dy,sub_self] at H
  have H:=is_const_of_deriv_eq_zero (fun y=>(hd y).differentiableAt)
    (fun y=>(hd y).deriv) p.2 0
  rw [T.axisLeft,Q.axisLeft,hJ,sub_self] at H
  exact sub_eq_zero.mp H

theorem regularW_eq_of_twist_eq {S R:Space}(T:GlobalTwist S)(Q:GlobalTwist R)
    (hJ:T.J=Q.J)(hY:T.Y=Q.Y):
    (nativeRegularFields S T).W=(nativeRegularFields R Q).W:=by
  let F:=nativeRegularFields S T
  let G:=nativeRegularFields R Q
  have h(p:OrbitPlane):F.twist T.J p=G.twist Q.J p:=by
    rw [show F.twist T.J=T.Y from nativeRegularFields_twist S T,
      show G.twist Q.J=Q.Y from nativeRegularFields_twist R Q,hY]
  funext p
  apply eq_all_y F.W_smooth.continuous G.W_smooth.continuous _ p
  intro q hq
  have H:=h q
  unfold RegularTrialFields.twist at H
  rw [hJ] at H
  exact mul_left_cancel₀ (pow_ne_zero 4 hq) (add_left_cancel H)

theorem rescale_rhoLog (S:Space){c:ℝ}(hc:0<c)(p:OrbitPlane):
    regularRhoLog (rescale S c hc) p=regularRhoLog S p+Real.log c:=by
  unfold regularRhoLog regularLogU regularLogV
  change Real.log (c*S.u₀ p)+Real.log (S.v₀ p)=_
  rw [Real.log_mul hc.ne' (uProfile_pos S p).ne']
  ring

/-- The actual time normalization factor, cancelling the mean
regular logarithmic density in the native normalized rectangle. -/
def meanZeroScale (S:Space):ℝ:=
  Real.exp (-(∫p in closedOrbitRect2,regularRhoLog S p)/Real.pi^2)

theorem meanZeroScale_pos (S:Space):0<meanZeroScale S:=Real.exp_pos _

def meanZeroNormalize (S:Space):Space:=
  rescale S (meanZeroScale S) (meanZeroScale_pos S)

def meanZeroTwist (S:Space)(T:GlobalTwist S):GlobalTwist (meanZeroNormalize S):=
  rescaleTwist S T (meanZeroScale_pos S)

theorem meanZeroNormalize_mean (S:Space):
    (∫p in closedOrbitRect2,regularRhoLog (meanZeroNormalize S) p)=0:=by
  have E:(fun p=>regularRhoLog (meanZeroNormalize S) p)=
      fun p=>regularRhoLog S p+Real.log (meanZeroScale S):=
    funext (rescale_rhoLog S (meanZeroScale_pos S))
  have hK:IsCompact closedOrbitRect2:=isCompact_Icc.prod isCompact_Icc
  have hF:IntegrableOn (regularRhoLog S) closedOrbitRect2 volume:=
    (regularRhoLog_smooth S).continuous.continuousOn.integrableOn_compact hK
  have hC:IntegrableOn (fun _:OrbitPlane=>Real.log (meanZeroScale S)) closedOrbitRect2 volume:=
    continuous_const.continuousOn.integrableOn_compact hK
  rw [E,integral_add hF hC,Transition.rectangleIntegral_const,meanZeroScale,Real.log_exp]
  field_simp [Real.pi_ne_zero]
  ring

theorem rescale_one (S:Space):rescale S 1 zero_lt_one=S:=by
  cases S
  unfold rescale
  congr <;> funext p <;> simp

theorem meanZeroNormalize_eq_self (S:Space)
    (h:(∫p in closedOrbitRect2,regularRhoLog S p)=0):
    meanZeroNormalize S=S:=by
  have e:meanZeroScale S=1:=by unfold meanZeroScale;rw [h];simp
  have H(c:ℝ)(hc:0<c)(he:c=1):rescale S c hc=S:=by
    subst c
    exact rescale_one S
  exact H _ (meanZeroScale_pos S) e

theorem meanZeroNormalize_model_iff (S:Space):
    IsModel (meanZeroNormalize S)↔IsModel S:=rescale_model_iff S (meanZeroScale_pos S)

theorem meanZeroNormalize_window_iff (S:Space)(Λ J a b:ℝ):
    fixedSpinWindow Λ J a b (meanZeroNormalize S)↔fixedSpinWindow Λ J a b S:=by
  unfold fixedSpinWindow smallerArea largerArea meanZeroNormalize
  rw [rescale_spin,rescale_areaLeft,rescale_areaRight]
  rfl

abbrev MeanZeroHolderSpace:=(Fin 4→EvenPeriodic2 5 (1/2:ℝ≥0))×ℝ

/-- Actual normalized Banach chart, independent of the choice of
global twist, with the inverse physical modulus as its last slot. -/
def meanZeroHolderChart (S:Space)(T:GlobalTwist S):MeanZeroHolderSpace:=
  (nativeHolderFields (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num)
    (meanZeroNormalize S) (meanZeroTwist S T),S.μ⁻¹)

theorem meanZeroHolderChart_values (S:Space)(T:GlobalTwist S)(p:OrbitPlane):
    (meanZeroHolderChart S T).1 0 p=regularRhoLog S p+Real.log (meanZeroScale S) ∧
    (meanZeroHolderChart S T).1 1 p=regularLogV S p ∧
    (meanZeroHolderChart S T).1 2 p=S.a p ∧
    (meanZeroHolderChart S T).1 3 p=(nativeRegularFields S T).W p:=by
  obtain ⟨h0,h1,h2,h3⟩:=nativeHolderFields_values (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num)
    (meanZeroNormalize S) (meanZeroTwist S T) p
  have hW:=regularW_eq_of_twist_eq (meanZeroTwist S T) T rfl rfl
  refine ⟨h0.trans (rescale_rhoLog S (meanZeroScale_pos S) p),h1,h2,?_⟩
  exact h3.trans (congrFun hW p)

theorem meanZeroHolderChart_mean (S:Space)(T:GlobalTwist S):
    rectangleIntegralCLM ((meanZeroHolderChart S T).1 0)=0:=by
  rw [rectangleIntegralCLM_apply]
  have h(p:OrbitPlane):((meanZeroHolderChart S T).1 0) p=
      regularRhoLog (meanZeroNormalize S) p:=
    (nativeHolderFields_values (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num)
      (meanZeroNormalize S) (meanZeroTwist S T) p).1
  simp_rw [h]
  exact meanZeroNormalize_mean S

theorem meanZeroHolderChart_eq (S:Space)(T Q:GlobalTwist S):
    meanZeroHolderChart S T=meanZeroHolderChart S Q:=by
  obtain ⟨hJ,hY⟩:=globalTwist_values_unique S T Q
  have hW:=regularW_eq_of_twist_eq T Q hJ hY
  apply Prod.ext
  · funext i
    apply EvenPeriodic2.ext
    intro p
    obtain ⟨h0,h1,h2,h3⟩:=meanZeroHolderChart_values S T p
    obtain ⟨g0,g1,g2,g3⟩:=meanZeroHolderChart_values S Q p
    fin_cases i
    · exact h0.trans g0.symm
    · exact h1.trans g1.symm
    · exact h2.trans g2.symm
    · exact h3.trans ((congrFun hW p).trans g3.symm)
  · rfl

/-- On an already mean-zero actual background the chart is
literally the existing native Holder field tuple and inverse modulus. -/
theorem meanZeroHolderChart_eq_native (S:Space)(T:GlobalTwist S)
    (h:rectangleIntegralCLM (nativeHolderFields (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num) S T 0)=0):
    meanZeroHolderChart S T=
      (nativeHolderFields (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num) S T,S.μ⁻¹):=by
  have hmean:(∫p in closedOrbitRect2,regularRhoLog S p)=0:=by
    rw [rectangleIntegralCLM_apply] at h
    have he(p:OrbitPlane):nativeHolderFields (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num) S T 0 p=
        regularRhoLog S p:=(nativeHolderFields_values (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num) S T p).1
    simpa only [he] using h
  have hs:meanZeroScale S=1:=by unfold meanZeroScale;rw [hmean];simp
  apply Prod.ext
  · funext i
    apply EvenPeriodic2.ext
    intro p
    obtain ⟨h0,h1,h2,h3⟩:=meanZeroHolderChart_values S T p
    obtain ⟨g0,g1,g2,g3⟩:=nativeHolderFields_values (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num) S T p
    fin_cases i
    · rw [hs,Real.log_one,add_zero] at h0
      exact h0.trans g0.symm
    · exact h1.trans g1.symm
    · exact h2.trans g2.symm
    · exact h3.trans g3.symm
  · rfl

end TruthMines.Results.KerrDeSitterUniqueness.TimeScale
end
