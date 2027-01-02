/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerFields
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Normalized potential differences on actual charts

The pointwise coercive estimates control the true derivatives of
the difference of the axis/horizon potential and the conformal
factor. The constants only depend on the explicitly supplied
relative-twist bound. The estimates transport to the actual
logarithmic corner coordinates, including the constant surface
gravity normalization. No uniform window bound is inferred. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def axisDefectSlopeBound (B:ℝ):ℝ:=2*B*(1+axisSquareEta B)
def axisDefectFactor (B:ℝ):ℝ:=2+2*(axisDefectSlopeBound B)^2
def axisDefectConstant (B:ℝ):ℝ:=axisDefectFactor B*(10/axisSquareEta B)

theorem axisDefectConstant_nonneg (B:ℝ):0≤axisDefectConstant B:=by
  unfold axisDefectConstant axisDefectFactor
  exact mul_nonneg (by positivity) (div_nonneg (by norm_num) (axisSquareEta_pos B).le)

theorem axisDefectSlope_le {B b:ℝ}(_hB:0≤B)(hb:|b|≤B):
    |2*b/(1+b^2)+2*axisSquareEta B*b|≤axisDefectSlopeBound B:=by
  have ηp:0<axisSquareEta B:=axisSquareEta_pos B
  have ha:|2*b/(1+b^2)|≤2*B:=by
    rw [abs_div,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_pos (by positivity:0<1+b^2)]
    exact (div_le_self (mul_nonneg (by norm_num) (abs_nonneg _)) (by nlinarith [sq_nonneg b])).trans
      (mul_le_mul_of_nonneg_left hb (by norm_num))
  have hc:|2*axisSquareEta B*b|≤2*axisSquareEta B*B:=by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*axisSquareEta B)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  unfold axisDefectSlopeBound
  exact (abs_add_le _ _).trans (by linarith only [ha,hc])

private theorem defect_square_le {B b a v:ℝ}(hB:0≤B)(hb:|b|≤B):
    (a-(2*b/(1+b^2)+2*axisSquareEta B*b)*v)^2≤axisDefectFactor B*(a^2+v^2):=by
  let k:=2*b/(1+b^2)+2*axisSquareEta B*b
  have hk:|k|≤axisDefectSlopeBound B:=axisDefectSlope_le hB hb
  have hK:0≤axisDefectSlopeBound B:=by unfold axisDefectSlopeBound; have :=axisSquareEta_pos B; positivity
  have hsq:k^2≤(axisDefectSlopeBound B)^2:=by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg k) hk 2
  have H:0≤(a+k*v)^2:=sq_nonneg _
  have H' :=mul_le_mul_of_nonneg_right hsq (sq_nonneg v)
  unfold axisDefectFactor
  change (a-k*v)^2≤(2+2*(axisDefectSlopeBound B)^2)*(a^2+v^2)
  nlinarith only [H,H',sq_nonneg a,sq_nonneg v,mul_nonneg (sq_nonneg (axisDefectSlopeBound B)) (sq_nonneg a)]

def nativeAxisPotentialDefect (S:Space)(T:GlobalTwist S)(north:Bool)(B:ℝ)(z:OrbitPlane):ℝ:=
  nativeAxisSquarePotential S T north (axisSquareEta B) z-S.a z

def nativeHorizonPotentialDefect (S:Space)(T:GlobalTwist S)(z:OrbitPlane):ℝ:=
  (actualTargetBackground S T).q z-S.a z

theorem nativeAxisPotentialDefect_eq (S:Space)(T:GlobalTwist S)(north:Bool)(B:ℝ):
    nativeAxisPotentialDefect S T north B=fun z=>nativeAxisLogLapse S z-
       (Real.log (1+(nativeAxisNormalizedTwist S T north z)^2)+axisSquareEta B*(nativeAxisNormalizedTwist S T north z)^2):=by
  funext z
  unfold nativeAxisPotentialDefect nativeAxisSquarePotential nativeAxisBasePotential
  ring

theorem nativeHorizonPotentialDefect_eq (S:Space)(T:GlobalTwist S):
    nativeHorizonPotentialDefect S T=(actualTargetBackground S T).p:=by
  funext z
  unfold nativeHorizonPotentialDefect
  change (nativeRegularFields S T).conformalLogField z-S.a z=_
  rw [nativeRegularFields_conformalLogField,native_p_logV]
  ring

private theorem nativeAxisPotentialDefect_diff (S:Space)(T:GlobalTwist S)(north:Bool)(B:ℝ)
    {z:OrbitPlane}(hz:z∈Exterior):DifferentiableAt ℝ (nativeAxisPotentialDefect S T north B) z:=by
  rw [nativeAxisPotentialDefect_eq]
  have ha:ContDiffAt ℝ ∞ (nativeAxisLogLapse S) z:=(U_smooth S).contDiffAt.log (U_pos S hz).ne'
  have hb:=native_b_data S T north hz
  have hF:ContDiffAt ℝ ∞ (fun w=>Real.log (1+(nativeAxisNormalizedTwist S T north w)^2)+
      axisSquareEta B*(nativeAxisNormalizedTwist S T north w)^2) z:=
    ((contDiffAt_const.add (hb.pow 2)).log (by positivity)).add
      (contDiffAt_const.mul (hb.pow 2))
  exact (ha.sub hF).differentiableAt (by simp)

theorem nativeAxisPotentialDefect_d (S:Space)(T:GlobalTwist S)(north:Bool)(B:ℝ)
    {z:OrbitPlane}(hz:z∈Exterior)(i:Fin 2):
    let b:=nativeAxisNormalizedTwist S T north
    d S.μ i (nativeAxisPotentialDefect S T north B) z=
      d S.μ i (nativeAxisLogLapse S) z-
      (2*b z/(1+(b z)^2)+2*axisSquareEta B*b z)*d S.μ i b z:=by
  let b:=nativeAxisNormalizedTwist S T north
  let a:=nativeAxisLogLapse S
  let η:=axisSquareEta B
  let F:=fun t:ℝ=>Real.log (1+t^2)+η*t^2
  have ha:DifferentiableAt ℝ a z:=((U_smooth S).contDiffAt.log (U_pos S hz).ne').differentiableAt (by simp)
  have hb:DifferentiableAt ℝ b z:=(native_b_data S T north hz).differentiableAt (by simp)
  have hF:HasDerivAt F (2*b z/(1+(b z)^2)+2*η*b z) (b z):=by
    convert (square_log_deriv (b z)).add ((hasDerivAt_pow 2 (b z)).const_mul η) using 1
    ring
  have hcomp:=hF.comp_hasFDerivAt z hb.hasFDerivAt
  have he:nativeAxisPotentialDefect S T north B=fun w=>a w-F (b w):=nativeAxisPotentialDefect_eq S T north B
  change d S.μ i (nativeAxisPotentialDefect S T north B) z=_
  rw [he]
  change d S.μ i (fun w=>a w-(F∘b) w) z=
    d S.μ i a z-(2*b z/(1+(b z)^2)+2*η*b z)*d S.μ i b z
  rw [d_difference _ _ ha hcomp.differentiableAt]
  congr 1
  unfold d directional
  rw [hcomp.fderiv]
  simp

/-- The fixed-size physical axis chart estimate. -/
theorem nativeAxisPotentialDefect_bound (S:Space)(T:GlobalTwist S)(north:Bool)
    {B:ℝ}(hB:0≤B){z:OrbitPlane}(hz:z∈Exterior)(hb:|nativeAxisNormalizedTwist S T north z|≤B):
    conformalDot S.μ (nativeAxisPotentialDefect S T north B) (nativeAxisPotentialDefect S T north B) z≤
      axisDefectConstant B*(-conformalLaplacian S.μ (nativeAxisSquarePotential S T north (axisSquareEta B)) z):=by
  let A:=actualTargetBackground S T
  let b:=nativeAxisNormalizedTwist S T north
  let a:=nativeAxisLogLapse S
  let η:=axisSquareEta B
  let T₂:=∑i:Fin 2,((d S.μ i a z)^2+(d S.μ i b z)^2)
  have hη:0<η:=axisSquareEta_pos B
  have qn:0≤targetPotential A z:=by unfold targetPotential A;exact mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  have hH:= (nativeAxisSquare_coercive S T north hB hz hb).1
  have hUpper:η/10*T₂≤-conformalLaplacian S.μ (nativeAxisSquarePotential S T north η) z:=by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hH
    dsimp only [T₂,A,b,a]
    dsimp only [A] at qn
    simp only [Fin.sum_univ_two]
    linarith [qn,sq_nonneg (targetB S.μ (actualTargetBackground S T) 0 z),sq_nonneg (targetB S.μ (actualTargetBackground S T) 1 z)]
  have hScale:T₂≤(10/η)*(-conformalLaplacian S.μ (nativeAxisSquarePotential S T north η) z):=by
    have H:=mul_le_mul_of_nonneg_left hUpper (div_nonneg (by norm_num:0≤(10:ℝ)) hη.le)
    have he:(10/η)*(η/10*T₂)=T₂:=by field_simp
    rwa [he] at H
  have hf:0≤axisDefectFactor B:=by unfold axisDefectFactor; positivity
  rw [dot_eq_dsum]
  simp_rw [nativeAxisPotentialDefect_d S T north B hz,←pow_two]
  calc
    _≤∑ i:Fin 2,axisDefectFactor B*((d S.μ i a z)^2+(d S.μ i b z)^2):=by
      refine Finset.sum_le_sum fun i _=>defect_square_le hB hb
    _=axisDefectFactor B*T₂:=by dsimp only [T₂];rw [Finset.mul_sum]
    _≤axisDefectConstant B*(-conformalLaplacian S.μ (nativeAxisSquarePotential S T north η) z):=by
      unfold axisDefectConstant
      dsimp [η] at hScale ⊢
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hScale hf

/-- The fixed-size physical horizon chart estimate. -/
theorem nativeHorizonPotentialDefect_bound (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior):
    conformalDot S.μ (nativeHorizonPotentialDefect S T) (nativeHorizonPotentialDefect S T) z≤
      -conformalLaplacian S.μ (actualTargetBackground S T).q z:=by
  rw [nativeHorizonPotentialDefect_eq,dot_eq_dsum]
  have hq:0≤targetPotential (actualTargetBackground S T) z:=by unfold targetPotential;exact mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  have H' := (nativeAxisBase_equations S T north hz).2.2
  simp only [Fin.sum_univ_two] at H' ⊢
  linarith [hq,sq_nonneg (targetB S.μ (actualTargetBackground S T) 0 z),sq_nonneg (targetB S.μ (actualTargetBackground S T) 1 z)]

def logCornerAxisDefect (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 B:ℝ)(z:OrbitPlane):ℝ:=
  logCornerW S T left north r0 (axisSquareEta B) z-logCornerSigma S left north r0 z

def logCornerHorizonDefect (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ)(z:OrbitPlane):ℝ:=
  logCornerw S T left north r0 z-logCornerSigma S left north r0 z

theorem logCornerAxisDefect_eq (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 B:ℝ):
    logCornerAxisDefect S T left north r0 B=fun z=>
      nativeAxisPotentialDefect S T north B (logCornerMap S.μ left north r0 z)-Real.log (logCornerKappa S left):=by
  funext z
  unfold logCornerAxisDefect logCornerW logCornerSigma nativeAxisPotentialDefect
  ring

theorem logCornerHorizonDefect_eq (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ):
    logCornerHorizonDefect S T left north r0=
      nativeHorizonPotentialDefect S T∘logCornerMap S.μ left north r0:=by
  funext z
  unfold logCornerHorizonDefect logCornerw logCornerSigma nativeHorizonPotentialDefect
  simp only [Function.comp_apply]
  ring

private theorem conformalDot_sub_const (μ c:ℝ){f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:DifferentiableAt ℝ f z):
    conformalDot μ (fun w=>f w-c) (fun w=>f w-c) z=conformalDot μ f f z:=by
  rw [dot_eq_dsum,dot_eq_dsum]
  simp_rw [d_difference μ _ hf (differentiableAt_const c)]
  simp [d,directional_const]

private theorem targetGradientDot_conformal (μ:ℝ)(f g:OrbitPlane→ℝ)(z:OrbitPlane):
    targetGradientDot μ f g z=conformalDot μ f g z:=by
  rw [dot_eq_dsum]
  rfl

/-- The actual normalized axis potential difference on a corner cylinder. -/
theorem logCorner_gradient_defect_bound (S:Space)(T:GlobalTwist S)(left north:Bool){r0 B:ℝ}
    (hB:0≤B)(hr:0<r0){z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior)
    (hb:|logCornerB S T left north r0 z|≤B):
    conformalDot 1 (logCornerAxisDefect S T left north r0 B)
        (logCornerAxisDefect S T left north r0 B) z≤
      axisDefectConstant B*(-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z):=by
  let m:=logCornerMap S.μ left north r0
  let f:=nativeAxisPotentialDefect S T north B
  have hf:DifferentiableAt ℝ f (m z):=nativeAxisPotentialDefect_diff S T north B hz
  have hm:DifferentiableAt ℝ m z:=(logCornerMap_smooth S.μ left north r0).contDiffAt.differentiableAt (by simp)
  have hcomp:DifferentiableAt ℝ (f∘m) z:=hf.comp z hm
  have hp:=nativeAxisPotentialDefect_bound S T north hB hz hb
  have hW:=(logCorner_potential_laplacians S T left north r0 (axisSquareEta B) hr hz).1
  rw [logCornerAxisDefect_eq]
  change conformalDot 1 (fun w=>(f∘m) w-Real.log (logCornerKappa S left))
    (fun w=>(f∘m) w-Real.log (logCornerKappa S left)) z≤_
  rw [conformalDot_sub_const 1 _ hcomp,logCornerPull_dot _ _ _ _ hf hf,
    targetGradientDot_conformal,hW]
  have h:=mul_le_mul_of_nonneg_left hp (sq_nonneg (logCornerRadius r0 z))
  convert h using 1
  ring

theorem logCorner_horizon_gradient_defect_bound (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0){z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    conformalDot 1 (logCornerHorizonDefect S T left north r0)
        (logCornerHorizonDefect S T left north r0) z≤
      -conformalLaplacian 1 (logCornerw S T left north r0) z:=by
  let m:=logCornerMap S.μ left north r0
  have hf:DifferentiableAt ℝ (nativeHorizonPotentialDefect S T) (m z):=by
    rw [nativeHorizonPotentialDefect_eq]
    exact ((nativeRegularFields S T).logAxial_smoothOn.contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo:IsOpen Exterior).mem_nhds hz)).differentiableAt (by simp)
  have hp:=nativeHorizonPotentialDefect_bound S T north hz
  have hW:=(logCorner_potential_laplacians S T left north r0 0 hr hz).2
  rw [logCornerHorizonDefect_eq,logCornerPull_dot _ _ _ _ hf hf,
    targetGradientDot_conformal,hW]
  have h:=mul_le_mul_of_nonneg_left hp (sq_nonneg (logCornerRadius r0 z))
  simpa only [mul_neg] using h

theorem conformalDot_normalized (μ M:ℝ)(hM:M≠0)(f:OrbitPlane→ℝ)(z:OrbitPlane):
    conformalDot μ (fun w=>f w/M) (fun w=>f w/M) z=
      (M⁻¹)^2*conformalDot μ f f z:=by
  rw [show (fun w=>f w/M)=(fun w=>M⁻¹*f w) by funext w;ring]
  rw [dot_eq_dsum,dot_eq_dsum]
  simp_rw [d_scale_nonzero μ _ (inv_ne_zero hM)]
  simp only [Fin.sum_univ_two]
  ring

/-- Integration of the pointwise estimate on the actual ordinary
coordinate-volume patch, with no asserted uniform mass bound. -/
theorem normalizedPotentialDefect_integral (μ:ℝ)(f H:OrbitPlane→ℝ)(U:Set OrbitPlane)
    (hU:MeasurableSet U){C M:ℝ}(hC:0≤C)(hM:0<M)
    (hf:IntegrableOn (fun z=>conformalDot μ f f z) U)
    (hH:IntegrableOn H U)
    (hPoint:∀ z∈U,conformalDot μ f f z≤C*H z)
    (hMass:(∫ z in U,H z)≤M):
    IntegrableOn (fun z=>conformalDot μ (fun w=>f w/M) (fun w=>f w/M) z) U ∧
      (∫ z in U,conformalDot μ (fun w=>f w/M) (fun w=>f w/M) z)≤C/M:=by
  have he:(fun z=>conformalDot μ (fun w=>f w/M) (fun w=>f w/M) z)=
      fun z=>(M⁻¹)^2*conformalDot μ f f z:=funext (conformalDot_normalized μ M hM.ne' f)
  rw [he]
  refine ⟨hf.const_mul _,?_⟩
  rw [integral_const_mul]
  have hi:(∫z in U,conformalDot μ f f z)≤C*(∫ z in U,H z):=by
    rw [←integral_const_mul]
    exact integral_mono_ae hf (hH.const_mul _) (by
      filter_upwards [ae_restrict_mem hU] with z hz
      exact hPoint z hz)
  calc
    _≤(M⁻¹)^2*(C*(∫z in U,H z)):=mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    _≤(M⁻¹)^2*(C*M):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMass hC) (sq_nonneg _)
    _=_:=by field_simp

theorem logCorner_axis_normalized_integral (S:Space)(T:GlobalTwist S)(left north:Bool)
    {B r0 M:ℝ}(hB:0≤B)(hr:0<r0)(hM:0<M)(U:Set OrbitPlane)(hU:MeasurableSet U)
    (hz:∀ z∈U,logCornerMap S.μ left north r0 z∈Exterior)
    (hb:∀ z∈U,|logCornerB S T left north r0 z|≤B)
    (hf:IntegrableOn (fun z=>conformalDot 1 (logCornerAxisDefect S T left north r0 B)
      (logCornerAxisDefect S T left north r0 B) z) U)
    (hH:IntegrableOn (fun z=>-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z) U)
    (hMass:(∫ z in U,-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z)≤M):
    let f:=logCornerAxisDefect S T left north r0 B
    IntegrableOn (fun z=>conformalDot 1 (fun w=>f w/M) (fun w=>f w/M) z) U ∧
      (∫ z in U,conformalDot 1 (fun w=>f w/M) (fun w=>f w/M) z)≤axisDefectConstant B/M:=
  normalizedPotentialDefect_integral 1 _ _ U hU (axisDefectConstant_nonneg B) hM hf hH
    (fun z h=>logCorner_gradient_defect_bound S T left north hB hr (hz z h) (hb z h)) hMass

theorem logCorner_horizon_normalized_integral (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 M:ℝ}(hr:0<r0)(hM:0<M)(U:Set OrbitPlane)(hU:MeasurableSet U)
    (hz:∀ z∈U,logCornerMap S.μ left north r0 z∈Exterior)
    (hf:IntegrableOn (fun z=>conformalDot 1 (logCornerHorizonDefect S T left north r0)
      (logCornerHorizonDefect S T left north r0) z) U)
    (hG:IntegrableOn (fun z=>-conformalLaplacian 1 (logCornerw S T left north r0) z) U)
    (hMass:(∫ z in U,-conformalLaplacian 1 (logCornerw S T left north r0) z)≤M):
    let f:=logCornerHorizonDefect S T left north r0
    IntegrableOn (fun z=>conformalDot 1 (fun w=>f w/M) (fun w=>f w/M) z) U ∧
      (∫ z in U,conformalDot 1 (fun w=>f w/M) (fun w=>f w/M) z)≤1/M:=
  normalizedPotentialDefect_integral 1 _ _ U hU (by norm_num) hM hf hG
    (fun z h=>by simpa only [one_mul] using logCorner_horizon_gradient_defect_bound S T left north hr (hz z h)) hMass

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
