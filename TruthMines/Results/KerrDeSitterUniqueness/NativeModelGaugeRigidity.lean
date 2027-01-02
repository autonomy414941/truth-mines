/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeModelTransitionTwist
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Normalized actual regular fields of equivariantly isometric models

At fixed nonzero spin the transition preserves the two horizon
labels. The physical profile equations determine the regular
positive lapse up to the true time scale and the other fields up to
the single possible polar reflection (with the twist sign).
Equality of the actual rectangle integrals of the regular density
logarithms eliminates the time scale. This is a statement about
actual isometries and actual normalized fields, not continuity of
the model locus or a topological classification. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.Transition
variable {S R:Space}{I:Between S R}(E:Extension I)

theorem transition_regular_vProfile:
    EqOn S.v₀ (R.v₀∘affineMap E) closedOrbitRect2:=by
  refine (show EqOn S.v₀ (R.v₀∘affineMap E) Exterior from ?_).of_subset_closure
    S.v₀_smooth.continuous.continuousOn
    (R.v₀_smooth.continuous.comp (affine_smooth E).continuous).continuousOn exterior_subset_closed
    (exterior_closure.symm ▸ Subset.rfl)
  intro p hp
  have e:=axial_profile E p (exterior_subset_closed hp)
  change S.v₀ p=R.v₀ (affineMap E p)
  have hs:Real.sin (affineMap E p).2=Real.sin p.2:=polar_transition_sin E p.2
  change Real.sin p.2*S.v₀ p=Real.sin (affineMap E p).2*R.v₀ (affineMap E p) at e
  rw [hs] at e
  exact mul_left_cancel₀ (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne' e

theorem fixedSpin_regular_uProfile (TS:GlobalTwist S)(TR:GlobalTwist R)
    (hJ:TS.J=TR.J)(hJne:TS.J≠0):
    EqOn S.u₀ (fun p=>I.s*R.u₀ (affineMap E p)) closedOrbitRect2:=by
  refine (show EqOn S.u₀ (fun p=>I.s*R.u₀ (affineMap E p)) Exterior from ?_).of_subset_closure
    S.u₀_smooth.continuous.continuousOn
    (continuous_const.mul (R.u₀_smooth.continuous.comp (affine_smooth E).continuous)).continuousOn
    exterior_subset_closed (exterior_closure.symm ▸ Subset.rfl)
  intro p hp
  have e:=lapse_profile E p (exterior_subset_closed hp)
  have hs:(affineMap E p).1=p.1:=by rw [fixedSpin_affineMap E TS TR hJ hJne]
  change Real.sin p.1*S.u₀ p=I.s*(Real.sin (affineMap E p).1*R.u₀ (affineMap E p)) at e
  rw [hs] at e
  apply mul_left_cancel₀ (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
  linear_combination e

theorem transition_regular_a (TS:GlobalTwist S)(TR:GlobalTwist R):
    EqOn (nativeRegularFields S TS).a ((nativeRegularFields R TR).a∘affineMap E)
      closedOrbitRect2:=by
  intro p hp
  change Real.log (S.v₀ p)=Real.log (R.v₀ (affineMap E p))
  rw [transition_regular_vProfile E hp]
  rfl

theorem fixedSpin_regular_r (TS:GlobalTwist S)(TR:GlobalTwist R)
    (hJ:TS.J=TR.J)(hJne:TS.J≠0):
    EqOn (nativeRegularFields S TS).r (fun p=>(nativeRegularFields R TR).r (affineMap E p)+Real.log I.s)
      closedOrbitRect2:=by
  intro p hp
  change Real.log (S.u₀ p)+Real.log (S.v₀ p)=
    Real.log (R.u₀ (affineMap E p))+Real.log (R.v₀ (affineMap E p))+Real.log I.s
  rw [fixedSpin_regular_uProfile E TS TR hJ hJne hp,transition_regular_vProfile E hp,
    Real.log_mul I.s_pos.ne' (uProfile_pos R (affineMap E p)).ne']
  simp only [Function.comp_apply]
  ring

theorem fixedSpin_regular_b (TS:GlobalTwist S)(TR:GlobalTwist R):
    EqOn (nativeRegularFields S TS).b ((nativeRegularFields R TR).b∘affineMap E)
      closedOrbitRect2:=conformal_profile E

theorem fixedSpin_regular_W (TS:GlobalTwist S)(TR:GlobalTwist R)
    (hJ:TS.J=TR.J)(hJne:TS.J≠0):
    EqOn (nativeRegularFields S TS).W (fun p=>sy E*(nativeRegularFields R TR).W (affineMap E p))
      closedOrbitRect2:=by
  refine (show EqOn (nativeRegularFields S TS).W (fun p=>sy E*(nativeRegularFields R TR).W (affineMap E p))
    Exterior from ?_).of_subset_closure
    (nativeRegularFields S TS).W_smooth.continuous.continuousOn
    (continuous_const.mul ((nativeRegularFields R TR).W_smooth.continuous.comp (affine_smooth E).continuous)).continuousOn
    exterior_subset_closed (exterior_closure.symm ▸ Subset.rfl)
  intro p hp
  have e:=fixedSpin_twist_profile E TS TR hJ hJne (exterior_subset_closed hp)
  have hS:=congrFun (nativeRegularFields_twist S TS) p
  have hR:=congrFun (nativeRegularFields_twist R TR) (affineMap E p)
  have hsin:Real.sin (affineMap E p).2=Real.sin p.2:=polar_transition_sin E p.2
  have hcos:Real.cos (affineMap E p).2=sy E*Real.cos p.2:=polar_transition_cos E p.2
  have hRef:sy E*referenceTwist TR.J (affineMap E p)=referenceTwist TS.J p:=by
    unfold referenceTwist
    rw [hcos,hJ]
    rcases sy_cases E with hs|hs <;> rw [hs] <;> ring
  change TS.Y p=sy E*TR.Y (affineMap E p) at e
  rw [←hS,←hR,RegularTrialFields.twist,RegularTrialFields.twist,hsin,mul_add,hRef] at e
  apply mul_left_cancel₀ (pow_ne_zero 4 (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne')
  linear_combination e

private theorem rectangle_continuous_integrable {f:OrbitPlane→ℝ}(h:Continuous f):
    IntegrableOn f closedOrbitRect2 volume:=
  h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem fixedSpin_rectangleIntegral_comp (TS:GlobalTwist S)(TR:GlobalTwist R)
    (hJ:TS.J=TR.J)(hJne:TS.J≠0){f:OrbitPlane→ℝ}(hf:Continuous f):
    (∫ p in closedOrbitRect2,f (affineMap E p))=∫ p in closedOrbitRect2,f p:=by
  have H:=rectangle_continuous_integrable hf
  have G:=rectangle_continuous_integrable (hf.comp (affine_smooth E).continuous)
  change IntegrableOn (fun p=>f (affineMap E p)) closedOrbitRect2 volume at G
  unfold closedOrbitRect2 at H G ⊢
  rw [Measure.volume_eq_prod ℝ ℝ] at H G ⊢
  rw [setIntegral_prod _ G,setIntegral_prod _ H]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  simp_rw [fixedSpin_affineMap E TS TR hJ hJne]
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le Real.pi_pos.le,←intervalIntegral.integral_of_le Real.pi_pos.le]
  exact integrate_polar_reflection E (fun y=>f (x,y))

theorem rectangleIntegral_const (c:ℝ):
    (∫ _p:OrbitPlane in closedOrbitRect2,c)=Real.pi^2*c:=by
  have H:=rectangle_continuous_integrable (f:=fun _=>c) continuous_const
  unfold closedOrbitRect2 at H ⊢
  rw [Measure.volume_eq_prod ℝ ℝ] at H ⊢
  rw [setIntegral_prod _ H]
  have h(d:ℝ):(∫ _t:ℝ in Icc 0 Real.pi,d)=Real.pi*d:=by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_const]
    simp
  simp_rw [h]
  ring

theorem normalizedModel_timeScale_eq_one (E:Extension I)(TS:GlobalTwist S)(TR:GlobalTwist R)
    (hJ:TS.J=TR.J)(hJne:TS.J≠0)
    (hnorm:(∫p in closedOrbitRect2,(nativeRegularFields S TS).r p)=
      ∫p in closedOrbitRect2,(nativeRegularFields R TR).r p):
    I.s=1:=by
  let F:=nativeRegularFields S TS
  let G:=nativeRegularFields R TR
  have H:=setIntegral_congr_fun (μ:=volume) (show MeasurableSet closedOrbitRect2 from measurableSet_Icc.prod measurableSet_Icc)
    (fixedSpin_regular_r E TS TR hJ hJne)
  change (∫p in closedOrbitRect2,F.r p)=∫p in closedOrbitRect2,G.r (affineMap E p)+Real.log I.s at H
  have hG : IntegrableOn (fun p=>G.r (affineMap E p)) closedOrbitRect2 volume :=
    rectangle_continuous_integrable (G.r_smooth.continuous.comp (affine_smooth E).continuous)
  have hC : IntegrableOn (fun _ : OrbitPlane=>Real.log I.s) closedOrbitRect2 volume :=
    rectangle_continuous_integrable continuous_const
  rw [integral_add hG hC,fixedSpin_rectangleIntegral_comp E TS TR hJ hJne G.r_smooth.continuous,
    rectangleIntegral_const] at H
  change (∫ p in closedOrbitRect2,F.r p)=∫p in closedOrbitRect2,G.r p at hnorm
  have hh:Real.pi^2*Real.log I.s=0:=by linarith only [hnorm,H]
  have hl:= (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ Real.pi_ne_zero)
  rw [←Real.exp_log I.s_pos,hl,Real.exp_zero]

/-- Equality of the literal normalized regular trial fields, up to
the only possible polar reflection and the corresponding twist
sign. The hypothesis is an actual equivariant spacetime isometry,
not equality of formal model parameters. -/
theorem normalizedModel_regular_profiles (TS:GlobalTwist S)(TR:GlobalTwist R)
    (hJ:TS.J=TR.J)(hJne:TS.J≠0)
    (hnorm:(∫p in closedOrbitRect2,(nativeRegularFields S TS).r p)=
      ∫p in closedOrbitRect2,(nativeRegularFields R TR).r p):
    S.μ=R.μ ∧ I.s=1 ∧ sx E=1 ∧ x0 E=0 ∧
    EqOn (nativeRegularFields S TS).r ((nativeRegularFields R TR).r∘affineMap E) closedOrbitRect2 ∧
    EqOn (nativeRegularFields S TS).a ((nativeRegularFields R TR).a∘affineMap E) closedOrbitRect2 ∧
    EqOn (nativeRegularFields S TS).b ((nativeRegularFields R TR).b∘affineMap E) closedOrbitRect2 ∧
    EqOn (nativeRegularFields S TS).W (fun p=>sy E*(nativeRegularFields R TR).W (affineMap E p)) closedOrbitRect2:=by
  have hs:=normalizedModel_timeScale_eq_one E TS TR hJ hJne hnorm
  refine ⟨(affine_orbit E).1,hs,fixedSpin_sx_eq_one E TS TR hJ hJne,fixedSpin_x0_eq_zero E TS TR hJ hJne,
    ?_,transition_regular_a E TS TR,fixedSpin_regular_b E TS TR,fixedSpin_regular_W E TS TR hJ hJne⟩
  intro p hp
  have h:=fixedSpin_regular_r E TS TR hJ hJne hp
  simpa [hs] using h

end TruthMines.Results.KerrDeSitterUniqueness.Transition
end
