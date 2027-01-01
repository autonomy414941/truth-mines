/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMoserEnergy3
import Mathlib.Tactic

/-! The genuine concentric-ball Sobolev gain for smooth scalar
subsolutions. The cutoff is the canonical Euclidean smooth cutoff
with derivative bounded by the inverse gap of the two radii. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.MoserLocal

theorem continuous_integrableOn_ball3 {f:E→ℝ}(hf:Continuous f)(c:E)(r:ℝ):
    IntegrableOn f (ball c r):=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall

def moserStepConstant (κ:ℝ):ℝ:=
  sobolevConstant3^2*(8*κ^2+2)*ballCutoffGradConst^2

theorem moserStepConstant_nonneg (κ:ℝ):0≤moserStepConstant κ:=by
  unfold moserStepConstant
  positivity

/-- One increase of the integrability exponent by a factor of three,
in its ordinary integral form. -/
theorem moser_ball_step (a w:E→ℝ)(ha:ContDiff ℝ ∞ a)(hw:ContDiff ℝ ∞ w)
    (c:E){s r κ:ℝ}(hs:0<s)(hsr:s<r)(hκ:1≤κ)
    (hp:∀x∈closedBall c r,1/κ≤a x ∧ a x≤κ ∧ 0≤w x ∧ 0≤conductivityDiv a w x):
    (∫ x in ball c s,w x^6)≤(moserStepConstant κ/(r-s)^2*∫ x in ball c r,w x^2)^3:=by
  let η:=ballCutoff c s r
  let v:=fun x=>η x*w x
  let D:=ballCutoffGradConst/(r-s)
  have D0:0≤D:=div_nonneg ballCutoffGradConst_pos.le (sub_pos.mpr hsr).le
  have hη:IsSmoothTestOn (closedBall c r) η:=isSmoothTestOn_ballCutoff hs.le hsr Subset.rfl
  have hv:ContDiff ℝ ∞ v:=hη.1.mul hw
  have hvc:HasCompactSupport v:=hη.2.1.mul_right
  have Qc:Continuous (fun x=>w x^2*gradSq η x):=(hw.continuous.pow 2).mul
    (continuous_finsetSum _ fun i _=>(partialDeriv_smooth hη.1 i).continuous.pow 2)
  have hi:IntegrableOn (fun x=>w x^2*gradSq η x) (closedBall c r):=
    Qc.continuousOn.integrableOn_compact (isCompact_closedBall c r)
  have hi':IntegrableOn (fun x=>D^2*w x^2) (closedBall c r):=
    (continuous_const.mul (hw.continuous.pow 2)).continuousOn.integrableOn_compact (isCompact_closedBall c r)
  have heq:(∫ x in closedBall c r,w x^2*gradSq η x)=(∫ x,w x^2*gradSq η x):=by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have H(i:Fin 3):partialDeriv i η x=0:=(hη.partialDeriv_test i).eq_zero_of_notMem hx
    simp [gradSq,H]
  have Hq:(∫ x,w x^2*gradSq η x)≤D^2*∫ x in ball c r,w x^2:=by
    rw [←heq,←integral_const_mul]
    calc _≤∫ x in closedBall c r,D^2*w x^2:=by
          apply setIntegral_mono_on hi hi' measurableSet_closedBall
          intro x _
          have G:=sum_partialDeriv_sq_le_norm_fderiv_sq (f:=η) (x:=x)
          have hd:‖fderiv ℝ η x‖≤D:=norm_fderiv_ballCutoff_le hs.le hsr x
          have H:gradSq η x≤D^2:=G.trans (pow_le_pow_left₀ (norm_nonneg _) hd 2)
          nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg (w x))]
      _=_:=setIntegral_congr_set (ball_ae_eq_closedBall_of_pos c (hs.trans hsr)).symm
  have Henergy:=compactTest_energy a w η ha hw hη hκ hp
  have Hsob:=sobolev_six_cube v hv hvc
  have hvc6:HasCompactSupport (fun x=>v x^6):=by
    convert hvc.mul_right (f':=fun x=>v x^5) using 1
    funext x
    change v x^6=v x*v x^5
    ring
  have Hleft:(∫ x in ball c s,w x^6)≤∫ x,v x^6:=by
    calc _=∫ x in ball c s,v x^6:=by
          apply setIntegral_congr_fun measurableSet_ball
          intro x hx
          change w x^6=(ballCutoff c s r x*w x)^6
          rw [ballCutoff_eq_one_of_mem_closedBall hs.le hsr (ball_subset_closedBall hx),one_mul]
      _≤_:=setIntegral_le_integral ((hv.continuous.pow 6).integrable_of_hasCompactSupport
        hvc6) (Eventually.of_forall fun x=>by positivity)
  have Ebound:(∫ x,gradSq v x)≤(8*κ^2+2)*D^2*∫ x in ball c r,w x^2:=by
    calc _≤(8*κ^2+2)*∫ x,w x^2*gradSq η x:=Henergy
      _≤(8*κ^2+2)*(D^2*∫ x in ball c r,w x^2):=mul_le_mul_of_nonneg_left Hq (by positivity)
      _=_:=by ring
  have En:0≤∫ x,gradSq v x:=integral_nonneg fun x=>Finset.sum_nonneg fun i _=>sq_nonneg _
  refine Hleft.trans (Hsob.trans ?_)
  apply pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) En)
  calc sobolevConstant3^2*(∫ x,gradSq v x)≤
        sobolevConstant3^2*((8*κ^2+2)*D^2*∫ x in ball c r,w x^2):=
      mul_le_mul_of_nonneg_left Ebound (sq_nonneg _)
    _=_:=by unfold D moserStepConstant;field_simp [(sub_pos.mpr hsr).ne'];ring

end TruthMines.Results.KerrDeSitterUniqueness.MoserLocal
