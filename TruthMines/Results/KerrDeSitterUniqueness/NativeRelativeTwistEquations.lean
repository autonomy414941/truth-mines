/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTargetSemilinearEquations
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedFieldEquations
import Mathlib.Tactic

/-! # Weighted identities for the actual relative twist

For X=exp(2p) and a constant axis twist Y_ax, b=(Y-Y_ax)/X.
Equations (2.1)--(2.4) for the physical normalized orbit
derivatives follow from the genuine target equations by the
existing drift chain/product rules. The quantity called q in
these identities is 2 targetPotential, not the logarithmic field
A.q. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The normalized twist on the target region of positive axial radius. -/
def targetRelativeTwist (A:TargetBackground)(Yax:ℝ)(z:OrbitPlane):ℝ :=
  (A.Y z-Yax)*Real.exp (-2*A.p z)

/-- Strictly positive off the axes for the actual positive cosmological constant. -/
def targetRelativeTwistCoefficient (μ:ℝ)(A:TargetBackground)(z:OrbitPlane):ℝ :=
  2*targetPotential A z+4*targetGradientDot μ A.p A.p z+4*targetTwistEnergy μ A z

theorem targetRelativeTwistCoefficient_pos (μ:ℝ)(A:TargetBackground)(hΛ:0<A.Λ)(z:OrbitPlane):
    0<targetRelativeTwistCoefficient μ A z:=by
  have hq:0<targetPotential A z:=mul_pos hΛ (Real.exp_pos _)
  have hP:0≤targetGradientDot μ A.p A.p z:=by
    unfold targetGradientDot
    exact Finset.sum_nonneg (fun _ _=>mul_self_nonneg _)
  have hT:0≤targetTwistEnergy μ A z:=by
    rw [targetTwistEnergy_eq_sum_B]
    exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  unfold targetRelativeTwistCoefficient
  linarith

private theorem drift_target_form (μ:ℝ)(A:TargetBackground){f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f z):
    drift μ A.ρ f z=laplacian μ f z+targetGradientDot μ A.ρ f z/A.ρ z:=by
  unfold drift
  rw [laplacian_eq_dsum μ hf,dot_eq_dsum μ]
  rfl

private theorem rel_exp_deriv (t:ℝ):
    HasDerivAt (fun x:ℝ=>Real.exp (-2*x)) (-2*Real.exp (-2*t)) t:=by
  simpa only [id_eq,mul_one,one_mul,mul_comm] using ((hasDerivAt_id t).const_mul (-2:ℝ)).exp

private theorem rel_exp_deriv₂ (t:ℝ):
    HasDerivAt (fun x:ℝ=>-2*Real.exp (-2*x)) (4*Real.exp (-2*t)) t:=by
  convert (rel_exp_deriv t).const_mul (-2:ℝ) using 1
  ring

private theorem rel_shift_deriv (Yax t:ℝ):
    HasDerivAt (fun x:ℝ=>x-Yax) 1 t:=(hasDerivAt_id t).sub_const Yax

theorem targetRelativeTwist_smoothAt (A:TargetBackground)(Yax:ℝ){z:OrbitPlane}
    (ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z):
    ContDiffAt ℝ ∞ (targetRelativeTwist A Yax) z:=
  (Ys.sub contDiffAt_const).mul (Real.contDiff_exp.comp_contDiffAt z (contDiffAt_const.mul ps))

/-- Genuine physical first derivatives of the actual b field.
Equivalently, X⁻¹ D_i Y=D_i b+2 b D_i p. -/
theorem targetRelativeTwist_gradient (μ:ℝ)(A:TargetBackground)(Yax:ℝ){z:OrbitPlane}
    (ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z)(i:Fin 2):
    d μ i (targetRelativeTwist A Yax) z=
      Real.exp (-2*A.p z)*d μ i A.Y z-2*targetRelativeTwist A Yax z*d μ i A.p z:=by
  let e:OrbitPlane→ℝ:=fun w=>Real.exp (-2*A.p w)
  have es:ContDiffAt ℝ ∞ e z:=Real.contDiff_exp.comp_contDiffAt z (contDiffAt_const.mul ps)
  have ed:d μ i e z= -2*e z*d μ i A.p z:=by
    change d μ i (fun w=>Real.exp (-2*A.p w)) z=_
    rw [d_exponential μ i (f:=fun w=>-2*A.p w) ((differentiableAt_const (-2:ℝ)).mul (ps.differentiableAt (by simp))),
      d_scale μ i (-2) (ps.differentiableAt (by simp))]
    unfold e
    ring
  have yd:d μ i (fun w=>A.Y w-Yax) z=d μ i A.Y z:=by
    rw [d_difference μ i (Ys.differentiableAt (by simp)) (differentiableAt_const Yax)]
    simp [d,directional_const]
  change d μ i (fun w=>(A.Y w-Yax)*e w) z=_
  rw [d_product μ i ((Ys.sub contDiffAt_const).differentiableAt (by simp)) (es.differentiableAt (by simp)),yd,ed]
  unfold targetRelativeTwist e
  ring

/-- The normalized scalar and relative-twist equations at every
positive-density point of the actual target system. -/
theorem targetRelativeTwist_weighted_equation (μ:ℝ)(A:TargetBackground)(Yax:ℝ){z:OrbitPlane}
    (ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z)
    (hρ:0<A.ρ z)(heq:TargetEquationsAt μ A z):
    drift μ A.ρ A.p z= -targetPotential A z-2*targetTwistEnergy μ A z ∧
    drift μ A.ρ (targetRelativeTwist A Yax) z=
      targetRelativeTwistCoefficient μ A z*targetRelativeTwist A Yax z:=by
  obtain ⟨_,hp,_,hy⟩:=targetEquations_semilinear μ A ρs ps Ys hρ heq
  have hdp:drift μ A.ρ A.p z= -targetPotential A z-2*targetTwistEnergy μ A z:=by
    rw [drift_target_form μ A ps,hp]
    ring
  have hdy:drift μ A.ρ A.Y z=4*targetGradientDot μ A.p A.Y z:=by
    rw [drift_target_form μ A Ys,hy]
    ring
  refine ⟨hdp,?_⟩
  let e:OrbitPlane→ℝ:=fun w=>Real.exp (-2*A.p w)
  let u:OrbitPlane→ℝ:=fun w=>A.Y w-Yax
  have es:ContDiffAt ℝ ∞ e z:=Real.contDiff_exp.comp_contDiffAt z (contDiffAt_const.mul ps)
  have us:ContDiffAt ℝ ∞ u z:=Ys.sub contDiffAt_const
  have de:drift μ A.ρ e z=
      4*e z*targetGradientDot μ A.p A.p z-2*e z*drift μ A.ρ A.p z:=by
    have H:=drift_chain μ A.ρ (f:=A.p) (φ:=fun x:ℝ=>Real.exp (-2*x))
      (φ':=fun x:ℝ=>-2*Real.exp (-2*x)) (t:=4*e z) (ps.of_le (by simp))
      (Eventually.of_forall rel_exp_deriv) (rel_exp_deriv₂ (A.p z))
    change drift μ A.ρ e z=_
    rw [dot_eq_dsum μ] at H
    unfold targetGradientDot
    convert H using 1
    dsimp [e]
    ring
  have du:drift μ A.ρ u z=drift μ A.ρ A.Y z:=by
    have H:=drift_chain μ A.ρ (f:=A.Y) (φ:=fun t:ℝ=>t-Yax) (φ':=fun _=>1)
      (t:=0) (Ys.of_le (by simp)) (Eventually.of_forall (rel_shift_deriv Yax))
      (hasDerivAt_const (A.Y z) (1:ℝ))
    change drift μ A.ρ u z= _
    simpa using H
  have cross:conformalDot μ u e z= -2*e z*targetGradientDot μ A.p A.Y z:=by
    change conformalDot μ u (fun w=>Real.exp (-2*A.p w)) z=_
    rw [dot_chain_right μ u (ps.differentiableAt (by simp)) (rel_exp_deriv (A.p z)),
      dot_comm μ u A.p]
    change _ * conformalDot μ A.p (fun w=>A.Y w-Yax) z=_
    rw [dot_chain_right μ A.p (Ys.differentiableAt (by simp)) (rel_shift_deriv Yax (A.Y z)),dot_eq_dsum μ]
    unfold targetGradientDot e
    ring
  change drift μ A.ρ (fun w=>u w*e w) z=_
  rw [drift_mul μ A.ρ (us.of_le (by simp)) (es.of_le (by simp)),du,de,cross,hdy,hdp]
  unfold targetRelativeTwistCoefficient targetRelativeTwist u e
  ring

/-- In the exact gradient normalization of the native target,
4T is the square of Db+2b Dp. -/
theorem targetRelativeTwist_twistEnergy_identity (μ:ℝ)(A:TargetBackground)(Yax:ℝ){z:OrbitPlane}
    (ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z):
    4*targetTwistEnergy μ A z=∑i:Fin 2,
      (d μ i (targetRelativeTwist A Yax) z+2*targetRelativeTwist A Yax z*d μ i A.p z)^2:=by
  simp_rw [targetRelativeTwist_gradient μ A Yax ps Ys]
  unfold targetTwistEnergy targetGradientDot
  have E:Real.exp (-4*A.p z)=(Real.exp (-2*A.p z))^2:=by
    rw [show -4*A.p z=(-2*A.p z)+(-2*A.p z) by ring,Real.exp_add,pow_two]
  rw [E]
  simp only [Fin.sum_univ_two]
  ring

/-- The square identity (2.4), with both sides given by the
literal weighted target operator and physical coordinates. -/
theorem targetRelativeTwist_square_identity (μ:ℝ)(A:TargetBackground)(Yax:ℝ){z:OrbitPlane}
    (ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z)
    (hρ:0<A.ρ z)(heq:TargetEquationsAt μ A z):
    drift μ A.ρ (fun w=>(targetRelativeTwist A Yax w)^2) z-4*targetTwistEnergy μ A z=
      (∑i:Fin 2,(d μ i (targetRelativeTwist A Yax) z-2*targetRelativeTwist A Yax z*d μ i A.p z)^2)+
      2*(targetRelativeTwist A Yax z)^2*(2*targetPotential A z+4*targetTwistEnergy μ A z):=by
  let b:=targetRelativeTwist A Yax
  have bs:ContDiffAt ℝ 2 b z:=(targetRelativeTwist_smoothAt A Yax ps Ys).of_le (by simp)
  have hb:drift μ A.ρ b z=targetRelativeTwistCoefficient μ A z*b z:=
    (targetRelativeTwist_weighted_equation μ A Yax ρs ps Ys hρ heq).2
  have hT:=targetRelativeTwist_twistEnergy_identity μ A Yax ps Ys
  change drift μ A.ρ (fun w=>(b w)^2) z-4*targetTwistEnergy μ A z=_
  simp_rw [pow_two]
  rw [drift_mul μ A.ρ bs bs,hb,dot_eq_dsum μ]
  unfold targetRelativeTwistCoefficient targetGradientDot at *
  simp only [Fin.sum_univ_two] at *
  linear_combination -hT

theorem targetRelativeTwist_square_ge (μ:ℝ)(A:TargetBackground)(Yax:ℝ){z:OrbitPlane}
    (ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z)
    (hρ:0<A.ρ z)(hΛ:0<A.Λ)(heq:TargetEquationsAt μ A z):
    4*targetTwistEnergy μ A z≤drift μ A.ρ (fun w=>(targetRelativeTwist A Yax w)^2) z:=by
  have H:=targetRelativeTwist_square_identity μ A Yax ρs ps Ys hρ heq
  have hq:0<targetPotential A z:=mul_pos hΛ (Real.exp_pos _)
  have hT:0≤targetTwistEnergy μ A z:=by
    rw [targetTwistEnergy_eq_sum_B]
    exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hN:0≤(∑i:Fin 2,(d μ i (targetRelativeTwist A Yax) z-2*targetRelativeTwist A Yax z*d μ i A.p z)^2)+
      2*(targetRelativeTwist A Yax z)^2*(2*targetPotential A z+4*targetTwistEnergy μ A z):=
    add_nonneg (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by positivity))
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
