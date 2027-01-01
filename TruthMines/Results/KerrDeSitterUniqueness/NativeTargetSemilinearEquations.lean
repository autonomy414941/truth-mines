/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTargetBackground
import Mathlib.Tactic

/-! # Constant-principal target equations

On the region of positive radius the true target-frame equations
are equivalent in the forward direction to the explicit scalar
semilinear system in (ρ,p,q,Y). All differentiations use the
original physical direction operator with its modulus. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable (μ : ℝ) (A : TargetBackground)

/-- Physical Euclidean gradient pairing in the normalized orbit
directions. -/
def targetGradientDot (f g : OrbitPlane → ℝ) (z : OrbitPlane) : ℝ :=
  ∑ i, d μ i f z * d μ i g z

/-- The exact nonnegative twist contribution to the semilinear
source. -/
def targetTwistEnergy (z : OrbitPlane) : ℝ :=
  (1/4:ℝ) * Real.exp (-4*A.p z) * targetGradientDot μ A.Y A.Y z

theorem targetTwistEnergy_eq_sum_B (z : OrbitPlane) :
    targetTwistEnergy μ A z = ∑ i, (targetB μ A i z)^2 := by
  unfold targetTwistEnergy targetGradientDot
  simp only [targetB_eq,Fin.sum_univ_two]
  have hexp : Real.exp (-4*A.p z) = (Real.exp (-2*A.p z))^2 := by
    rw [show -4*A.p z = (-2*A.p z)+(-2*A.p z) by ring, Real.exp_add,pow_two]
  rw [hexp]
  ring

/-- Expand the weighted p-divergence using the actual product rule. -/
theorem targetDivergence_expand {z : OrbitPlane}
    (ρs : ContDiffAt ℝ ∞ A.ρ z) (ps : ContDiffAt ℝ ∞ A.p z) :
    targetDivergence μ A z = targetGradientDot μ A.ρ A.p z + A.ρ z*laplacian μ A.p z := by
  unfold targetDivergence targetGradientDot laplacian divergence
  simp only [Fin.sum_univ_two]
  rw [d_product μ 0 (ρs.differentiableAt (by simp)) ((d_smoothAt μ 0 ps).differentiableAt (by simp)),
    d_product μ 1 (ρs.differentiableAt (by simp)) ((d_smoothAt μ 1 ps).differentiableAt (by simp))]
  ring

private theorem targetTwist_flux_expand {z : OrbitPlane}
    (ρs : ContDiffAt ℝ ∞ A.ρ z) (ps : ContDiffAt ℝ ∞ A.p z) (Ys : ContDiffAt ℝ ∞ A.Y z) :
    (∑ i, d μ i (fun q ↦ A.ρ q*targetB μ A i q) z) =
      ((1/2:ℝ)*Real.exp (-2*A.p z)) *
        (targetGradientDot μ A.ρ A.Y z + A.ρ z*laplacian μ A.Y z -
          2*A.ρ z*targetGradientDot μ A.p A.Y z) := by
  let e (q : OrbitPlane) := (1/2:ℝ)*Real.exp (-2*A.p q)
  have es : ContDiffAt ℝ ∞ e z :=
    contDiffAt_const.mul (Real.contDiff_exp.comp_contDiffAt z (contDiffAt_const.mul ps))
  have ed (i : Fin 2) : d μ i e z = -2*e z*d μ i A.p z := by
    unfold e
    have e0 : ContDiffAt ℝ ∞ (fun q ↦ Real.exp (-2*A.p q)) z :=
      Real.contDiff_exp.comp_contDiffAt z (contDiffAt_const.mul ps)
    have pd2 : DifferentiableAt ℝ (fun q : OrbitPlane ↦ -2*A.p q) z :=
      (differentiableAt_const (c:=(-2:ℝ))).mul (ps.differentiableAt (by simp))
    rw [d_scale μ i (1/2:ℝ) (e0.differentiableAt (by simp)),
      d_exponential μ i pd2,
      d_scale μ i (-2) (ps.differentiableAt (by simp))]
    ring
  have eB (i : Fin 2) : targetB μ A i = fun q ↦ e q*d μ i A.Y q := funext (targetB_eq μ A i)
  have eD (i : Fin 2) :
      d μ i (targetB μ A i) z =
        -2*e z*d μ i A.p z*d μ i A.Y z + e z*d μ i (d μ i A.Y) z := by
    rw [eB i,d_product μ i (es.differentiableAt (by simp)) ((d_smoothAt μ i Ys).differentiableAt (by simp)),ed i]
  have H (i : Fin 2) :
      d μ i (fun q ↦ A.ρ q*targetB μ A i q) z =
        d μ i A.ρ z*(e z*d μ i A.Y z) +
        A.ρ z*(-2*e z*d μ i A.p z*d μ i A.Y z + e z*d μ i (d μ i A.Y) z) := by
    rw [d_product μ i (ρs.differentiableAt (by simp))
      ((targetB_smoothAt μ A i ps Ys).differentiableAt (by simp)), eD i]
    exact congrArg (fun r : ℝ ↦ d μ i A.ρ z*r +
      A.ρ z*(-2*e z*d μ i A.p z*d μ i A.Y z+e z*d μ i (d μ i A.Y) z))
      (congrFun (eB i) z)
  unfold targetGradientDot laplacian divergence
  simp only [Fin.sum_univ_two,H]
  change _ = e z*_
  ring

/-- The four genuine target equations imply the constant-principal
scalar system wherever ρ is strictly positive. In particular the
twist source contains both differentiated density and differentiated
exponential weight; the coefficient 4 is not a normalization
assumption. -/
theorem targetEquations_semilinear {z : OrbitPlane}
    (ρs : ContDiffAt ℝ ∞ A.ρ z) (ps : ContDiffAt ℝ ∞ A.p z)
    (Ys : ContDiffAt ℝ ∞ A.Y z) (hρ : 0 < A.ρ z)
    (heq : TargetEquationsAt μ A z) :
    laplacian μ A.ρ z = -2*targetPotential A z*A.ρ z ∧
    laplacian μ A.p z = -targetGradientDot μ A.ρ A.p z/A.ρ z -
      2*targetTwistEnergy μ A z - targetPotential A z ∧
    laplacian μ A.q z = -targetGradientDot μ A.p A.p z -
      targetTwistEnergy μ A z - targetPotential A z ∧
    laplacian μ A.Y z = -targetGradientDot μ A.ρ A.Y z/A.ρ z +
      4*targetGradientDot μ A.p A.Y z := by
  rcases heq with ⟨hR,hP,hY,hQ⟩
  have hP' := hP
  rw [targetDivergence_expand μ A ρs ps,← targetTwistEnergy_eq_sum_B μ A z] at hP'
  have hp :
      laplacian μ A.p z = -targetGradientDot μ A.ρ A.p z/A.ρ z -
        2*targetTwistEnergy μ A z - targetPotential A z := by
    apply (mul_right_cancel₀ hρ.ne')
    field_simp [hρ.ne']
    nlinarith [hP']
  have hq :
      laplacian μ A.q z = -targetGradientDot μ A.p A.p z -
        targetTwistEnergy μ A z - targetPotential A z := by
    rw [targetTwistEnergy_eq_sum_B]
    unfold targetGradientDot
    simp only [Fin.sum_univ_two] at hQ ⊢
    linarith
  let e := (1/2:ℝ)*Real.exp (-2*A.p z)
  have e0 : e ≠ 0 := ne_of_gt (by unfold e; positivity)
  have hRight : (∑ i, d μ i A.p z*targetB μ A i z) = e*targetGradientDot μ A.p A.Y z := by
    unfold targetGradientDot
    simp only [Fin.sum_univ_two,targetB_eq]
    unfold e
    ring
  rw [targetTwist_flux_expand μ A ρs ps Ys,hRight] at hY
  change e * _ = _ at hY
  have hE : e*(targetGradientDot μ A.ρ A.Y z + A.ρ z*laplacian μ A.Y z -
      4*A.ρ z*targetGradientDot μ A.p A.Y z) = 0 := by
    nlinarith only [hY]
  have hY' := (mul_eq_zero.mp hE).resolve_left e0
  have hy : laplacian μ A.Y z = -targetGradientDot μ A.ρ A.Y z/A.ρ z +
      4*targetGradientDot μ A.p A.Y z := by
    apply (mul_right_cancel₀ hρ.ne')
    field_simp [hρ.ne']
    nlinarith [hY']
  exact ⟨by linarith [hR],hp,hq,hy⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
