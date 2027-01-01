/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistEquations

/-! # Exact reduced current identities

Use the actual weighted target equations and the true relative twist
gradient. The twist term in the conserved current is the physical
component ρ b B_i. No estimate on the normalized density or on a
semicircular trace is used. -/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def targetRelativeTwistFlux (μ:ℝ)(A:TargetBackground)(Yax:ℝ)(i:Fin 2)(z:OrbitPlane):ℝ :=
  A.ρ z*targetRelativeTwist A Yax z*targetB μ A i z

def targetHorizonCurrent (μ:ℝ)(A:TargetBackground)(i:Fin 2)(z:OrbitPlane):ℝ :=
  -2*(A.ρ z*d μ i A.p z)

def targetHorizonConserved (μ:ℝ)(A:TargetBackground)(Yax:ℝ)(i:Fin 2)(z:OrbitPlane):ℝ :=
  (d μ i A.ρ z+targetHorizonCurrent μ A i z)-2*targetRelativeTwistFlux μ A Yax i z

private theorem targetRelativeTwistFlux_smoothAt (μ:ℝ)(A:TargetBackground)(Yax:ℝ)
    (i:Fin 2){z:OrbitPlane}(ρs:ContDiffAt ℝ ∞ A.ρ z)
    (ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z):
    ContDiffAt ℝ ∞ (targetRelativeTwistFlux μ A Yax i) z :=
  (ρs.mul (targetRelativeTwist_smoothAt A Yax ps Ys)).mul (targetB_smoothAt μ A i ps Ys)

private theorem targetHorizonCurrent_smoothAt (μ:ℝ)(A:TargetBackground)(i:Fin 2)
    {z:OrbitPlane}(ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z):
    ContDiffAt ℝ ∞ (targetHorizonCurrent μ A i) z :=
  contDiffAt_const.mul (ρs.mul (d_smoothAt μ i ps))

theorem targetHorizonConserved_smoothAt (μ:ℝ)(A:TargetBackground)(Yax:ℝ)(i:Fin 2)
    {z:OrbitPlane}(ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z)
    (Ys:ContDiffAt ℝ ∞ A.Y z):
    ContDiffAt ℝ ∞ (targetHorizonConserved μ A Yax i) z :=
  ((d_smoothAt μ i ρs).add (targetHorizonCurrent_smoothAt μ A i ρs ps)).sub
    (contDiffAt_const.mul (targetRelativeTwistFlux_smoothAt μ A Yax i ρs ps Ys))

/-- The true divergence of the normalized twist current is 2ρT. -/
theorem targetRelativeTwistFlux_divergence (μ:ℝ)(A:TargetBackground)(Yax:ℝ)
    {z:OrbitPlane}(ρs:ContDiffAt ℝ ∞ A.ρ z)
    (ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z)
    (heq:TargetEquationsAt μ A z):
    divergence μ (targetRelativeTwistFlux μ A Yax) z=2*A.ρ z*targetTwistEnergy μ A z:=by
  let b:=targetRelativeTwist A Yax
  have bs:=targetRelativeTwist_smoothAt A Yax ps Ys
  have hd (i:Fin 2) : d μ i b z=2*targetB μ A i z-2*b z*d μ i A.p z:=by
    rw [targetRelativeTwist_gradient μ A Yax ps Ys i,targetB_eq]
    ring
  have h (i:Fin 2) :
      d μ i (targetRelativeTwistFlux μ A Yax i) z=
        (2*targetB μ A i z-2*b z*d μ i A.p z)*(A.ρ z*targetB μ A i z)+
          b z*d μ i (fun q=>A.ρ q*targetB μ A i q) z:=by
    rw [show targetRelativeTwistFlux μ A Yax i=
        (fun q=>b q*(A.ρ q*targetB μ A i q)) by funext q; unfold targetRelativeTwistFlux b; ring,
      d_product μ i (bs.differentiableAt (by simp))
        ((ρs.mul (targetB_smoothAt μ A i ps Ys)).differentiableAt (by simp)),hd]
  have hY:=heq.2.2.1
  unfold divergence
  simp_rw [h]
  rw [targetTwistEnergy_eq_sum_B]
  simp only [Fin.sum_univ_two] at hY ⊢
  linear_combination b z*hY

/-- In the horizon chart the uncorrected current has divergence
ρ(q_phys+4T), with q_phys=2 targetPotential. -/
theorem targetHorizonCurrent_divergence (μ:ℝ)(A:TargetBackground)
    {z:OrbitPlane}(ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z)
    (heq:TargetEquationsAt μ A z):
    divergence μ (targetHorizonCurrent μ A) z=
      A.ρ z*(2*targetPotential A z+4*targetTwistEnergy μ A z):=by
  have h (i:Fin 2) : d μ i (targetHorizonCurrent μ A i) z =
      -2*d μ i (fun w=>A.ρ w*d μ i A.p w) z :=
    d_scale μ i (-2) ((ρs.mul (d_smoothAt μ i ps)).differentiableAt (by simp))
  have hP:=heq.2.1
  unfold divergence
  simp_rw [h]
  rw [targetTwistEnergy_eq_sum_B]
  unfold targetDivergence at hP
  simp only [Fin.sum_univ_two] at hP ⊢
  linear_combination -2*hP

/-- The exact corrected horizon current is conserved. -/
theorem targetHorizonConserved_divergence (μ:ℝ)(A:TargetBackground)(Yax:ℝ)
    {z:OrbitPlane}(ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z)
    (Ys:ContDiffAt ℝ ∞ A.Y z)(heq:TargetEquationsAt μ A z):
    divergence μ (targetHorizonConserved μ A Yax) z=0:=by
  have h (i:Fin 2) :
      d μ i (targetHorizonConserved μ A Yax i) z=
        d μ i (d μ i A.ρ) z+d μ i (targetHorizonCurrent μ A i) z-
          2*d μ i (targetRelativeTwistFlux μ A Yax i) z:=by
    have hd:=d_smoothAt μ i ρs
    have hp:=targetHorizonCurrent_smoothAt μ A i ρs ps
    have hb:=targetRelativeTwistFlux_smoothAt μ A Yax i ρs ps Ys
    unfold targetHorizonConserved
    rw [d_difference μ i ((hd.add hp).differentiableAt (by simp))
      ((contDiffAt_const.mul hb).differentiableAt (by simp)),
      d_sumTwo μ i (hd.differentiableAt (by simp)) (hp.differentiableAt (by simp)),
      d_scale μ i 2 (hb.differentiableAt (by simp))]
  have hR:=heq.1
  have hP:=targetHorizonCurrent_divergence μ A ρs ps heq
  have hB:=targetRelativeTwistFlux_divergence μ A Yax ρs ps Ys heq
  unfold laplacian divergence at hR
  unfold divergence at hP hB ⊢
  simp_rw [h]
  simp only [Fin.sum_univ_two] at hR hP hB ⊢
  nlinarith only [hR,hP,hB]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
