/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBlowupWindowEnergy
import Mathlib.Tactic

/-! # Integrability of the actual rescaled window energy

A companion to the unit-window bound: the nonnegative energy is genuinely
integrable on each contained disk, so the numerical bound is not relying
on the default value of a Bochner integral of a nonintegrable function.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem blowupAffine_mem_ball_iff (z₀ z : E₂) {r : ℝ} (hr : 0<r) (R : ℝ) :
    blowupAffine z₀ r z∈ball z₀ (r*R) ↔ z∈ball (0:E₂) R := by
  rw [mem_ball,mem_ball,blowupAffine,dist_eq_norm,add_sub_cancel_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos hr,dist_eq_norm,sub_zero]
  exact mul_lt_mul_iff_right₀ hr

theorem integrableOn_blowupAffine_ball {f : E₂→ℝ} {z₀ : E₂} {r R : ℝ} (hr : 0<r)
    (hf : IntegrableOn f (ball z₀ (r*R)) volume) :
    IntegrableOn (fun z=>f (blowupAffine z₀ r z)) (ball (0:E₂) R) volume := by
  let g := (ball z₀ (r*R)).indicator f
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_ball).2 hf
  have htrans : Integrable (fun z=>g (z+z₀)) volume :=
    ((measurePreserving_add_right (volume : Measure E₂) z₀).integrable_comp_emb
      (Homeomorph.addRight z₀).measurableEmbedding).2 hg
  have hs := htrans.comp_smul hr.ne'
  have he : (fun z : E₂=>g (r • z+z₀))=
      (ball (0:E₂) R).indicator (fun z=>f (blowupAffine z₀ r z)) := by
    funext z
    change (ball z₀ (r*R)).indicator f (blowupAffine z₀ r z)=_
    by_cases h : z∈ball (0:E₂) R
    · rw [indicator_of_mem ((blowupAffine_mem_ball_iff z₀ z hr R).2 h),indicator_of_mem h]
    · rw [indicator_of_notMem (fun hh=>h ((blowupAffine_mem_ball_iff z₀ z hr R).1 hh)),
        indicator_of_notMem h]
  rw [he] at hs
  exact (integrable_indicator_iff measurableSet_ball).1 hs

theorem physicalHyperbolicEnergy_continuousOn (S : Space) (T : GlobalTwist S) :
    ContinuousOn (hyperbolicEnergy (physicalCoord S T 1) (physicalCoord S T 3))
      (interiorDomain2 S) := by
  intro z hz
  have hO := (interiorDomain2_open S).mem_nhds hz
  have hp := (physicalCoord_smoothOn S T 1).contDiffAt hO
  have hY := (physicalCoord_smoothOn S T 3).contDiffAt hO
  have hDP (i : Fin 2) : ContinuousAt (partialDeriv i (physicalCoord S T 1)) z :=
    ((hp.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).continuousAt
  have hDY (i : Fin 2) : ContinuousAt (partialDeriv i (physicalCoord S T 3)) z :=
    ((hY.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).continuousAt
  have hZ (i : Fin 2) : ContinuousAt (hyperbolicZ (physicalCoord S T 1) (physicalCoord S T 3) i) z := by
    unfold hyperbolicZ
    exact (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul hp.continuousAt))).mul (hDY i)
  apply ContinuousAt.continuousWithinAt
  unfold hyperbolicEnergy gradSq
  simp only [Fin.sum_univ_two]
  exact (((hDP 0).pow 2).add ((hDP 1).pow 2)).add (((hZ 0).pow 2).add ((hZ 1).pow 2))

/-- The actual physical energy has finite integral on any disk lying in
an interior strip window, by domination by the established density. -/
theorem physicalHyperbolicEnergy_integrableOn_window (S : Space) (T : GlobalTwist S)
    {a b c d : ℝ} (ha : 0≤a) (hb : b≤Real.pi) (hc : 0<c) (hd : d<Real.pi)
    (z₀ : E₂) (r R : ℝ)
    (hInt : ball z₀ (r*R)⊆interiorDomain2 S)
    (hBall : ball z₀ (r*R)⊆physicalTargetPoint S ⁻¹' (Icc a b ×ˢ Icc c d)) :
    IntegrableOn (hyperbolicEnergy (physicalCoord S T 1) (physicalCoord S T 3))
      (ball z₀ (r*R)) volume := by
  let B := Icc a b ×ˢ Icc c d
  have hi : IntegrableOn (compactnessInteriorDensity S T) B volume :=
    (compactnessInterior_strip_integrable S T hc hd).mono_set
      (fun z hz=>⟨⟨ha.trans hz.1.1,hz.1.2.trans hb⟩,hz.2⟩)
  have hip := (physicalTargetPoint_integrableOn S hi).mono_set hBall
  apply hip.mono' (((physicalHyperbolicEnergy_continuousOn S T).mono hInt).aestronglyMeasurable measurableSet_ball)
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (hyperbolicEnergy_nonneg _ _ _)]
  exact physicalEnergy_le_interiorDensity S T (hInt hz)

/-- The exact scaled energy is IntegrableOn the whole rescaled disk under
the true finite-window assumptions, independently of J or Λ bounds. -/
theorem nativeBlowupEnergy_integrableOn_window (S : Space) (T : GlobalTwist S)
    {a b c d : ℝ} (ha : 0≤a) (hb : b≤Real.pi) (hc : 0<c) (hd : d<Real.pi)
    (z₀ : E₂) {r R : ℝ} (hr : 0<r)
    (hInt : ball z₀ (r*R)⊆interiorDomain2 S)
    (hBall : ball z₀ (r*R)⊆physicalTargetPoint S ⁻¹' (Icc a b ×ˢ Icc c d)) :
    IntegrableOn (hyperbolicEnergy (blowupP S T z₀ r) (blowupY S T z₀ r))
      (ball (0:E₂) R) volume := by
  have hI := physicalHyperbolicEnergy_integrableOn_window S T ha hb hc hd z₀ r R hInt hBall
  have h : IntegrableOn (fun z=>r^2*hyperbolicEnergy (physicalCoord S T 1)
      (physicalCoord S T 3) (blowupAffine z₀ r z)) (ball (0:E₂) R) volume :=
    (integrableOn_blowupAffine_ball hr hI).const_mul (r^2)
  apply IntegrableOn.congr_fun h _ measurableSet_ball
  intro z hz
  exact (hyperbolicEnergy_blowup S T (hInt (blowupAffine_mem_ball hr hz))).symm

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
