/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.WilsonTwoCutBlocks
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredHolonomyProjection
import Mathlib.Tactic.Ring

/-!
# Actual Wilson aggregate holonomy projection

The spin-dependent cut selection does not depend on the gauge
field. Both coefficient families therefore acquire the same
cut-dependent phases as the staggered coefficients, while the
positive-half Dirac blocks are constant in the crossing angle.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory
open scoped BigOperators Matrix ComplexConjugate Interval
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

def wilsonLeftEnabled (α : Fin 4) (M : ℕ) (p : HalfSpin L α M) : Bool :=
  decide (((p.1.1 α).val = 1 ∧ 2 ≤ p.2.val) ∨ ((p.1.1 α).val = M ∧ p.2.val < 2))

def wilsonRightEnabled (α : Fin 4) (M : ℕ) (p : HalfSpin L α M) : Bool :=
  decide (((p.1.1 α).val = 1 ∧ p.2.val < 2) ∨ ((p.1.1 α).val = M ∧ 2 ≤ p.2.val))

omit [∀ μ, NeZero (L μ)] in
theorem wilsonCrossC_mask (α : Fin 4) (M : ℕ) (hM : 2 ≤ M)
    (κ : ℝ) (U : Link4D L → ℂ) (p : HalfSpin L α M) :
    wilsonCrossC α M κ U p =
      if wilsonLeftEnabled α M p then (4 * (κ : ℂ)) * staggeredCrossCoefficient α M U p.1 else 0 := by
  by_cases hfirst : (p.1.1 α).val = 1
  · by_cases hi : 2 ≤ p.2.val
    · simp [wilsonCrossC, wilsonLeftEnabled, staggeredCrossCoefficient, hfirst, hi]
      ring
    · simp [wilsonCrossC, wilsonLeftEnabled, hfirst, hi, show 1 ≠ M by omega]
  · by_cases hsecond : (p.1.1 α).val = M
    · by_cases hi : p.2.val < 2
      · simp [wilsonCrossC, wilsonLeftEnabled, staggeredCrossCoefficient, hsecond, hi,
          show M ≠ 1 by omega]
        ring
      · simp [wilsonCrossC, wilsonLeftEnabled, hsecond, hi, show M ≠ 1 by omega]
    · simp [wilsonCrossC, wilsonLeftEnabled, hfirst, hsecond]

omit [∀ μ, NeZero (L μ)] in
theorem wilsonCrossD_mask (α : Fin 4) (M : ℕ) (hM : 2 ≤ M)
    (κ : ℝ) (U : Link4D L → ℂ) (p : HalfSpin L α M) :
    wilsonCrossD α M κ U p =
      if wilsonRightEnabled α M p then (4 * (κ : ℂ)) * staggeredCrossCoefficient α M U p.1 else 0 := by
  by_cases hfirst : (p.1.1 α).val = 1
  · by_cases hi : p.2.val < 2
    · simp [wilsonCrossD, wilsonRightEnabled, staggeredCrossCoefficient, hfirst, hi]
      ring
    · simp [wilsonCrossD, wilsonRightEnabled, hfirst, hi, show 1 ≠ M by omega]
  · by_cases hsecond : (p.1.1 α).val = M
    · by_cases hi : 2 ≤ p.2.val
      · simp [wilsonCrossD, wilsonRightEnabled, staggeredCrossCoefficient, hsecond, hi,
          show M ≠ 1 by omega]
        ring
      · simp [wilsonCrossD, wilsonRightEnabled, hsecond, hi, show M ≠ 1 by omega]
    · simp [wilsonCrossD, wilsonRightEnabled, hfirst, hsecond]

def wilsonFirstCut (α : Fin 4) (M : ℕ) (p : HalfSpin L α M) : Bool :=
  staggeredFirstCut α M p.1

theorem wilsonCrossC_holonomy (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (κ : ℝ) (U : Link4D L → ℂ) (θ : ℝ) (p : HalfSpin L α M) :
    wilsonCrossC α M κ (crossingHolonomyLinks α M U θ) p =
      (wilsonCrossC α M κ U p *
        harmonicCharacter θ (-(firstCutFrequency (wilsonFirstCut α M) p))) * halfAnglePhase θ := by
  rw [wilsonCrossC_mask α M hM, wilsonCrossC_mask α M hM,
    staggeredCrossCoefficient_holonomy α M hL hM]
  change _ = ( _ * harmonicCharacter θ (-(firstCutFrequency (staggeredFirstCut α M) p.1))) *
    halfAnglePhase θ
  split_ifs <;> ring

theorem wilsonCrossD_holonomy (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (κ : ℝ) (U : Link4D L → ℂ) (θ : ℝ) (p : HalfSpin L α M) :
    wilsonCrossD α M κ (crossingHolonomyLinks α M U θ) p =
      (wilsonCrossD α M κ U p *
        harmonicCharacter θ (-(firstCutFrequency (wilsonFirstCut α M) p))) * halfAnglePhase θ := by
  rw [wilsonCrossD_mask α M hM, wilsonCrossD_mask α M hM,
    staggeredCrossCoefficient_holonomy α M hL hM]
  change _ = ( _ * harmonicCharacter θ (-(firstCutFrequency (staggeredFirstCut α M) p.1))) *
    halfAnglePhase θ
  split_ifs <;> ring

theorem wilsonPositiveBlock_congr_positive (α : Fin 4) (M : ℕ)
    (hL : L α = 2 * M) (hM : 2 ≤ M) (κ : ℝ) (U V : Link4D L → ℂ)
    (hUV : ∀ p, AxisPosLink α M p → U p = V p) :
    wilsonPositiveBlock α M κ U = wilsonPositiveBlock α M κ V := by
  ext p q
  change wilsonSpinMatrix (axisGamma α) κ U (p.1.1,p.2) (q.1.1,q.2) =
    wilsonSpinMatrix (axisGamma α) κ V (p.1.1,p.2) (q.1.1,q.2)
  rw [wilsonSpinMatrix_entry, wilsonSpinMatrix_entry]
  congr 2
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hf : (if q.1.1 = shiftSite p.1.1 μ then U (p.1.1, μ) * (1 + axisGamma α μ) p.2 q.2 else 0) =
      if q.1.1 = shiftSite p.1.1 μ then V (p.1.1, μ) * (1 + axisGamma α μ) p.2 q.2 else 0 := by
    by_cases h : q.1.1 = shiftSite p.1.1 μ
    · rw [ite_eq_left h, ite_eq_left h, hUV _ (positiveNeighbor_posLink α M hL hM p.1 q.1 μ h)]
    · simp [h]
  have hb : (if p.1.1 = shiftSite q.1.1 μ then star (U (q.1.1, μ)) * (1 - axisGamma α μ) p.2 q.2 else 0) =
      if p.1.1 = shiftSite q.1.1 μ then star (V (q.1.1, μ)) * (1 - axisGamma α μ) p.2 q.2 else 0 := by
    by_cases h : p.1.1 = shiftSite q.1.1 μ
    · rw [ite_eq_left h, ite_eq_left h, hUV _ (positiveNeighbor_posLink α M hL hM q.1 p.1 μ h)]
    · simp [h]
  rw [hf, hb]

theorem wilsonPositiveBlock_congr_nonCrossing (α : Fin 4) (M : ℕ)
    (hL : L α = 2 * M) (hM : 2 ≤ M) (κ : ℝ) (U V : Link4D L → ℂ)
    (hUV : ∀ p, ¬ AxisCrossingLink α M p → U p = V p) :
    wilsonPositiveBlock α M κ U = wilsonPositiveBlock α M κ V :=
  wilsonPositiveBlock_congr_positive α M hL hM κ U V
    (fun p hp ↦ hUV p (axisPosLink_not_crossing α M p hp))

theorem wilsonPositiveBlock_holonomy (α : Fin 4) (M : ℕ)
    (hL : L α = 2 * M) (hM : 2 ≤ M) (κ : ℝ) (U : Link4D L → ℂ) (θ : ℝ) :
    wilsonPositiveBlock α M κ (crossingHolonomyLinks α M U θ) = wilsonPositiveBlock α M κ U :=
  wilsonPositiveBlock_congr_nonCrossing α M hL hM κ _ _ (crossingHolonomyLinks_nonCrossing α M U θ)

theorem wilsonPositiveBlock_reflected_holonomy (α : Fin 4) (M : ℕ)
    (hL : L α = 2 * M) (hM : 2 ≤ M) (κ : ℝ) (U : Link4D L → ℂ) (θ : ℝ) :
    wilsonPositiveBlock α M κ (axisReflectLinks α (crossingHolonomyLinks α M U θ)) =
      wilsonPositiveBlock α M κ (axisReflectLinks α U) := by
  apply wilsonPositiveBlock_congr_nonCrossing α M hL hM κ
  intro p hp
  have hp' : ¬ AxisCrossingLink α M (axisReflectPartner α p) := fun h ↦
    hp ((axisReflectPartner_crossing α M hL hM p).mp h)
  unfold axisReflectLinks
  rw [crossingHolonomyLinks_nonCrossing α M U θ _ hp']

/-- The actual Wilson determinant, with all spin labels, obeys the
same integer aggregate-neutral projection as the staggered family. -/
theorem wilsonHolonomy_neutral_integral (α : Fin 4) (M : ℕ)
    (hL : L α = 2 * M) (hM : 2 ≤ M) (κ : ℝ) (U : Link4D L → ℂ) (Nf : ℕ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (wilsonLinkMatrix κ (crossingHolonomyLinks α M U θ)).det ^ Nf) =
      ∑ t : Fin Nf → CutMinorIndex (HalfSpin L α M),
        if aggregateCharge Nf (fun i ↦ -(firstCutFrequency (wilsonFirstCut α M) i)) t = 0 then
          ∏ a, (t a).amplitude (wilsonPositiveBlock α M κ U)
            (wilsonPositiveBlock α M κ (axisReflectLinks α U))
            (wilsonCrossC α M κ U) (wilsonCrossD α M κ U)
        else 0 := by
  let A := wilsonPositiveBlock α M κ U
  let B := wilsonPositiveBlock α M κ (axisReflectLinks α U)
  let c := wilsonCrossC α M κ U
  let d := wilsonCrossD α M κ U
  let n := fun (i : HalfSpin L α M) ↦ -(firstCutFrequency (wilsonFirstCut α M) i)
  let g : ℝ → ℂ := fun θ ↦
    (Matrix.fromBlocks A (-Matrix.diagonal (fun i ↦ c i * harmonicCharacter θ (n i)))
      (Matrix.diagonal (fun i ↦ star (d i * harmonicCharacter θ (n i)))) Bᴴ).det ^ Nf
  have hdet (θ : ℝ) :
      (wilsonLinkMatrix κ (crossingHolonomyLinks α M U θ)).det =
        (Matrix.fromBlocks A (-Matrix.diagonal (fun i ↦ c i * harmonicCharacter θ (n i)))
          (Matrix.diagonal (fun i ↦ star (d i * harmonicCharacter θ (n i)))) Bᴴ).det := by
    rw [wilsonLinkMatrix_twoCut α M hL hM, wilsonPositiveBlock_holonomy α M hL hM,
      wilsonPositiveBlock_reflected_holonomy α M hL hM]
    have hc : wilsonCrossC α M κ (crossingHolonomyLinks α M U θ) =
        fun i ↦ (c i * harmonicCharacter θ (n i)) * halfAnglePhase θ :=
      funext (wilsonCrossC_holonomy α M hL hM κ U θ)
    have hd : wilsonCrossD α M κ (crossingHolonomyLinks α M U θ) =
        fun i ↦ (d i * harmonicCharacter θ (n i)) * halfAnglePhase θ :=
      funext (wilsonCrossD_holonomy α M hL hM κ U θ)
    rw [hc, hd]
    exact twoCut_commonPhase _ _ _ _ _ (halfAnglePhase_unit θ)
  have hg : (fun θ ↦ (wilsonLinkMatrix κ (crossingHolonomyLinks α M U θ)).det ^ Nf) = g :=
    funext fun θ ↦ congrArg (fun z : ℂ ↦ z ^ Nf) (hdet θ)
  rw [hg]
  exact twoCutDeterminant_neutral_integral A B c d n Nf

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
