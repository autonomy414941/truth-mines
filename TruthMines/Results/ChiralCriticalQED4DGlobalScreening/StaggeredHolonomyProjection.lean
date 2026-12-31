/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredTwoCutBlocks
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ReflectionFoldGeometry
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.TwoCutScalarWeights
import Mathlib.Tactic.Ring

/-!
# Temporal holonomy in the actual staggered two-cut determinant

The positive half blocks are independent of the crossing-link
holonomy. The first cut has the reverse half-angle and the opposite
cut has the forward half-angle. A common unitary phase cancels
exactly, leaving the full integer-frequency angle projection.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory
open scoped BigOperators Matrix ComplexConjugate Interval
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Multiply only the actual crossing links by the indicated half-angle. -/
def crossingHolonomyLinks (α : Fin 4) (M : ℕ) (U : Link4D L → ℂ) (θ : ℝ) : Link4D L → ℂ :=
  fun p ↦ if AxisCrossingLink α M p then U p * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
    else U p

omit [∀ μ, NeZero (L μ)] in
theorem crossingHolonomyLinks_nonCrossing (α : Fin 4) (M : ℕ) (U : Link4D L → ℂ) (θ : ℝ)
    (p : Link4D L) (hp : ¬ AxisCrossingLink α M p) :
    crossingHolonomyLinks α M U θ p = U p := by simp [crossingHolonomyLinks, hp]

/-- An actual hop between two positive sites is a strict positive link. -/
theorem positiveNeighbor_posLink (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (x y : PosAxisSite (L := L) α M) (μ : Fin 4) (h : y.1 = shiftSite x.1 μ) :
    AxisPosLink α M (x.1,μ) := by
  by_cases hμ : μ=α
  · subst μ
    have hx := x.property
    have hy := y.property
    unfold AxisPosSite at hx hy
    rw [h,positive_axis_shift_val α M hL hM x] at hy
    simp only [AxisPosLink,ite_true]
    omega
  · simpa [AxisPosLink,hμ,AxisPosSite] using x.property

theorem positiveNeighbor_nonCrossing (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (x y : PosAxisSite (L := L) α M) (μ : Fin 4) (h : y.1 = shiftSite x.1 μ) :
    ¬ AxisCrossingLink α M (x.1, μ) :=
  axisPosLink_not_crossing α M _ (positiveNeighbor_posLink α M hL hM x y μ h)

theorem staggeredPositiveBlock_congr_positive (α : Fin 4) (M : ℕ)
    (hL : L α = 2 * M) (hM : 2 ≤ M) (m : ℝ) (U V : Link4D L → ℂ)
    (hUV : ∀ p, AxisPosLink α M p → U p = V p) :
    staggeredPositiveBlock α M m U = staggeredPositiveBlock α M m V := by
  ext x y
  change staggeredLinkMatrix m U x.1 y.1 = staggeredLinkMatrix m V x.1 y.1
  unfold staggeredLinkMatrix
  congr 2
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hf : (if y.1 = shiftSite x.1 μ then U (x.1, μ) else 0) =
      if y.1 = shiftSite x.1 μ then V (x.1, μ) else 0 := by
    by_cases h : y.1 = shiftSite x.1 μ
    · simp only [ite_eq_left h]
      exact hUV _ (positiveNeighbor_posLink α M hL hM x y μ h)
    · simp [h]
  have hb : (if x.1 = shiftSite y.1 μ then star (U (y.1, μ)) else 0) =
      if x.1 = shiftSite y.1 μ then star (V (y.1, μ)) else 0 := by
    by_cases h : x.1 = shiftSite y.1 μ
    · simp only [ite_eq_left h]
      rw [hUV _ (positiveNeighbor_posLink α M hL hM y x μ h)]
    · simp [h]
  rw [hf, hb]

theorem staggeredPositiveBlock_congr_nonCrossing (α : Fin 4) (M : ℕ)
    (hL : L α = 2 * M) (hM : 2 ≤ M) (m : ℝ) (U V : Link4D L → ℂ)
    (hUV : ∀ p, ¬ AxisCrossingLink α M p → U p = V p) :
    staggeredPositiveBlock α M m U = staggeredPositiveBlock α M m V :=
  staggeredPositiveBlock_congr_positive α M hL hM m U V
    (fun p hp ↦ hUV p (axisPosLink_not_crossing α M p hp))

theorem staggeredPositiveBlock_holonomy (α : Fin 4) (M : ℕ)
    (hL : L α = 2 * M) (hM : 2 ≤ M) (m : ℝ) (U : Link4D L → ℂ) (θ : ℝ) :
    staggeredPositiveBlock α M m (crossingHolonomyLinks α M U θ) = staggeredPositiveBlock α M m U :=
  staggeredPositiveBlock_congr_nonCrossing α M hL hM m _ _ (crossingHolonomyLinks_nonCrossing α M U θ)

theorem staggeredPositiveBlock_reflected_holonomy (α : Fin 4) (M : ℕ)
    (hL : L α = 2 * M) (hM : 2 ≤ M) (m : ℝ) (U : Link4D L → ℂ) (θ : ℝ) :
    staggeredPositiveBlock α M m (axisReflectLinks α (crossingHolonomyLinks α M U θ)) =
      staggeredPositiveBlock α M m (axisReflectLinks α U) := by
  apply staggeredPositiveBlock_congr_nonCrossing α M hL hM m
  intro p hp
  have hp' : ¬ AxisCrossingLink α M (axisReflectPartner α p) := fun h ↦
    hp ((axisReflectPartner_crossing α M hL hM p).mp h)
  unfold axisReflectLinks
  rw [crossingHolonomyLinks_nonCrossing α M U θ _ hp']

/-- The first-cut label in the common positive-half site index. -/
def staggeredFirstCut (α : Fin 4) (M : ℕ) (x : PosAxisSite (L := L) α M) : Bool :=
  decide ((x.1 α).val = 1)

/-- The common half-angle factor, whose modulus is one. -/
def halfAnglePhase (θ : ℝ) : ℂ := Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))

theorem halfAnglePhase_unit (θ : ℝ) : star (halfAnglePhase θ) * halfAnglePhase θ = 1 := by
  have h := siteGaugePhase_star_mul (L := fun _ ↦ 1) 1 (fun _ ↦ θ / 2) 0
  simpa [halfAnglePhase, siteGaugePhase, mul_comm] using h

theorem halfAnglePhase_reverse (θ : ℝ) :
    star (halfAnglePhase θ) = halfAnglePhase θ * harmonicCharacter θ (-1) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) = _
  rw [← Complex.exp_conj]
  unfold halfAnglePhase harmonicCharacter
  rw [← Complex.exp_add]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg, Int.cast_one]
  congr 1
  push_cast
  ring

/-- The first and second cut have opposite half angles. Their common
half-angle factor is separated from the full-angle integer character. -/
theorem staggeredCrossCoefficient_holonomy (α : Fin 4) (M : ℕ)
    (hL : L α = 2 * M) (hM : 2 ≤ M) (U : Link4D L → ℂ) (θ : ℝ)
    (x : PosAxisSite (L := L) α M) :
    staggeredCrossCoefficient α M (crossingHolonomyLinks α M U θ) x =
      (staggeredCrossCoefficient α M U x *
        harmonicCharacter θ (-(firstCutFrequency (staggeredFirstCut α M) x))) * halfAnglePhase θ := by
  unfold staggeredCrossCoefficient
  by_cases hfirst : (x.1 α).val = 1
  · have hv := positive_axis_unshift_val α M hL hM x
    have hc : AxisCrossingLink α M (unshiftSite x.1 α, α) := by
      exact ⟨rfl, Or.inl (by rw [hv, hfirst])⟩
    simp only [hfirst, ite_true, staggeredFirstCut, decide_true, firstCutFrequency,
      crossingHolonomyLinks, ite_eq_left hc, star_mul]
    rw [← show halfAnglePhase θ = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) from rfl,
      halfAnglePhase_reverse]
    ring
  · by_cases hsecond : (x.1 α).val = M
    · have hc : AxisCrossingLink α M (x.1, α) := ⟨rfl, Or.inr hsecond⟩
      simp only [hsecond, show M ≠ 1 by omega, ite_false, ite_true,
        staggeredFirstCut, decide_false, firstCutFrequency, Bool.false_eq_true, neg_zero,
        harmonicCharacter_zero, crossingHolonomyLinks, ite_eq_left hc, mul_one]
      rw [← show halfAnglePhase θ = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) from rfl]
      ring
    · simp [hfirst, hsecond]

/-- Multiplying both complex crossing coefficient families by one
common unitary scalar is exactly a diagonal change of half phases. -/
theorem twoCut_commonPhase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (c d : ι → ℂ) (z : ℂ) (hz : star z * z = 1) :
    (Matrix.fromBlocks A (-Matrix.diagonal (fun i ↦ c i * z))
      (Matrix.diagonal (fun i ↦ star (d i * z))) B).det =
      (Matrix.fromBlocks A (-Matrix.diagonal c) (Matrix.diagonal (fun i ↦ star (d i))) B).det := by
  apply det_phase_conjugate _ _ (Sum.elim (fun _ : ι ↦ (1 : ℂ)) (fun _ : ι ↦ z))
  · intro p
    cases p
    · simp
    · exact hz
  · intro p q
    cases p with
    | inl i =>
      cases q with
      | inl j => simp
      | inr j =>
        change (-Matrix.diagonal (fun i ↦ c i * z)) i j =
          star (1 : ℂ) * (-Matrix.diagonal c) i j * z
        by_cases h : i = j <;> simp [h]
    | inr i =>
      cases q with
      | inl j =>
        change Matrix.diagonal (fun i ↦ star (d i * z)) i j =
          star z * Matrix.diagonal (fun i ↦ star (d i)) i j * 1
        by_cases h : i = j <;> simp [h, star_mul, mul_comm]
      | inr j =>
        change B i j = star z * B i j * z
        calc
          _ = (star z * z) * B i j := by rw [hz, one_mul]
          _ = _ := by ring

/-- Temporal holonomy projection for the actual mass-zero or massive
staggered determinant, on any positive genuine half block. -/
theorem staggeredHolonomy_neutral_integral (hEven : ∀ μ, 2 ∣ L μ) (α : Fin 4) (M : ℕ)
    (hL : L α = 2 * M) (hM : 2 ≤ M) (m : ℝ) (U : Link4D L → ℂ) (Nf : ℕ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (staggeredLinkMatrix m (crossingHolonomyLinks α M U θ)).det ^ Nf) =
      ∑ t : Fin Nf → CutMinorIndex (PosAxisSite (L := L) α M),
        if aggregateCharge Nf (fun i ↦ -(firstCutFrequency (staggeredFirstCut α M) i)) t = 0 then
          ∏ a, (t a).amplitude (staggeredPositiveBlock α M m U)
            (staggeredPositiveBlock α M m (axisReflectLinks α U))
            (staggeredCrossCoefficient α M U) (staggeredCrossCoefficient α M U)
        else 0 := by
  have hdet (θ : ℝ) :
      (staggeredLinkMatrix m (crossingHolonomyLinks α M U θ)).det =
        (Matrix.fromBlocks (staggeredPositiveBlock α M m U)
          (-Matrix.diagonal (fun i ↦ staggeredCrossCoefficient α M U i *
            harmonicCharacter θ (-(firstCutFrequency (staggeredFirstCut α M) i))))
          (Matrix.diagonal (fun i ↦ star (staggeredCrossCoefficient α M U i *
            harmonicCharacter θ (-(firstCutFrequency (staggeredFirstCut α M) i)))))
          (staggeredPositiveBlock α M m (axisReflectLinks α U))ᴴ).det := by
    rw [staggeredLinkMatrix_twoCut hEven α M hL hM, staggeredPositiveBlock_holonomy α M hL hM,
      staggeredPositiveBlock_reflected_holonomy α M hL hM]
    have hc : staggeredCrossCoefficient α M (crossingHolonomyLinks α M U θ) =
        fun i ↦ (staggeredCrossCoefficient α M U i *
          harmonicCharacter θ (-(firstCutFrequency (staggeredFirstCut α M) i))) *
          halfAnglePhase θ := funext (staggeredCrossCoefficient_holonomy α M hL hM U θ)
    rw [hc]
    exact twoCut_commonPhase _ _ _ _ _ (halfAnglePhase_unit θ)
  let A := staggeredPositiveBlock α M m U
  let B := staggeredPositiveBlock α M m (axisReflectLinks α U)
  let c := staggeredCrossCoefficient α M U
  let n := fun (i : PosAxisSite (L := L) α M) ↦ -(firstCutFrequency (staggeredFirstCut α M) i)
  let g : ℝ → ℂ := fun θ ↦
    (Matrix.fromBlocks A (-Matrix.diagonal (fun i ↦ c i * harmonicCharacter θ (n i)))
      (Matrix.diagonal (fun i ↦ star (c i * harmonicCharacter θ (n i)))) Bᴴ).det ^ Nf
  have hg : (fun θ ↦ (staggeredLinkMatrix m (crossingHolonomyLinks α M U θ)).det ^ Nf) = g :=
    funext fun θ ↦ congrArg (fun z : ℂ ↦ z ^ Nf) (hdet θ)
  rw [hg]
  exact twoCutDeterminant_neutral_integral A B c c n Nf

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
