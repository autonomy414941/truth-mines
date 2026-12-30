/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ActualCrossingCoefficients

/-!
# Exact minor kernel after the actual common holonomy is integrated

For both genuine fermion determinants, the holonomy integral is
expressed in the actual independent Coulomb half fields. The external
shift is crossing-free. Each retained tuple consists of a nonnegative
scalar, a linear character of the two mean-zero crossing fields, and
the product of the two matched strict-half minors.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact preserved neutral-tuple expression in matching half
minor indices. -/
def neutralHalfKernel (N : ℕ) (r : ℝ) (cut leftEnabled rightEnabled : ι → Bool)
    (freq : ι → ℝ) (A B : Matrix ι ι ℂ) : ℂ :=
  ∑ t : Fin N → CutMinorIndex ι,
    if aggregateCharge N (firstCutFrequency cut) t=0 then
      (aggregateCutScalar N r cut leftEnabled rightEnabled t : ℂ) *
      crossingCharacter (aggregateCrossingFrequency N t freq) *
      (∏ a, (t a).halfMinor A) * star (∏ a, (t a).halfMinor B)
    else 0

theorem neutralHalfKernel_eq (N : ℕ) (r : ℝ) (cut leftEnabled rightEnabled : ι → Bool)
    (freq : ι → ℝ) (A B : Matrix ι ι ℂ) :
    (∑ t : Fin N → CutMinorIndex ι,
      if aggregateCharge N (fun i ↦ -(firstCutFrequency cut i)) t=0 then
        ∏ a, (t a).amplitude A B (phasedCutCoefficient r cut leftEnabled freq)
          (phasedCutCoefficient r cut rightEnabled freq)
      else 0) = neutralHalfKernel N r cut leftEnabled rightEnabled freq A B := by
  unfold neutralHalfKernel
  simp_rw [aggregateCharge_neg_firstCut,aggregateCutMinor_factorization]

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Actual staggered half matrix on the independent positive
extension and external shift. -/
def staggeredIndependentHalfBlock (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (m e₀ : ℝ) (h : NoncompactGaugeConfig L) (a : CoulombHalfData L α M) :=
  staggeredPositiveBlock α M m (periodicLinks e₀ (positiveHalfExtension α M hL hM a+h))

/-- Actual Wilson half matrix on the independent positive extension. -/
def wilsonIndependentHalfBlock (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (κ e₀ : ℝ) (h : NoncompactGaugeConfig L) (a : CoulombHalfData L α M) :=
  wilsonPositiveBlock α M κ (periodicLinks e₀ (positiveHalfExtension α M hL hM a+h))

/-- Staggered common angle projection in actual half and crossing
coordinates, including the chiral massless case. -/
theorem staggeredHolonomy_independentHalfKernel (hEven : ∀ μ, 2 ∣ L μ)
    (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) (m e₀ : ℝ)
    (h : NoncompactGaugeConfig L) (hh : ∀ p, AxisCrossingLink α M p → h p=0)
    (d : CoulombHalfProduct L α M) (N : ℕ) :
    ((2*Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ θ in (0:ℝ)..(2*Real.pi),
        (staggeredLinkMatrix m
          (crossingHolonomyLinks α M
            (periodicLinks e₀ (zeroScalarHalfLinks α M hL hM d+h)) θ)).det^N) =
      neutralHalfKernel N (1/2) (staggeredFirstCut α M)
        (staggeredCrossEnabled α M) (staggeredCrossEnabled α M)
        (fun i ↦ staggeredCrossLinear α M e₀ i d.2.1)
        (staggeredIndependentHalfBlock α M hL hM m e₀ h d.1.1)
        (staggeredIndependentHalfBlock α M hL hM m e₀ (axisReflectReal α h) d.1.2) := by
  let U := periodicLinks e₀ (zeroScalarHalfLinks α M hL hM d+h)
  have hA : staggeredPositiveBlock α M m U =
      staggeredIndependentHalfBlock α M hL hM m e₀ h d.1.1 := by
    apply staggeredPositiveBlock_congr_positive α M hL hM
    intro p hp
    exact periodicLinks_fullHalfCoulomb_pos α M hL hM e₀ (d.1,(d.2.1,0)) h p hp
  have hB : staggeredPositiveBlock α M m (axisReflectLinks α U) =
      staggeredIndependentHalfBlock α M hL hM m e₀ (axisReflectReal α h) d.1.2 := by
    apply staggeredPositiveBlock_congr_positive α M hL hM
    intro p hp
    exact periodicLinks_fullHalfCoulomb_reflected_pos α M hL hM e₀ (d.1,(d.2.1,0)) h p hp
  have hc : staggeredCrossCoefficient α M U =
      phasedCutCoefficient (1/2) (staggeredFirstCut α M) (staggeredCrossEnabled α M)
        (fun i ↦ staggeredCrossLinear α M e₀ i d.2.1) :=
    funext (staggeredCrossCoefficient_actual_phase α M hL hM e₀ d h hh)
  change ((2*Real.pi : ℝ) : ℂ)⁻¹ *
    (∫ θ in (0:ℝ)..(2*Real.pi), (staggeredLinkMatrix m (crossingHolonomyLinks α M U θ)).det^N) = _
  rw [staggeredHolonomy_neutral_integral hEven α M hL hM m U N,hA,hB,hc]
  exact neutralHalfKernel_eq _ _ _ _ _ _ _ _

/-- Wilson common angle projection in actual half and crossing
coordinates, retaining the spin masks and every neutral tuple. -/
theorem wilsonHolonomy_independentHalfKernel (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (κ e₀ : ℝ) (h : NoncompactGaugeConfig L) (hh : ∀ p, AxisCrossingLink α M p → h p=0)
    (d : CoulombHalfProduct L α M) (N : ℕ) :
    ((2*Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ θ in (0:ℝ)..(2*Real.pi),
        (wilsonLinkMatrix κ
          (crossingHolonomyLinks α M
            (periodicLinks e₀ (zeroScalarHalfLinks α M hL hM d+h)) θ)).det^N) =
      neutralHalfKernel N (2*κ) (wilsonFirstCut α M)
        (wilsonLeftEnabled α M) (wilsonRightEnabled α M)
        (fun i ↦ staggeredCrossLinear α M e₀ i.1 d.2.1)
        (wilsonIndependentHalfBlock α M hL hM κ e₀ h d.1.1)
        (wilsonIndependentHalfBlock α M hL hM κ e₀ (axisReflectReal α h) d.1.2) := by
  let U := periodicLinks e₀ (zeroScalarHalfLinks α M hL hM d+h)
  have hA : wilsonPositiveBlock α M κ U =
      wilsonIndependentHalfBlock α M hL hM κ e₀ h d.1.1 := by
    apply wilsonPositiveBlock_congr_positive α M hL hM
    intro p hp
    exact periodicLinks_fullHalfCoulomb_pos α M hL hM e₀ (d.1,(d.2.1,0)) h p hp
  have hB : wilsonPositiveBlock α M κ (axisReflectLinks α U) =
      wilsonIndependentHalfBlock α M hL hM κ e₀ (axisReflectReal α h) d.1.2 := by
    apply wilsonPositiveBlock_congr_positive α M hL hM
    intro p hp
    exact periodicLinks_fullHalfCoulomb_reflected_pos α M hL hM e₀ (d.1,(d.2.1,0)) h p hp
  have hc : wilsonCrossC α M κ U =
      phasedCutCoefficient (2*κ) (wilsonFirstCut α M) (wilsonLeftEnabled α M)
        (fun i ↦ staggeredCrossLinear α M e₀ i.1 d.2.1) :=
    funext (wilsonCrossC_actual_phase α M hL hM κ e₀ d h hh)
  have hd : wilsonCrossD α M κ U =
      phasedCutCoefficient (2*κ) (wilsonFirstCut α M) (wilsonRightEnabled α M)
        (fun i ↦ staggeredCrossLinear α M e₀ i.1 d.2.1) :=
    funext (wilsonCrossD_actual_phase α M hL hM κ e₀ d h hh)
  change ((2*Real.pi : ℝ) : ℂ)⁻¹ *
    (∫ θ in (0:ℝ)..(2*Real.pi), (wilsonLinkMatrix κ (crossingHolonomyLinks α M U θ)).det^N) = _
  rw [wilsonHolonomy_neutral_integral α M hL hM κ U N,hA,hB,hc,hd]
  exact neutralHalfKernel_eq _ _ _ _ _ _ _ _

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
