/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ActualHalfAmplitude
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CrossingGaussianTupleKernel
import Mathlib.Tactic.Ring

/-!
# Actual regulated Coulomb pairing after scalar and crossing integration

The two physical half arrays carry the same finite regulated measure.
The original strict boundary interaction and both mean-zero
crossing gradient energies are retained. The sum after integrating
the crossings uses the nonnegative weights of the actual minors.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A half observable times its exact neutral-tuple minor product. -/
def halfTupleAmplitude (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (e₀ : ℝ) (h : NoncompactGaugeConfig L) (A : (Link4D L → ℂ) → Matrix ι ι ℂ)
    (N : ℕ) (t : Fin N → CutMinorIndex ι) (F : CoulombHalfData L α M → ℂ)
    (a : CoulombHalfData L α M) : ℂ :=
  F a * ∏ j, (t j).halfMinor (A (periodicLinks e₀ (positiveHalfExtension α M hL hM a+h)))

/-- The actual half and crossing integral, in the order given by the
two scalar and crossing projections. The half measure can be the
finite regulated measure of the literal half links. -/
def actualRegulatedHalfPairing (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (μ : Measure (CoulombHalfData L α M)) (e₀ : ℝ) (h k : NoncompactGaugeConfig L)
    (A : (Link4D L → ℂ) → Matrix ι ι ℂ) (N : ℕ) (r : ℝ)
    (cut leftEnabled rightEnabled : ι → Bool)
    (freq : ι → (Bool → TransverseZeroMean L α) →ₗ[ℝ] ℝ)
    (F G : CoulombHalfData L α M → ℂ) : ℂ :=
  ∫ z : CoulombHalfData L α M × CoulombHalfData L α M,
    F z.1 * star (G z.2) *
      (∫ v : Bool → TransverseZeroMean L α,
        (Real.exp (-∑ j : Bool, axialGradientEnergy α (v j).val) : ℂ) *
          neutralHalfKernel N r cut leftEnabled rightEnabled (fun i ↦ freq i v)
            (A (periodicLinks e₀ (positiveHalfExtension α M hL hM z.1+h)))
            (A (periodicLinks e₀ (positiveHalfExtension α M hL hM z.2+k)))
        ∂Measure.pi (fun _ : Bool ↦ crossingHaar α b)) *
      boundaryDifferenceGaussian (halfBoundaryTrace α M hL hM z.1)
        (halfBoundaryTrace α M hL hM z.2) ∂μ.prod μ

theorem actualRegulatedHalfPairing_eq (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (a : CrossingModeIndex L α → ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (hQ : ∀ y, axialGradientEnergy α (crossingModeChart α b y).val=∑ i, a i*y i^2)
    (N : ℕ) (r : ℝ) (cut leftEnabled rightEnabled : ι → Bool)
    (freq : ι → (Bool → TransverseZeroMean L α) →ₗ[ℝ] ℝ) :
    ∃ w : (Fin N → CutMinorIndex ι) → ℝ, (∀ t, 0≤w t) ∧
      ∀ (μ : Measure (CoulombHalfData L α M)) [IsFiniteMeasure μ]
        (e₀ : ℝ) (h k : NoncompactGaugeConfig L)
        (A : (Link4D L → ℂ) → Matrix ι ι ℂ) (_hA : Continuous A)
        (F G : CoulombHalfData L α M → ℂ) (_hF : Continuous F) (_hG : Continuous G)
        (C D : ℝ) (_hC0 : 0≤C) (_hD0 : 0≤D)
        (_hC : ∀ x, ‖F x‖≤C) (_hD : ∀ x, ‖G x‖≤D),
        actualRegulatedHalfPairing α M hL hM b μ e₀ h k A N r cut leftEnabled rightEnabled freq F G =
          regulatedNeutralPairing μ (halfBoundaryTrace α M hL hM) w
            (fun t ↦ halfTupleAmplitude α M hL hM e₀ h A N t F)
            (fun t ↦ halfTupleAmplitude α M hL hM e₀ k A N t G) := by
  classical
  obtain ⟨w,hw,he⟩ := crossingPair_integral_neutralHalfKernel α a ha b hQ N r cut leftEnabled rightEnabled freq
  refine ⟨w,hw,?_⟩
  intro μ inst e₀ h k A hA F G hF hG C D hC0 hD0 hC hD
  let f t := halfTupleAmplitude α M hL hM e₀ h A N t F
  let g t := halfTupleAmplitude α M hL hM e₀ k A N t G
  have hf (t : Fin N → CutMinorIndex ι) : Continuous (f t) ∧
      ∃ B : ℝ, 0≤B ∧ ∀ x, ‖f t x‖≤B :=
    actualHalfAmplitude_continuous_bounded α M hL hM e₀ h A hA N t F hF C hC0 hC
  have hg (t : Fin N → CutMinorIndex ι) : Continuous (g t) ∧
      ∃ B : ℝ, 0≤B ∧ ∀ x, ‖g t x‖≤B :=
    actualHalfAmplitude_continuous_bounded α M hL hM e₀ k A hA N t G hG D hD0 hD
  choose C' hC'0 hC' using fun t ↦ (hf t).2
  choose D' _hD'0 hD' using fun t ↦ (hg t).2
  change _ = regulatedNeutralPairing μ (halfBoundaryTrace α M hL hM) w f g
  rw [regulatedNeutralPairing_integral μ _ (continuous_halfBoundaryTrace α M hL hM) w f g
    (fun t ↦ (hf t).1) (fun t ↦ (hg t).1) C' D' hC'0 hC' hD']
  unfold actualRegulatedHalfPairing
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z ↦ by
    dsimp only
    rw [he (A (periodicLinks e₀ (positiveHalfExtension α M hL hM z.1+h)))
      (A (periodicLinks e₀ (positiveHalfExtension α M hL hM z.2+k))),Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    unfold f g halfTupleAmplitude
    rw [star_mul]
    ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
