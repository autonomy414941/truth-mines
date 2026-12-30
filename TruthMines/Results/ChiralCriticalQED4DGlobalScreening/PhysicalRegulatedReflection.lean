/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ActualRegulatedHalfCS
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HalfPlaquetteCylinder

/-!
# Physical scalar and crossing integrals in the finite regulated reflection pairing

The original scalar runs over the actual physical half-holonomy
interval, not a formal independent angular variable. The crossing
fields and the strict half boundary Gaussian remain literal.
The resulting identities apply to both exact fermion matrices.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Physical iterated integral with a general function of the actual
unit link phases. The scalar interval has its proper normalization. -/
def physicalRegulatedReflection (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (μ : Measure (CoulombHalfData L α M)) (e₀ : ℝ) (h : NoncompactGaugeConfig L)
    (W : (Link4D L → ℂ) → ℂ) (F G : CoulombHalfData L α M → ℂ) : ℂ :=
  ∫ z : CoulombHalfData L α M × CoulombHalfData L α M,
    F z.1*star (G z.2) *
      (∫ v : Bool → TransverseZeroMean L α,
        (Real.exp (-∑ j : Bool, axialGradientEnergy α (v j).val) : ℂ) *
          (((Real.pi/e₀:ℝ):ℂ)⁻¹ *
            ∫ s in Set.Ico 0 (Real.pi/e₀),
              W (periodicLinks e₀ (fullHalfCoulombLinks α M hL hM (z,(v,s))+h)))
        ∂Measure.pi (fun _ : Bool ↦ crossingHaar α b)) *
      boundaryDifferenceGaussian (halfBoundaryTrace α M hL hM z.1)
        (halfBoundaryTrace α M hL hM z.2) ∂μ.prod μ

theorem staggeredPhysicalRegulated_eq (hEven : ∀ μ, 2 ∣ L μ)
    (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (μ : Measure (CoulombHalfData L α M)) (m e₀ : ℝ) (he : 0<e₀)
    (h : NoncompactGaugeConfig L) (hh : ∀ p, AxisCrossingLink α M p → h p=0)
    (F G : CoulombHalfData L α M → ℂ) (N : ℕ) :
    physicalRegulatedReflection α M hL hM b μ e₀ h (fun U ↦ (staggeredLinkMatrix m U).det^N) F G =
      actualRegulatedHalfPairing α M hL hM b μ e₀ h (axisReflectReal α h)
        (staggeredPositiveBlock α M m) N (1/2) (staggeredFirstCut α M)
        (staggeredCrossEnabled α M) (staggeredCrossEnabled α M)
        (fun i ↦ staggeredCrossLinear α M e₀ i) F G := by
  unfold physicalRegulatedReflection actualRegulatedHalfPairing
  simp_rw [staggeredScalar_integral_neutralKernel hEven α M hL hM m e₀ he h hh]
  rfl

theorem wilsonPhysicalRegulated_eq
    (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (μ : Measure (CoulombHalfData L α M)) (κ e₀ : ℝ) (he : 0<e₀)
    (h : NoncompactGaugeConfig L) (hh : ∀ p, AxisCrossingLink α M p → h p=0)
    (F G : CoulombHalfData L α M → ℂ) (N : ℕ) :
    physicalRegulatedReflection α M hL hM b μ e₀ h (fun U ↦ (wilsonLinkMatrix κ U).det^N) F G =
      actualRegulatedHalfPairing α M hL hM b μ e₀ h (axisReflectReal α h)
        (wilsonPositiveBlock α M κ) N (2*κ) (wilsonFirstCut α M)
        (wilsonLeftEnabled α M) (wilsonRightEnabled α M)
        (fun i ↦ staggeredCrossLinear α M e₀ i.1) F G := by
  unfold physicalRegulatedReflection actualRegulatedHalfPairing
  simp_rw [wilsonScalar_integral_neutralKernel α M hL hM κ e₀ he h hh]
  rfl

/-- Strict-positive external half block congruences identify the
two diagonal integrals with their actual reflected folds. -/
theorem actualRegulatedHalfPairing_fold (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (μ : Measure (CoulombHalfData L α M)) (e₀ : ℝ) (h : NoncompactGaugeConfig L)
    (A : (Link4D L → ℂ) → Matrix ι ι ℂ)
    (hA : ∀ U V, (∀ p, AxisPosLink α M p → U p=V p) → A U=A V)
    (N : ℕ) (r : ℝ) (cut leftEnabled rightEnabled : ι → Bool)
    (freq : ι → (Bool → TransverseZeroMean L α) →ₗ[ℝ] ℝ)
    (F G : CoulombHalfData L α M → ℂ) (side : Bool) :
    actualRegulatedHalfPairing α M hL hM b μ e₀ (reflectionFold α M side h)
        (axisReflectReal α (reflectionFold α M side h)) A N r cut leftEnabled rightEnabled freq F G =
      actualRegulatedHalfPairing α M hL hM b μ e₀
        (if side then h else axisReflectReal α h)
        (if side then h else axisReflectReal α h) A N r cut leftEnabled rightEnabled freq F G := by
  rw [reflectionFold_invariant α M hL hM side h]
  unfold actualRegulatedHalfPairing
  cases side
  · simp_rw [Bool.false_eq_true,ite_false,independentHalfBlock_fold_false α M hL hM e₀ A hA h]
  · simp_rw [ite_true,independentHalfBlock_fold_true α M hL hM e₀ A hA h]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
