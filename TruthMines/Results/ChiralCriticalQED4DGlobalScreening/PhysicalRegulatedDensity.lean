/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PhysicalRegulatedMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring

/-!
# The regulated product is the original Maxwell density with a raw-square regulator

After retaining the real boundary-difference Gaussian, the product
of both half densities and both crossing densities is precisely
the full Maxwell weight times the raw-half quadratic regulator.
The only scalar multiplier is the positive physical holonomy
normalization.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open scoped ENNReal ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

def halfDensity (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (ε : ℝ) (d : CoulombHalfData L α M) : ℝ :=
  Real.exp (-strictHalfMaxwellAction α M hL hM d-ε*halfRawSquare α M d)

theorem continuous_halfDensity (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) (ε : ℝ) :
    Continuous (halfDensity (L := L) α M hL hM ε) := by
  unfold halfDensity strictHalfMaxwellAction transverseMagneticEnergy transverseDifferenceEnergy
    axialGradientEnergy transverseCurvature transverseGradient halfRawSquare
  have hR : Continuous (halfRawLinks (L := L) α M) :=
    (halfRawLinks α M).continuous_of_finiteDimensional
  fun_prop

def axialScalarDomain (α : Fin 4) (M : ℕ) (e₀ : ℝ) : Set (CoulombHalfProduct L α M) :=
  {d | d.2.2∈Set.Ico 0 (Real.pi/e₀)}

def physicalRegulatedDensity (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (ε : ℝ) (d : CoulombHalfProduct L α M) : ℝ :=
  halfDensity α M hL hM ε d.1.1 * halfDensity α M hL hM ε d.1.2 * crossingPairWeight α d.2.1

theorem physicalRegulatedMeasure_density (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) (ε e₀ : ℝ) :
    physicalRegulatedMeasure α M hL hM b c ε e₀ =
      ENNReal.ofReal (Real.pi/e₀)⁻¹ •
        ((fullHalfProductHaar α M b c).restrict (axialScalarDomain α M e₀)).withDensity
          (fun d ↦ ENNReal.ofReal (physicalRegulatedDensity α M hL hM ε d)) := by
  let f : CoulombHalfData L α M → ℝ≥0∞ := fun d ↦ ENNReal.ofReal (halfDensity α M hL hM ε d)
  let g : (Bool → TransverseZeroMean L α) → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (crossingPairWeight α v)
  have hf : Measurable f := (continuous_halfDensity α M hL hM ε).measurable.ennreal_ofReal
  have hg : Measurable g := (continuous_crossingPairWeight α).measurable.ennreal_ofReal
  unfold physicalRegulatedMeasure normalizedInterval
  change (((halfModeHaar α M b).withDensity f).prod ((halfModeHaar α M b).withDensity f)).prod
    (((crossingPairHaar α c).withDensity g).prod
      (ENNReal.ofReal (Real.pi/e₀)⁻¹ • volume.restrict (Set.Ico 0 (Real.pi/e₀)))) = _
  rw [Measure.prod_smul_right,Measure.prod_smul_right,Measure.prod_withDensity hf hf,
    Measure.prod_withDensity_left hg]
  rw [Measure.prod_withDensity (hf.comp measurable_fst |>.mul (hf.comp measurable_snd))
    (hg.comp measurable_fst)]
  unfold fullHalfProductHaar halfPairHaar
  have he : axialScalarDomain (L := L) α M e₀ =
      Set.univ ×ˢ (Set.univ ×ˢ Set.Ico 0 (Real.pi/e₀)) := by
    ext d
    simp [axialScalarDomain]
  rw [he,← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_univ]
  congr 2
  funext d
  unfold f g physicalRegulatedDensity
  rw [ENNReal.ofReal_mul (by unfold halfDensity; positivity),ENNReal.ofReal_mul (by unfold halfDensity; positivity)]

/-- The complete Maxwell density is exactly the product of the
regulated half and crossing density and the physical boundary
interaction. -/
theorem physicalRegulatedDensity_boundary (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (ε : ℝ) (d : CoulombHalfProduct L α M) :
    (physicalRegulatedDensity α M hL hM ε d : ℂ) *
      boundaryDifferenceGaussian (halfBoundaryTrace α M hL hM d.1.1)
        (halfBoundaryTrace α M hL hM d.1.2) =
      (Real.exp (-maxwellAction (fullHalfCoulombLinks α M hL hM d)-
        ε*halfPairRawSquare α M d.1) : ℂ) := by
  rw [boundaryGaussian_halfDifference]
  unfold physicalRegulatedDensity halfDensity crossingPairWeight halfPairRawSquare
  rw [← Complex.ofReal_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  unfold fullHalfCoulombLinks
  rw [halfCoulomb_maxwellAction]
  congr 2
  ring

theorem physicalRegulatedMeasure_integral_density (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) (ε e₀ : ℝ) (he : 0<e₀)
    (F : CoulombHalfProduct L α M→ℂ) :
    (∫ d, F d * boundaryDifferenceGaussian (halfBoundaryTrace α M hL hM d.1.1)
        (halfBoundaryTrace α M hL hM d.1.2) ∂physicalRegulatedMeasure α M hL hM b c ε e₀) =
      ((Real.pi/e₀:ℝ):ℂ)⁻¹ *
        ∫ d in axialScalarDomain α M e₀,
          (Real.exp (-maxwellAction (fullHalfCoulombLinks α M hL hM d)-
            ε*halfPairRawSquare α M d.1) : ℂ)*F d ∂fullHalfProductHaar α M b c := by
  rw [physicalRegulatedMeasure_density,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul,Complex.ofReal_inv]
  congr 1
  have hD : Continuous (physicalRegulatedDensity (L := L) α M hL hM ε) :=
    (((continuous_halfDensity α M hL hM ε).comp (continuous_fst.comp continuous_fst)).mul
      ((continuous_halfDensity α M hL hM ε).comp (continuous_snd.comp continuous_fst))).mul
      ((continuous_crossingPairWeight α).comp (continuous_fst.comp continuous_snd))
  rw [integral_withDensity_eq_integral_toReal_smul hD.measurable.ennreal_ofReal]
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun d ↦ by
      rw [ENNReal.toReal_ofReal (by unfold physicalRegulatedDensity halfDensity crossingPairWeight; positivity),
        Complex.real_smul]
      rw [mul_left_comm,← mul_assoc,physicalRegulatedDensity_boundary α M hL hM ε d]
      ring
  · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
