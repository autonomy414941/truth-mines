/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.TransverseMaxwellChart
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.OriginalMaxwellChargeNormalization
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.GaussianEnergyMoments

/-!
# Exact free-field Maxwell energy law

Only the true nonconstant transverse modes contribute to this energy;
the longitudinal gauge-fixing modes and the compact harmonic box integrate out.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

def physicalSelectedIndices (L : Fin 4→ℕ) [∀ μ, NeZero (L μ)] :
    Finset (PhysicalGaussianIndex L) :=
  Finset.univ.image Sum.inl

theorem physicalSelectedIndices_card :
    (physicalSelectedIndices L).card=3*(Fintype.card (Site4D L)-1) := by
  unfold physicalSelectedIndices
  rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_univ,Fintype.card_fin,
    transverseMeanZeroLink_finrank]

def physicalModeCoefficients (a : TransverseMaxwellIndex L→ℝ) (ξ : ℝ) :
    PhysicalGaussianIndex L→ℝ :=
  Sum.elim a (fun _ ↦ ξ/2)

theorem physicalModeCoefficients_pos (a : TransverseMaxwellIndex L→ℝ)
    (ha : ∀ i, 0<a i) (ξ : ℝ) (hξ : 0<ξ) (i : PhysicalGaussianIndex L) :
    0<physicalModeCoefficients a ξ i := by
  cases i with
  | inl i => exact ha i
  | inr i => exact half_pos hξ

theorem physicalModeEnergy_eq (a : TransverseMaxwellIndex L→ℝ) (ξ : ℝ)
    (y : PhysicalGaussianIndex L→ℝ) :
    ∑ i∈physicalSelectedIndices L,physicalModeCoefficients a ξ i*(y i)^2 =
      ∑ i,a i*(y (Sum.inl i))^2 := by
  unfold physicalSelectedIndices
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h)]
  rfl

theorem physicalEnergy_average (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (a : TransverseMaxwellIndex L→ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (TransverseMaxwellIndex L) ℝ (transverseMeanZeroLink L))
    (hQ : ∀ y, maxwellAction (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L))=
      ∑ i,a i*y i^2)
    (g : ℝ→ℝ)
    (hI : Integrable (fun y : PhysicalGaussianIndex L→ℝ ↦
        g (∑ i∈physicalSelectedIndices L,physicalModeCoefficients a ξ i*(y i)^2))
      (Measure.pi fun i ↦ normalModeMeasure (physicalModeCoefficients a ξ i))) :
    freeMaxwellExpectation L e₀ ξ (fun A ↦ g (maxwellAction A)) =
      ∫ y : PhysicalGaussianIndex L→ℝ,g (∑ i∈physicalSelectedIndices L,physicalModeCoefficients a ξ i*(y i)^2)
        ∂Measure.pi (fun i ↦ normalModeMeasure (physicalModeCoefficients a ξ i)) := by
  let ν := Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L e₀ i))
  let ρ := Measure.pi (fun i ↦ normalModeMeasure (physicalModeCoefficients a ξ i))
  have (i : Fin 4) : IsProbabilityMeasure (normalizedInterval (physicalHarmonicPeriods L e₀ i)) :=
    normalizedInterval_probability _ (physicalHarmonicPeriods_pos e₀ he i)
  have (i : PhysicalGaussianIndex L) : IsProbabilityMeasure (normalModeMeasure (physicalModeCoefficients a ξ i)) :=
    positiveMode_isProbability _ (physicalModeCoefficients_pos a ha ξ hξ i)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  let P (y : PhysicalGaussianIndex L→ℝ) := g (∑ i∈physicalSelectedIndices L,physicalModeCoefficients a ξ i*(y i)^2)
  have h := maxwellDiagonalChart_average e₀ ξ he (transverseMaxwellChart b)
    (physicalModeCoefficients a ξ) (physicalModeCoefficients_pos a ha ξ hξ)
    (transverseMaxwellChart_domain e₀ b) (transverseMaxwellChart_total ξ a b hQ)
    (fun A ↦ g (maxwellAction A))
  unfold freeMaxwellExpectation
  rw [← originalMaxwell_integral_real,h]
  change (∫ z,g (maxwellAction (transverseMaxwellChart b z)) ∂ν.prod ρ)=∫ y,P y ∂ρ
  simp_rw [transverseMaxwellChart_action a b hQ,← physicalModeEnergy_eq a ξ]
  change (∫ z,P z.2 ∂ν.prod ρ)=_
  rw [integral_prod _ (hI.comp_snd ν)]
  simp [P,ρ]

theorem freeMaxwell_energy_mean (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) :
    freeMaxwellExpectation L e₀ ξ maxwellAction =
      (3*(Fintype.card (Site4D L)-1):ℕ)/ (2:ℝ) := by
  obtain ⟨a,b,ha,hQ⟩ := transverseMaxwell_positive_modes (L := L)
  have h := physicalEnergy_average e₀ ξ he hξ a ha b hQ id
    (selectedModes_energy_integrable (physicalModeCoefficients a ξ)
      (physicalModeCoefficients_pos a ha ξ hξ) (physicalSelectedIndices L))
  simp only [id_eq] at h
  rw [h,selectedModes_energy_mean _ (physicalModeCoefficients_pos a ha ξ hξ),physicalSelectedIndices_card]

theorem freeMaxwell_energy_laplace (e₀ ξ t : ℝ) (he : 0<e₀) (hξ : 0<ξ) (ht : 0≤t) :
    freeMaxwellExpectation L e₀ ξ (fun A ↦ Real.exp (-t*maxwellAction A)) =
      (Real.sqrt (1+t))⁻¹^(3*(Fintype.card (Site4D L)-1)) := by
  obtain ⟨a,b,ha,hQ⟩ := transverseMaxwell_positive_modes (L := L)
  have (i : PhysicalGaussianIndex L) : IsProbabilityMeasure (normalModeMeasure (physicalModeCoefficients a ξ i)) :=
    positiveMode_isProbability _ (physicalModeCoefficients_pos a ha ξ hξ i)
  let P (y : PhysicalGaussianIndex L→ℝ) :=
    Real.exp (-t*(∑ i∈physicalSelectedIndices L,physicalModeCoefficients a ξ i*(y i)^2))
  have hP : Continuous P := by unfold P; fun_prop
  have hI : Integrable P (Measure.pi fun i ↦ normalModeMeasure (physicalModeCoefficients a ξ i)) :=
    Integrable.of_bound hP.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y ↦ by
      unfold P
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (nonpos_of_neg_nonneg (by
        rw [neg_mul,neg_neg]
        exact mul_nonneg ht (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (physicalModeCoefficients_pos a ha ξ hξ i).le (sq_nonneg _)))))
  rw [physicalEnergy_average e₀ ξ he hξ a ha b hQ (fun s : ℝ ↦ Real.exp (-t*s)) hI,
    selectedModes_energy_laplace _ (physicalModeCoefficients_pos a ha ξ hξ) _ t ht,
    physicalSelectedIndices_card]

theorem freeMaxwell_energy_integrable (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (hN : 1<Fintype.card (Site4D L)) :
    IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*maxwellAction A) (zeroModeDomain L e₀) := by
  have h := freeMaxwell_energy_mean (L := L) e₀ ξ he hξ
  have hsub : 0<Fintype.card (Site4D L)-1 := Nat.sub_pos_of_lt hN
  have hp : 0<((3*(Fintype.card (Site4D L)-1):ℕ):ℝ)/2 := by positivity
  by_contra hI
  unfold freeMaxwellExpectation at h
  rw [integral_undef hI,zero_div] at h
  exact hp.ne' h.symm

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
