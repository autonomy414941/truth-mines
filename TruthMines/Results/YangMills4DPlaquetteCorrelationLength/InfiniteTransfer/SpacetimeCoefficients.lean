module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeCalculus
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeMeasure
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SpacetimeSpecification

/-!
# The positive joint law of actual infinite-volume Wilson correlations

All spatial translations act on the original physical Hilbert space, rather than on
a postulated spectral space. Complex signed-displacement measurements are recovered
before any passage to the cyclic representation.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
variable (hμ : IsEvenTimePeriodicLimit N β μ)

/-- The genuine spatial group action, now as unitaries inside the operator algebra. -/
def physicalSpatialRepresentation : AddChar (Fin 3 → ℤ)
    (unitary ((measureData hμ).space.PhysicalHilbert →L[ℂ] (measureData hμ).space.PhysicalHilbert)) := by
  let R : AddChar (Fin 3 → ℤ)
      ((measureData hμ).space.PhysicalHilbert ≃ₗᵢ[ℂ] (measureData hμ).space.PhysicalHilbert) := {
    toFun := spatialUnitary hμ
    map_zero_eq_one' := LinearIsometryEquiv.ext (spatialUnitary_zero hμ)
    map_add_eq_mul' := fun a b => LinearIsometryEquiv.ext fun x => (spatialUnitary_add hμ a b x).symm }
  exact Unitary.linearIsometryEquiv.symm.toMonoidHom.compAddChar R

/-- Joint calculus for the actual positive transfer and the whole physical translation action. -/
theorem exists_wilson_joint_calculus (hβ : 0 ≤ β) :
    ∃ Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ]
        ((measureData hμ).space.PhysicalHilbert →L[ℂ] (measureData hμ).space.PhysicalHilbert),
      Φ lambda = (measureStep hμ).forward.transfer ∧
      ∀ a, Φ (character a) = (spatialUnitary hμ a).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply joint_calculus (measureStep hμ).forward.transfer (wilson_transfer_positive hμ hβ)
    (measureStep hμ).forward.norm_transfer_le_one (physicalSpatialRepresentation hμ)
  intro a
  ext x
  exact spatialUnitary_transfer hμ a x

/-- Mixed time-space coefficients on physical vectors are the original Wilson integrals. -/
theorem localQ_spacetime_inner (F G : futureObservables (SUN N)) (n : ℕ) (a : Fin 3 → ℤ) :
    inner ℂ (localQ hμ F) (((measureStep hμ).forward.transfer^n) (spatialUnitary hμ a (localQ hμ G))) =
      ∫ ω, star (F.val (reflection ω)) * G.val (latticeTranslate (spatialOffset a) (translate n ω))
        ∂(μ : Measure _) := by
  let T := (measureStep hμ).forward.transfer
  let A := spatialObservable a G
  calc
    _ = inner ℂ (localQ hμ F) ((T^n) (localQ hμ A)) :=
      congrArg (fun y : (measureData hμ).space.PhysicalHilbert => inner ℂ (localQ hμ F) ((T^n) y))
        (spatialUnitary_localQ hμ a G)
    _ = _ := (localQ_temporal_inner hμ F A n).trans <|
      integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        congrArg (star (F.val (reflection ω)) * ·) (spatialObservable_apply a G (translate n ω)))

/-- The joint vector measure has exactly the original (possibly nonreal) mixed Wilson moments. -/
theorem vectorMeasure_wilson_moments
    (Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ]
      ((measureData hμ).space.PhysicalHilbert →L[ℂ] (measureData hμ).space.PhysicalHilbert))
    (ht : Φ lambda = (measureStep hμ).forward.transfer)
    (hs : ∀ a, Φ (character a) = (spatialUnitary hμ a).toContinuousLinearEquiv.toContinuousLinearMap)
    (F : futureObservables (SUN N)) :
    HasWilsonSpacetimeMoments μ F ⟨vectorMeasure Φ (localQ hμ F), inferInstance⟩ := by
  intro n a
  have h : Φ (kernel n a) = (measureStep hμ).forward.transfer^n *
      (spatialUnitary hμ a).toContinuousLinearEquiv.toContinuousLinearMap := by
    simp only [kernel, map_mul, map_pow, ht, hs]
  exact (integral_vectorMeasure Φ (localQ hμ F) (kernel n a)).trans <|
    (congrArg (fun A : (measureData hμ).space.PhysicalHilbert →L[ℂ]
      (measureData hμ).space.PhysicalHilbert => inner ℂ (localQ hμ F) (A (localQ hμ F))) h).trans
        (localQ_spacetime_inner hμ F F n a)

/-- Equality of raw mixed Wilson coefficients, including zero time, determines the measure. -/
theorem wilson_spacetime_measure_unique (F : futureObservables (SUN N)) {ν η : FiniteMeasure SpectralBox}
    (hν : HasWilsonSpacetimeMoments μ F ν) (hη : HasWilsonSpacetimeMoments μ F η) : ν = η := by
  apply FiniteMeasure.toMeasure_injective
  exact measure_eq_of_joint_moments (μ := (ν : Measure SpectralBox)) (ν := (η : Measure SpectralBox))
    fun n a => (hν n a).trans (hη n a).symm

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
