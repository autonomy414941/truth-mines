module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelCyclic
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SpacetimeSpectrum

/-! # One joint spectral projection on the full physical Hilbert space per Borel event -/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

/-- One normalized strongly countably additive PVM for every vector in the already
constructed Hilbert space, compatible with all the existing Wilson mixed moments. -/
def WilsonJointProjectionValuedMeasure : Prop :=
  ∀ (N : ℕ) (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N))
    (hμ : IsEvenTimePeriodicLimit N β μ) (_hβ : 0 ≤ β),
    let H := (measureData hμ).space.PhysicalHilbert
    let T := (measureStep hμ).forward.transfer
    let U := spatialUnitary hμ
    ∃ Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H),
      Φ lambda = T ∧
      (∀ a : Fin 3 → ℤ, Φ (character a) = (U a).toContinuousLinearEquiv.toContinuousLinearMap) ∧
      BorelResolution.HasProjectionCalculus Φ ∧
      ∀ F : futureObservables (SUN N),
        HasWilsonSpacetimeMoments μ F ⟨vectorMeasure Φ (localQ hμ F),inferInstance⟩

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
