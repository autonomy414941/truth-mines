module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeModel
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SpacetimeLaw
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.CyclicSpectrum

/-!
# Exact Wilson space-time spectral reconstruction target

The joint positive measure represents actual reflected correlations, including those at *signed*
spatial displacements. The one common continuous functional calculus acts on the original
Hilbert space. A separate unitary identifies exactly the joint cyclic sector of each observable.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

/-- Correlations of the unmodified lattice Wilson law, not moments of an assumed spectral law. -/
def HasWilsonSpacetimeMoments {N : ℕ} (μ : ProbabilityMeasure (InfiniteGaugeConfig N))
    (F : futureObservables (SUN N)) (ν : FiniteMeasure SpectralBox) : Prop :=
  ∀ (n : ℕ) (a : Fin 3 → ℤ), (∫ p, kernel n a p ∂(ν : Measure _)) =
    ∫ ω, star (F.val (reflection ω)) * F.val (latticeTranslate (spatialOffset a) (translate n ω))
      ∂(μ : Measure _)

/-- Full joint continuous calculus, unique Fourier–Hausdorff measure and cyclic Hilbert model.
The time marginal is identified with the existing one-variable observable measure. -/
def WilsonSpacetimeSpectralReconstruction : Prop :=
  ∀ (N : ℕ) (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N))
    (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β),
    let H := (measureData hμ).space.PhysicalHilbert
    let T := (measureStep hμ).forward.transfer
    let U := spatialUnitary hμ
    ∃ Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H),
      Φ lambda = T ∧
      (∀ a : Fin 3 → ℤ, Φ (character a) = (U a).toContinuousLinearEquiv.toContinuousLinearMap) ∧
      (∀ Ψ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H), Ψ lambda = T →
        (∀ a : Fin 3 → ℤ, Ψ (character a) = (U a).toContinuousLinearEquiv.toContinuousLinearMap) → Ψ = Φ) ∧
      ∀ F : futureObservables (SUN N), ∃ ν : FiniteMeasure SpectralBox,
        HasWilsonSpacetimeMoments μ F ν ∧
        (∀ η : FiniteMeasure SpectralBox, HasWilsonSpacetimeMoments μ F η → η = ν) ∧
        (∀ f : C(SpectralBox, ℂ), (∫ p, f p ∂(ν : Measure _)) =
          inner ℂ (localQ hμ F) (Φ f (localQ hμ F))) ∧
        (ν : Measure SpectralBox).map Prod.fst = observableTimeMeasure hμ hβ F ∧
        HasCyclicModel T U (localQ hμ F) (ν : Measure _)

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
