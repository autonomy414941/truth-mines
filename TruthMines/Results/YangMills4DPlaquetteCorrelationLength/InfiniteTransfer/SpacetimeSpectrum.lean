module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeCyclic
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SpacetimeCoefficients
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.CyclicSpectrum

/-!
# Simultaneous Fourier–Hausdorff spectral reconstruction for infinite-volume Wilson laws

The three-dimensional momentum lives on the compact torus and the time-transfer
parameter on the entire closed interval, including zero. Forgetting space gives
exactly the one-variable Wilson spectral measure, not just the same total mass.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

/-- The time marginal of **any** measure representing the actual mixed Wilson
correlations is the previous unique observable time measure, including its mass at zero. -/
theorem wilson_spacetime_time_marginal {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β) (F : futureObservables (SUN N))
    (ν : FiniteMeasure SpectralBox) (hν : HasWilsonSpacetimeMoments μ F ν) :
    (ν : Measure SpectralBox).map Prod.fst = observableTimeMeasure hμ hβ F := by
  apply wilson_observable_time_measure_unique hμ hβ F
  intro n
  have hm := hν n 0
  simpa only [spatialOffset_zero, latticeTranslate_zero] using
    (show (((∫ t : unitInterval, t.val^n ∂((ν : Measure SpectralBox).map Prod.fst)) : ℝ) : ℂ) =
      ∫ ω, star (F.val (reflection ω)) * F.val (latticeTranslate (spatialOffset 0) (translate n ω))
        ∂(μ : Measure _) from by
      calc
        _ = ((∫ p : SpectralBox, p.1.val^n ∂(ν : Measure SpectralBox): ℝ) : ℂ) := congrArg Complex.ofReal
          (integral_map continuous_fst.aemeasurable (continuous_subtype_val.pow n).aestronglyMeasurable)
        _ = ∫ p : SpectralBox, ((p.1.val^n : ℝ) : ℂ) ∂(ν : Measure SpectralBox) := integral_ofReal.symm
        _ = ∫ p, kernel n 0 p ∂(ν : Measure SpectralBox) := by
          apply integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          simp [kernel, lambda, character_zero]
        _ = _ := hm)


/-- Every genuine even-periodic Wilson limit has the joint continuous calculus, a unique
positive mixed-correlation measure per local vector, and one simultaneous multiplication
model for its full closed joint orbit. -/
theorem wilson_spacetime_spectral_reconstruction : WilsonSpacetimeSpectralReconstruction := by
  intro N β μ hμ hβ
  have ex := exists_wilson_joint_calculus (N := N) (β := β) (μ := μ) hμ hβ
  refine Exists.elim ex ?_
  intro Φ hΦ
  let ht := hΦ.1
  let hs := hΦ.2
  refine ⟨Φ, ht, hs, ?_, ?_⟩
  · intro Ψ yt ys
    exact calculus_eq_of_coordinates Ψ Φ (yt.trans ht.symm) fun a => (ys a).trans (hs a).symm
  · intro F
    let x : (measureData hμ).space.PhysicalHilbert := localQ hμ F
    let ν : FiniteMeasure SpectralBox := ⟨vectorMeasure Φ x, inferInstance⟩
    have hm : HasWilsonSpacetimeMoments μ F ν := vectorMeasure_wilson_moments hμ Φ ht hs F
    refine ⟨ν, hm, ?_, ?_, ?_, ?_⟩
    · intro η hη
      exact wilson_spacetime_measure_unique (μ := μ) F (ν := η) (η := ν) hη hm
    · exact integral_vectorMeasure Φ x
    · exact wilson_spacetime_time_marginal hμ hβ F ν hm
    · exact cyclic_model_of_calculus (measureStep hμ).forward.transfer (spatialUnitary hμ) Φ ht hs x

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
