module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicTheorem
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeMomentUniqueness
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.CyclicSpecification

/-!
# Reconstructing the transfer seen by one Wilson observable

This is the discrete, infinite-time scalar spectral measure of an actual Wilson limit at fixed
lattice spacing. It is neither a relativistic mass measure nor a proof of a mass gap.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicSpectrum

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

/-- Canonical spectral measure of a single gauge-invariant finite-time-window observable. -/
def observableTimeMeasure (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β)
    (F : futureObservables (SUN N)) : Measure unitInterval :=
  vectorMeasure (measureStep hμ).forward.transfer (wilson_transfer_positive hμ hβ)
    (measureStep hμ).forward.norm_transfer_le_one (localQ hμ F)

instance (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β) (F : futureObservables (SUN N)) :
    IsFiniteMeasure (observableTimeMeasure hμ hβ F) := by
  unfold observableTimeMeasure
  infer_instance

/-- Its nth real moment, viewed in ℂ, is exactly the original complex reflected correlation. -/
theorem wilson_observable_time_moment (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β)
    (F : futureObservables (SUN N)) (n : ℕ) :
    ((∫ t, t.val ^ n ∂(observableTimeMeasure hμ hβ F) : ℝ) : ℂ) =
      ∫ ω, star (F.val (reflection ω)) * F.val (translate n ω) ∂(μ : Measure _) := by
  let T := (measureStep hμ).forward.transfer
  let x := localQ hμ F
  calc
    _ = ((inner ℂ x ((T^n) x)).re : ℂ) :=
      congrArg Complex.ofReal (moment_vectorMeasure T (wilson_transfer_positive hμ hβ)
        (measureStep hμ).forward.norm_transfer_le_one x n)
    _ = inner ℂ x ((T^n) x) :=
      ((wilson_transfer_positive hμ hβ).isSelfAdjoint.pow n).isSymmetric.coe_re_inner_self_apply x
    _ = _ := localQ_temporal_inner hμ F F n

/-- Any finite Borel measure producing the same Wilson integrals is this measure. -/
theorem wilson_observable_time_measure_unique (hμ : IsEvenTimePeriodicLimit N β μ)
    (hβ : 0 ≤ β) (F : futureObservables (SUN N)) (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (hν : ∀ n : ℕ, ((∫ t, t.val ^ n ∂ν : ℝ) : ℂ) =
      ∫ ω, star (F.val (reflection ω)) * F.val (translate n ω) ∂(μ : Measure _)) :
    ν = observableTimeMeasure hμ hβ F := by
  apply vectorMeasure_unique (measureStep hμ).forward.transfer (wilson_transfer_positive hμ hβ)
    (measureStep hμ).forward.norm_transfer_le_one (localQ hμ F) ν
  intro n
  exact congrArg Complex.re ((hν n).trans (localQ_temporal_inner hμ F F n).symm)

/-- Reconstruct exactly the cyclic piece sampled by one physical Wilson observable from
all its actual time correlations, with no assumptions on the rest of the spectrum. -/
theorem wilson_observable_cyclic_reconstruction : WilsonObservableCyclicReconstruction := by
  intro N β μ hμ hβ F
  let ν : FiniteMeasure unitInterval := ⟨observableTimeMeasure hμ hβ F, inferInstance⟩
  refine ⟨ν, wilson_observable_time_moment hμ hβ F, ?_, ?_⟩
  · intro η hη
    apply FiniteMeasure.toMeasure_injective
    change (η : Measure unitInterval) = observableTimeMeasure hμ hβ F
    exact wilson_observable_time_measure_unique hμ hβ F (η : Measure unitInterval)
      (fun n => hη n)
  · exact cyclic_time_model (measureStep hμ).forward.transfer (wilson_transfer_positive hμ hβ)
      (measureStep hμ).forward.norm_transfer_le_one (localQ hμ F)

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
