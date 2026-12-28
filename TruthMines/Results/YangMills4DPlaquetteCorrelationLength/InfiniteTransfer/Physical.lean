module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Positivity
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Statement.Physical
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.DiscreteMeasure

/-!
# The Wilson OS measure and its one-step physical transfer

Positive-time L² vectors are precisely the image of the genuine finite-window
observables. Their completion after killing the OS radical is taken by the common Core
construction. The ambient group acts by actual measure-preserving integer shifts.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory Filter
open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {N : ℕ} {β : ℝ}
variable {μ : ProbabilityMeasure (InfiniteGaugeConfig N)} (hμ : IsEvenTimePeriodicLimit N β μ)

/-- Positivity of the transferred Wilson time-step derived from genuine link positivity,
not from self-adjointness or any fractional lattice time. -/
theorem wilson_transfer_positive (hβ : 0 ≤ β) : (measureStep hμ).forward.transfer.IsPositive := by
  apply (measureStep hμ).isPositive_transfer_of_shifted_form
  rintro ⟨v, F, rfl⟩
  have h := observableL2_pair_integral μ reflectedEquiv (translation 1)
    (limit_preserves_reflection hμ) (limit_preserves_translate hμ 1) F F
  rw [show (∫ x, star (observableL2 μ F ((measureData hμ).reflection x)) *
      observableL2 μ F ((measureStep hμ).shift x) ∂(μ : Measure (InfiniteGaugeConfig N))) =
      ∫ x, star (F.val (reflection x)) * F.val (translate 1 x) ∂(μ : Measure (InfiniteGaugeConfig N)) from h]
  exact limit_link_oneStep_nonneg hμ hβ F

theorem transfer_localQ (F : futureObservables (SUN N)) :
    (measureStep hμ).forward.transfer (localQ hμ F) = localQ hμ (forwardObservable 1 F) :=
  ((measureStep hμ).forward.transfer_q ((observableL2 μ).rangeRestrict F)).trans
    (congrArg (measureData hμ).space.q (Subtype.ext (koopman_observableL2 hμ 1 F)))

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
