module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.VacuumSpectrum
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Theorem

/-!
# The exact vacuum spectral interval from the decay of Wilson correlations

The measure, time shift, reflection, physical Hilbert space and vacuum in this statement
are the genuine ones already constructed for the given even-periodic Wilson limit.
No spectral gap, rate, uniqueness or continuum limit is proved to exist here; `StrongCoupling`
verifies the decay at small coupling.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

/-- Center the two Euclidean observables by their actual Wilson expectations. -/
def connectedCorrelation (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) (n : ℕ)
    (F G : futureObservables (SUN N)) : ℂ :=
  (∫ ω, star (F.val (reflection ω)) * G.val (translate n ω) ∂(μ : Measure _)) -
    star (∫ ω, F.val ω ∂(μ : Measure _)) * (∫ ω, G.val ω ∂(μ : Measure _))

private theorem vacuum_fixed (hμ : IsEvenTimePeriodicLimit N β μ) :
    (measureStep hμ).forward.transfer (localQ hμ (vacuumObservable (SUN N))) =
      localQ hμ (vacuumObservable (SUN N)) :=
  (transfer_localQ hμ (vacuumObservable (SUN N))).trans
    (congrArg (localQ hμ) forwardObservable_vacuum)

private theorem localQ_mean (hμ : IsEvenTimePeriodicLimit N β μ) (F : futureObservables (SUN N)) :
    inner ℂ (localQ hμ (vacuumObservable (SUN N))) (localQ hμ F) =
      ∫ ω, F.val ω ∂(μ : Measure _) := by
  rw [localQ_inner]
  change (∫ ω, star (1 : ℂ) * F.val ω ∂(μ : Measure _)) = _
  simp

/-- The subtraction of the unit vacuum contribution is exactly the product of the
actual Wilson means (including for distinct observables and zero time separation). -/
theorem localQ_connectedCoefficient (hμ : IsEvenTimePeriodicLimit N β μ)
    (F G : futureObservables (SUN N)) (n : ℕ) :
    inner ℂ (localQ hμ F) (((measureStep hμ).forward.transfer^n) (localQ hμ G)) -
      star (inner ℂ (localQ hμ (vacuumObservable (SUN N))) (localQ hμ F)) *
        inner ℂ (localQ hμ (vacuumObservable (SUN N))) (localQ hμ G) = connectedCorrelation μ n F G :=
  congrArg₂ (fun a b : ℂ => a-b) (localQ_temporal_inner hμ F G n)
    (congrArg₂ (fun a b : ℂ => star a * b) (localQ_mean hμ F) (localQ_mean hμ G))

private theorem decay_congr {a b : ℕ → ℂ} (r : ℝ) (h : ∀ n, a n = b n) :
    (∃ C : ℝ, ∀ n : ℕ, ‖a n‖ ≤ C * r^n) ↔ ∃ C : ℝ, ∀ n : ℕ, ‖b n‖ ≤ C * r^n :=
  exists_congr fun C => forall_congr' fun n =>
    iff_of_eq (congrArg (fun z : ℂ => ‖z‖ ≤ C * r^n) (h n))

/-- For any family of observables with dense image in the physical space, a common rate with
one prefactor per observable is equivalent to the entire nonvacuum spectral bound. -/
theorem wilson_spectral_gap_iff_connected_decay_of_denseRange (hμ : IsEvenTimePeriodicLimit N β μ)
    (hβ : 0 ≤ β) {ι : Type*} (F : ι → futureObservables (SUN N))
    (hF : DenseRange fun i => localQ hμ (F i)) {r : ℝ} (hr : 0 < r) :
    spectrum ℝ (vacuumRestriction (measureStep hμ).forward.transfer
      (localQ hμ (vacuumObservable (SUN N)))) ⊆ Set.Icc 0 r ↔
      ∀ i, ∃ C : ℝ, ∀ n : ℕ, ‖connectedCorrelation μ n (F i) (F i)‖ ≤ C * r^n :=
  (vacuum_spectrum_iff_connected_decay _ (wilson_transfer_positive hμ hβ)
    _ (vacuum_fixed hμ) (localQ_vacuum_norm hμ) (fun i => localQ hμ (F i)) hF hr).trans
      (forall_congr' fun i => decay_congr r (localQ_connectedCoefficient hμ (F i) (F i)))

/-- A common rate with one prefactor per observable is equivalent to the entire
nonvacuum spectral bound. For r < 1 this is a genuine gap; no such r is assumed. -/
theorem wilson_spectral_gap_iff_connected_decay (hμ : IsEvenTimePeriodicLimit N β μ)
    (hβ : 0 ≤ β) {r : ℝ} (hr : 0 < r) :
    spectrum ℝ (vacuumRestriction (measureStep hμ).forward.transfer
      (localQ hμ (vacuumObservable (SUN N)))) ⊆ Set.Icc 0 r ↔
      ∀ F : futureObservables (SUN N), ∃ C : ℝ, ∀ n : ℕ,
        ‖connectedCorrelation μ n F F‖ ≤ C * r^n :=
  wilson_spectral_gap_iff_connected_decay_of_denseRange hμ hβ id (denseRange_localQ hμ) hr

/-- Equivalently one may use all mixed connected correlation functions. Testing the
diagonal alone is sufficient; one chosen channel does not determine this spectrum. -/
theorem wilson_spectral_gap_iff_mixed_connected_decay (hμ : IsEvenTimePeriodicLimit N β μ)
    (hβ : 0 ≤ β) {r : ℝ} (hr : 0 < r) :
    spectrum ℝ (vacuumRestriction (measureStep hμ).forward.transfer
      (localQ hμ (vacuumObservable (SUN N)))) ⊆ Set.Icc 0 r ↔
      ∀ F G : futureObservables (SUN N), ∃ C : ℝ, ∀ n : ℕ,
        ‖connectedCorrelation μ n F G‖ ≤ C * r^n :=
  (vacuum_spectrum_iff_mixed_connected_decay _ (wilson_transfer_positive hμ hβ)
    _ (vacuum_fixed hμ) (localQ_vacuum_norm hμ) (localQ hμ) (denseRange_localQ hμ) hr).trans
      (forall_congr' fun F => forall_congr' fun G => decay_congr r (localQ_connectedCoefficient hμ F G))

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
