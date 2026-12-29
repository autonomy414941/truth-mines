module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Observables
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Infinite-volume Wilson one-step transfer: complete target

The quantified Hilbert space is an output (implemented using the common OS Hilbert
completion), not an assumed Hilbert model. In particular this formulation neither
postulates reflection positivity for the limit nor assumes any exponential decay.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory

/-- A genuine Hilbert-space representation of *every* shifted correlation for *all*
positive-time window observables, by the powers of one positive, self-adjoint contraction.
The vacuum is a normalized fixed vector, so the conclusion is non-vacuous. -/
def WilsonTransferAt {N : ℕ} (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (q : futureObservables (SUN N) →ₗ[ℂ] H) (T : H →L[ℂ] H),
    DenseRange q ∧ T.IsPositive ∧ IsSelfAdjoint T ∧ ‖T‖ ≤ 1 ∧
    ‖q (vacuumObservable (SUN N))‖ = 1 ∧ T (q (vacuumObservable (SUN N))) = q (vacuumObservable (SUN N)) ∧
    (∀ F : futureObservables (SUN N), T (q F) = q (forwardObservable 1 F)) ∧
    ∀ (n : ℕ) (F G : futureObservables (SUN N)),
      inner ℂ (q F) ((T^n) (q G)) =
        ∫ ω, star (F.val (reflection ω)) * G.val (translate n ω) ∂(μ : Measure _)

/-- The full classical lattice positivity target. The existing infinite-volume
limits are known to exist for every coupling, not supplied as formal counterfactual data. -/
def WilsonLimitTransferTheorem : Prop :=
  ∀ (N : ℕ) (β : ℝ), 0 ≤ β → ∀ μ : ProbabilityMeasure (InfiniteGaugeConfig N),
    IsEvenTimePeriodicLimit N β μ → WilsonTransferAt μ

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
