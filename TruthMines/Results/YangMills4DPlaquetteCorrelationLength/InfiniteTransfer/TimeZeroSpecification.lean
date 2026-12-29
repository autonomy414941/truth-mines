module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeZeroAlgebra
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroModel
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Theorem

/-! # Time-zero field insertions in the genuine Wilson physical Hilbert space -/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroRepresentation

/-- The measure and its reflection, the dense physical states, time transfer and
vacuum are the ones supplied by the existing Wilson thermodynamic law. The right
side of the time-ordered identity is the actual integral at the cumulative
Euclidean times, not a correlation defined by the proposed representation. -/
def WilsonTimeZeroNPointReconstruction : Prop :=
  ∀ (N : ℕ) (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N))
    (hμ : IsEvenTimePeriodicLimit N β μ),
    let A := TimeZero.algebra (SUN N)
    let H := (measureData hμ).space.PhysicalHilbert
    let T := (measureStep hμ).forward.transfer
    let Ω := localQ hμ (vacuumObservable (SUN N))
    ∃! π : A →⋆ₐ[ℂ] (H →L[ℂ] H),
      (∀ (f : A) (v : futureObservables (SUN N)),
        π f (localQ hμ v) = localQ hμ (TimeZero.multiplyFuture f v)) ∧
      (∀ f : A, π f Ω = localQ hμ (TimeZero.toFuture f)) ∧
      (∀ (f : A) (C : ℝ), 0 ≤ C →
        (‖π f‖ ≤ C ↔ ∀ᵐ u ∂(μ : Measure _), ‖f.val u‖ ≤ C)) ∧
      ∀ word : List (ℕ × A),
        inner ℂ Ω (operatorWord (fun f => π f) T Ω word) =
          ∫ u, productAt (fun f : A => f.val) (fun n => translate (n:ℤ)) 0 word u ∂(μ : Measure _)

/-- Raw inputs to the general theorem come from the actual reflected Wilson
pairing and existing dense local map; there is no boundary operator hypothesis. -/
theorem wilson_slice_datum {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) :
    IsSliceDatum (μ : Measure _) ⟨reflection,continuous_reflection⟩
      (TimeZero.algebra (SUN N)) (futureObservables (SUN N)) (localQ hμ) where
  dense := denseRange_localQ hμ
  unit := (vacuumObservable (SUN N)).property
  mul_mem f v := (TimeZero.multiplyFuture f v).property
  functional := TimeZero.comp_mem
  fixes := TimeZero.reflection_apply
  gram := localQ_inner hμ

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
