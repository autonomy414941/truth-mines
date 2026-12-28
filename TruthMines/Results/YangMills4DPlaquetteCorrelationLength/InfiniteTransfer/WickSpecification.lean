module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickModel
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Theorem
public import Mathlib.Logic.Function.DependsOn

/-! # Discrete-time Wick reconstruction for genuine infinite-volume Wilson correlations -/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open scoped BigOperators

/-- Full target: actual positive integer Euclidean gaps, the original Wilson law,
and the same transfer, physical Hilbert space and time-zero field actions.
All functions are compared only on the open tube. The imaginary boundary uses
the support, not an unwarranted assertion that every contact is recovered. -/
def WilsonOrderedWickReconstruction : Prop :=
  ∀ (N : ℕ) (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N))
    (hμ : IsEvenTimePeriodicLimit N β μ), 0 ≤ β →
    let H := (measureData hμ).space.PhysicalHilbert
    let T := (measureStep hμ).forward.transfer
    let Ω := localQ hμ (vacuumObservable (SUN N))
    ∃ B : ℂ → H →L[ℂ] H, IsSupportedHolomorphicSemigroup B ∧
      (∀ k : ℕ, B ((k+1:ℕ):ℂ) = T^(k+1)) ∧ (∀ x : H, B 0 x = 0 ↔ T x = 0) ∧
      fixedSpace (B 0) = T.kerᗮ ∧
      ∀ (n : ℕ) (f : Fin n → C(InfiniteGaugeConfig N,ℂ)),
        (∀ i, GaugeInvariant (f i)) →
        (∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0}) →
        ∃ A : Fin n → H →L[ℂ] H,
          (∀ i (v : futureObservables (SUN N)), ∃ w : futureObservables (SUN N),
            w.val = f i * v.val ∧ A i (localQ hμ v) = localQ hμ w) ∧
          let F := fun z => inner ℂ Ω (wordVector (fun t => B t) Ω n A z)
          let c := fun d : Fin n → ℕ => ∫ u,
            ∏ i, f i (translate (∑ j ∈ Finset.Iic i, ((d j+1:ℕ):ℤ)) u) ∂(μ : Measure _)
          IsInterpolation c F ∧ ContinuousOn F (tube closedHalf n) ∧
            (∀ z ∈ tube closedHalf n, ‖F z‖ ≤ ∏ i, ‖f i‖) ∧
            ∀ G, IsInterpolation c G → Set.EqOn G F (tube openHalf n)

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
