module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ObservableRegular
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Theorem
public import Mathlib.Logic.Function.DependsOn

/-! # Identification of two observable Wilson theories from measured consecutive times -/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ObservableReconstruction
open scoped BigOperators

/-- Two finite strings sampled at the actual consecutive lattice times are compared
as ordinary measure integrals, not Hilbert-space objects or assumed covariance data. -/
def EqualConsecutiveWilsonSamples {N : ℕ}
    (μ ν : ProbabilityMeasure (InfiniteGaugeConfig N)) (A : StarSubalgebra ℂ C(InfiniteGaugeConfig N,ℂ)) : Prop :=
  ∀ (n : ℕ) (f : Fin n → A),
    (∫ u, ∏ i, (f i).val (translate ((i.val+1 : ℕ):ℤ) u) ∂(μ : Measure _)) =
      ∫ u, ∏ i, (f i).val (translate ((i.val+1 : ℕ):ℤ) u) ∂(ν : Measure _)

/-- Intrinsic observable sectors, actions on the original local states, and their
unique intertwiner whenever the given measured-data criterion holds. Both the
consecutive-time and the real-time reconstruction use this same conclusion. -/
def WilsonObservableEquivalenceFrom {N : ℕ} {β γ : ℝ} {μ ν : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (hν : IsEvenTimePeriodicLimit N γ ν)
    (data : StarSubalgebra ℂ C(InfiniteGaugeConfig N,ℂ) → Prop) : Prop :=
    let HM := (measureData hμ).space.PhysicalHilbert
    let HV := (measureData hν).space.PhysicalHilbert
    let T := (measureStep hμ).forward.transfer
    let V := (measureStep hν).forward.transfer
    let Ω := localQ hμ (vacuumObservable (SUN N))
    let Ξ := localQ hν (vacuumObservable (SUN N))
    ∃ A : StarSubalgebra ℂ C(InfiniteGaugeConfig N,ℂ),
      (∀ f, f ∈ A ↔ GaugeInvariant f ∧
        DependsOn (fun u => f u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0}) ∧
      ∃ (π : A →⋆ₐ[ℂ] (HM →L[ℂ] HM)) (ρ : A →⋆ₐ[ℂ] (HV →L[ℂ] HV)),
        (∀ (f : A) (v : futureObservables (SUN N)), ∃ w : futureObservables (SUN N),
          w.val = f.val * v.val ∧ π f (localQ hμ v) = localQ hμ w ∧
            ρ f (localQ hν v) = localQ hν w) ∧
        sector (regular T (fun f => π f)) Ω = sector (fun f => T*π f) Ω ∧
        sector (regular V (fun f => ρ f)) Ξ = sector (fun f => V*ρ f) Ξ ∧
        (data A →
          ∃! U : sector (regular T (fun f => π f)) Ω ≃ₗᵢ[ℂ] sector (regular V (fun f => ρ f)) Ξ,
            Intertwines T (fun f => π f) Ω V (fun f => ρ f) Ξ U)

/-- Full target at the original two vacua and transfers, for equality of the actual
consecutive measure samples. There is no cyclicity or injectivity assumption
on either full physical space. -/
def WilsonObservableSectorUniqueness : Prop :=
  ∀ (N : ℕ) (β γ : ℝ) (μ ν : ProbabilityMeasure (InfiniteGaugeConfig N))
    (hμ : IsEvenTimePeriodicLimit N β μ) (hν : IsEvenTimePeriodicLimit N γ ν),
      WilsonObservableEquivalenceFrom hμ hν (EqualConsecutiveWilsonSamples μ ν)

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
