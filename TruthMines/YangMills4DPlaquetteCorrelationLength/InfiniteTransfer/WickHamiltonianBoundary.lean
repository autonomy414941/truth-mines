module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickStoneWords
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.WickReconstruction

/-! # Hamiltonian boundary values from genuine multi-time Wilson measurements

The raw positive-gap data determine vacuum correlations of the unique Stone group of
the actual logarithmic Wilson Hamiltonian. No full-space inverse transfer, positive
mass gap, or continuum analytic distribution is assumed. -/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open scoped BigOperators

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

/-- The fields implement multiplication on the original dense space of
positive-time Wilson observables, inside the physical Hilbert completion. -/
def RepresentsWilsonTimeZeroFields {n : ℕ} (hμ : IsEvenTimePeriodicLimit N β μ)
    (f : Fin n → C(InfiniteGaugeConfig N, ℂ))
    (O : Fin n → (measureData hμ).space.PhysicalHilbert →L[ℂ] (measureData hμ).space.PhysicalHilbert) :
    Prop :=
  ∀ i (v : futureObservables (SUN N)), ∃ w : futureObservables (SUN N),
    w.val = f i * v.val ∧ O i (localQ hμ v) = localQ hμ w

/-- The measured vacuum word of the actual Stone group on the transfer support.
The support projection is inserted before each application of the group. -/
def supportedWilsonWordCoefficient {n : ℕ} (hμ : IsEvenTimePeriodicLimit N β μ)
    (U : AddChar ℝ (((measureStep hμ).forward.transfer.kerᗮ) ≃ₗᵢ[ℂ]
      ((measureStep hμ).forward.transfer.kerᗮ)))
    (O : Fin n → (measureData hμ).space.PhysicalHilbert →L[ℂ] (measureData hμ).space.PhysicalHilbert)
    (t : Fin n → ℝ) : ℂ :=
  let H := (measureData hμ).space.PhysicalHilbert
  let T := (measureStep hμ).forward.transfer
  let Ω := localQ hμ (vacuumObservable (SUN N))
  inner ℂ Ω (wordVector (fun s x => (U s (T.kerᗮ.orthogonalProjectionOnto x) : H)) Ω n O t)

/-- What it means for the actual positive-gap Wilson integrals of all orders to give
the vacuum correlations of the specified group on the real-time boundary. -/
def HasMeasuredHamiltonianTraces (hμ : IsEvenTimePeriodicLimit N β μ)
    (U : AddChar ℝ (((measureStep hμ).forward.transfer.kerᗮ) ≃ₗᵢ[ℂ]
      ((measureStep hμ).forward.transfer.kerᗮ))) : Prop :=
  let H := (measureData hμ).space.PhysicalHilbert
  ∀ (n : ℕ) (f : Fin n → C(InfiniteGaugeConfig N,ℂ)),
    (∀ i, GaugeInvariant (f i)) →
    (∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0}) →
    ∃ O : Fin n → H →L[ℂ] H,
      RepresentsWilsonTimeZeroFields hμ f O ∧
      let c := fun d : Fin n → ℕ => ∫ u,
        ∏ i, f i (translate (∑ j ∈ Finset.Iic i, ((d j+1:ℕ):ℤ)) u) ∂(μ : Measure _)
      (∃ F, IsInterpolation c F ∧ ContinuousOn F (tube closedHalf n)) ∧
      ∀ G, IsInterpolation c G → ContinuousOn G (tube closedHalf n) → ∀ t : Fin n → ℝ,
        G (fun i => (t i : ℂ) * Complex.I) = supportedWilsonWordCoefficient hμ U O t

private theorem measured_traces (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β)
    (U : AddChar ℝ (((measureStep hμ).forward.transfer.kerᗮ) ≃ₗᵢ[ℂ]
      ((measureStep hμ).forward.transfer.kerᗮ)))
    (hu : IsSampledBoundary (measureStep hμ).forward.transfer U) : HasMeasuredHamiltonianTraces hμ U := by
  let T := (measureStep hμ).forward.transfer
  let Ω := localQ hμ (vacuumObservable (SUN N))
  refine Exists.elim (wilson_ordered_wick_reconstruction N β μ hμ hβ) ?_
  intro B hb n f hf hf0
  refine Exists.elim (hb.2.2.2.2 n f hf hf0) ?_
  intro O ho
  let F := fun z => inner ℂ Ω (wordVector (fun t => B t) Ω n O z)
  let c := fun d : Fin n → ℕ => ∫ u, ∏ i,
    f i (translate (∑ j ∈ Finset.Iic i, ((d j+1:ℕ):ℤ)) u) ∂(μ : Measure _)
  have hF : IsInterpolation c F := ho.2.1
  have hFc : ContinuousOn F (tube closedHalf n) := ho.2.2.1
  refine ⟨O,ho.1,⟨F,hF,hFc⟩,?_⟩
  intro G hG hGc t
  let z := fun i : Fin n => (t i:ℂ)*Complex.I
  have hz : z ∈ tube closedHalf n := by
    intro i; change 0 ≤ ((t i:ℂ)*Complex.I).re; simp
  have hval : G z = F z := closed_trace_unique hG hF hGc hFc hz
  exact hval.trans (congrArg (inner ℂ Ω) (wick_stone_word T U hu B hb.1 hb.2.1 Ω n O t))

/-- Existence and uniqueness of the actual global Hamiltonian and group with *all* the
measured Wilson boundary values. Fields are projected to the physical transfer support
between insertions, without assuming injectivity of the full transfer. -/
theorem wilson_wick_hamiltonian_boundary (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β) :
    let T := (measureStep hμ).forward.transfer
    let hT := wilson_transfer_positive hμ hβ
    let hn := (measureStep hμ).forward.norm_transfer_le_one
    ∃! A : T.kerᗮ →ₗ.[ℂ] T.kerᗮ, IsLogHamiltonian T (boundedLogResolvent T hT hn) A ∧
      ∃! U : AddChar ℝ (T.kerᗮ ≃ₗᵢ[ℂ] T.kerᗮ), IsHamiltonianDynamics A U ∧ HasMeasuredHamiltonianTraces hμ U := by
  let T := (measureStep hμ).forward.transfer
  let hT := wilson_transfer_positive hμ hβ
  let hn := (measureStep hμ).forward.norm_transfer_le_one
  refine Exists.elim (global_wick_stone T hT hn) ?_
  intro A a
  have hA := a.1.1
  refine Exists.elim a.1.2 ?_
  intro U u
  have hU := u.1.1
  refine ⟨A,⟨hA,U,⟨hU,measured_traces hμ hβ U u.1.2⟩,?_⟩,?_⟩
  · intro V hv
    exact equal_of_same_hamiltonian A hA.1 V U hv.1.2.1 hU.2.1
  · intro A' ha'
    exact (global_log_hamiltonian T hT hn).2.unique ha'.1 hA

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
