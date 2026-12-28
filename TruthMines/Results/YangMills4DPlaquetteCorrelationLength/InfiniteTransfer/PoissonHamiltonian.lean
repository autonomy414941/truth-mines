module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.PoissonReconstruction
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.WickHamiltonianBoundary

/-! # Measured Euclidean expectations from the actual real-time Wilson Hamiltonian

All values are taken on the original probability space or on its reconstructed
observable Hilbert space. The final probability integral uses the Stone group
itself, without introducing an arbitrary complex interpolant as an input.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory ProbabilityTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.Poisson
open scoped NNReal BigOperators

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

/-- The actual Wilson sample is the integral of the explicit vacuum coefficient of
the given real-time group. Projections to the transfer support occur at each gap. -/
def HasPoissonHamiltonianMeasurements (hμ : IsEvenTimePeriodicLimit N β μ)
    (U : AddChar ℝ (((measureStep hμ).forward.transfer.kerᗮ) ≃ₗᵢ[ℂ]
      ((measureStep hμ).forward.transfer.kerᗮ))) : Prop :=
  let H := (measureData hμ).space.PhysicalHilbert
  let T := (measureStep hμ).forward.transfer
  let Ω := localQ hμ (vacuumObservable (SUN N))
  ∀ (n : ℕ) (f : Fin n → C(InfiniteGaugeConfig N,ℂ)),
    (∀ i, GaugeInvariant (f i)) →
    (∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0}) →
    ∃ O : Fin n → H →L[ℂ] H,
      (∀ i (v : futureObservables (SUN N)), ∃ w : futureObservables (SUN N),
        w.val = f i * v.val ∧ O i (localQ hμ v) = localQ hμ w) ∧
      ∀ d : Fin n → ℕ,
        let law := Measure.pi fun i => cauchyMeasure 0 ((d i+1:ℕ):ℝ≥0)
        let trace := fun t : Fin n → ℝ =>
          inner ℂ Ω (wordVector (fun s x => (U s (T.kerᗮ.orthogonalProjectionOnto x):H)) Ω n O t)
        Integrable trace law ∧ (∫ t, trace t ∂law) = ordinaryGapSamples μ f d

private theorem transfer_trace {n : ℕ} (c : (Fin n → ℕ) → ℂ) (G : (Fin n → ℂ) → ℂ)
    (w : (Fin n → ℝ) → ℂ) (hP : HasProductPoissonTrace G)
    (hm : ∀ d : Fin n → ℕ,
      (∫ t : Fin n → ℝ, G (fun i => timePoint 0 (t i)) ∂(Measure.pi fun i =>
        cauchyMeasure 0 ((d i+1:ℕ):ℝ≥0))) = c d)
    (hw : ∀ t : Fin n → ℝ, G (fun i => timePoint 0 (t i)) = w t) :
    ∀ d : Fin n → ℕ, let law := Measure.pi fun i => cauchyMeasure 0 ((d i+1:ℕ):ℝ≥0)
      Integrable w law ∧ (∫ t, w t ∂law) = c d := by
  intro d
  let a := fun i => ((d i+1:ℕ):ℝ≥0)
  let law := Measure.pi fun i => cauchyMeasure 0 (a i)
  have e : (fun t : Fin n → ℝ => G (fun i => timePoint 0 (t i))) =ᵐ[law] w := Filter.Eventually.of_forall hw
  exact ⟨((hP a (fun _ => 0)).1).congr e,(integral_congr_ae e).symm.trans (hm d)⟩

set_option maxHeartbeats 550000 in
private theorem inverse_measurements (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β)
    (U : AddChar ℝ (((measureStep hμ).forward.transfer.kerᗮ) ≃ₗᵢ[ℂ]
      ((measureStep hμ).forward.transfer.kerᗮ)))
    (tr : HasMeasuredHamiltonianTraces hμ U) : HasPoissonHamiltonianMeasurements hμ U := by
  intro n f hf hf0
  refine Exists.elim (tr n f hf hf0) ?_
  intro O ho
  refine ⟨O,ho.1,?_⟩
  refine Exists.elim ho.2.1 ?_
  intro G hg
  have hp := (wilson_product_poisson_reconstruction hμ hβ n f hf hf0).2 G hg.1 hg.2
  apply transfer_trace (ordinaryGapSamples μ f) G _ hp.1 hp.2
  intro t
  simpa only [timePoint,Complex.ofReal_zero,zero_add] using ho.2.2 G hg.1 hg.2 t

/-- The unique logarithmic Hamiltonian and its unique Stone group reproduce the raw
positive-gap Wilson expectations, not just the boundary of an interpolant. -/
theorem wilson_measurements_from_stone_group (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β) :
    let T := (measureStep hμ).forward.transfer
    let hT := wilson_transfer_positive hμ hβ
    let hn := (measureStep hμ).forward.norm_transfer_le_one
    ∃! A : T.kerᗮ →ₗ.[ℂ] T.kerᗮ, IsLogHamiltonian T (boundedLogResolvent T hT hn) A ∧
      ∃! U : AddChar ℝ (T.kerᗮ ≃ₗᵢ[ℂ] T.kerᗮ), IsHamiltonianDynamics A U ∧
        HasMeasuredHamiltonianTraces hμ U ∧ HasPoissonHamiltonianMeasurements hμ U := by
  let T := (measureStep hμ).forward.transfer
  let hT := wilson_transfer_positive hμ hβ
  let hn := (measureStep hμ).forward.norm_transfer_le_one
  refine Exists.elim (wilson_wick_hamiltonian_boundary hμ hβ) ?_
  intro A a
  have hA := a.1.1
  refine Exists.elim a.1.2 ?_
  intro U u
  have hU := u.1.1
  have htr := u.1.2
  refine ⟨A,⟨hA,U,⟨hU,htr,inverse_measurements hμ hβ U htr⟩,?_⟩,?_⟩
  · intro V hv
    exact u.2 V ⟨hv.1,hv.2.1⟩
  · intro A' hv
    exact (global_log_hamiltonian T hT hn).2.unique hv.1 hA

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
