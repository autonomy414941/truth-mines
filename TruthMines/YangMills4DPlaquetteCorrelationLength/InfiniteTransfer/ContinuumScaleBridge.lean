module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SpectralGap

/-!
# Wilson data in physical-time continuum scaling

The continuum semigroup is the existing OS measure-level construction. The
lattice measurements and time step are the actual even-periodic infinite
Wilson laws, not a finite-channel Gram ansatz.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open Filter MeasureTheory
open scoped Topology NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader

/-- Actual infinite-volume Wilson observables have the same physical gap
as the positive uniform lattice lower bound, provided their full Gram and
rounded-time transport have the stated continuum approximation. The Hilbert
space and semigroup on both sides are the existing OS constructions. -/
theorem continuum_gap_of_Wilson_Gram_and_transport
    {I X : Type*} [MeasurableSpace X] {l : Filter I} [l.NeBot]
    {μ : Measure X} (D : ReflectionPositiveMeasure μ) (A : D.TimeAction)
    (vac : D.positive) (hunit : ‖D.space.q vac‖ = 1)
    (hfixed : ∀ t, A.flow.timeTransfer t (D.space.q vac) = D.space.q vac)
    {N : ℕ} (β : I → ℝ) (μa : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (hμ : ∀ i, IsEvenTimePeriodicLimit N (β i) (μa i))
    (a : I → ℝ) (ha : ∀ i, 0 < a i) (ha0 : Tendsto a l (𝓝 0))
    (s : I → D.positive → futureObservables (SUN N))
    (hVac : ∀ i, s i vac = vacuumObservable (SUN N))
    (hGram : ∀ v w : D.positive,
      Tendsto (fun i => ∫ ω, star ((s i v).val (reflection ω)) * (s i w).val ω ∂(μa i : Measure _))
        l (𝓝 (∫ x, star (v.val (D.reflection x)) * w.val x ∂μ)))
    (hShift : ∀ (v : D.positive) (t : ℝ≥0), Tendsto (fun i =>
      ‖((measureStep (hμ i)).forward.transfer ^ ⌊(t : ℝ) / a i⌋₊)
        (localQ (hμ i) (s i v)) - localQ (hμ i) (s i ((A.flow.forward t).restrictPos v))‖)
        l (𝓝 0))
    (m : ℝ) (hDecay : ∀ v, ∃ C : ℝ, ∀ᶠ i in l, ∀ n,
      ‖connectedCorrelation (μa i) n (s i v) (s i v)‖ ≤
        C * Real.exp (-m * (a i * n)))
    (u : ℝ≥0) :
    spectrum ℝ (vacuumRestriction (A.flow.timeTransfer u) (D.space.q vac)) ⊆
      Set.Icc 0 (Real.exp (-m * (u : ℝ))) := by
  let q := fun v : D.positive => D.space.q v
  let p := fun i (v : D.positive) => localQ (hμ i) (s i v)
  have hd : DenseRange q := FormDomain.denseRange_quantize D.space.form
  have hG (v w : D.positive) : Tendsto (fun i => inner ℂ (p i v) (p i w)) l
      (𝓝 (inner ℂ (q v) (q w))) := by
    simpa only [p, q, localQ_inner, ReflectionPositiveMeasure.inner_q] using hGram v w
  refine TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit.physical_gap_of_uniform_samples A.flow (q vac)
    hunit hfixed q hd a ha ha0 (fun i v n => connectedCorrelation (μa i) n (s i v) (s i v))
    m ?_ hDecay u
  intro v t
  let z (i : I) := ((measureStep (hμ i)).forward.transfer ^ ⌊(t : ℝ) / a i⌋₊) (p i v)
  let w := (A.flow.forward t).restrictPos v
  have hZ : Tendsto (fun i => ‖z i - p i w‖) l (𝓝 0) := hShift v t
  have h := TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit.centered_shifted_gram_limit p q hG
    (Ω := vac) (v := v) (w := v) hZ
  have hLeft : (fun i => inner ℂ (p i v) (z i) -
      star (inner ℂ (p i vac) (p i v)) * inner ℂ (p i vac) (p i v)) =
      (fun i => connectedCorrelation (μa i) ⌊(t : ℝ) / a i⌋₊ (s i v) (s i v)) := by
    funext i
    dsimp only [p, z]
    have hv := congrArg (fun F : futureObservables (SUN N) =>
      inner ℂ (localQ (hμ i) F) (localQ (hμ i) (s i v))) (hVac i)
    exact (congrArg (fun b : ℂ =>
      inner ℂ (localQ (hμ i) (s i v))
        (((measureStep (hμ i)).forward.transfer ^ ⌊(t : ℝ) / a i⌋₊) (localQ (hμ i) (s i v)))
       - star b * b) hv).trans (localQ_connectedCoefficient (hμ i) (s i v) (s i v) _)
  have hRight : (q w) = A.flow.timeTransfer t (q v) :=
    ((A.flow.forward t).transfer_q v).symm
  rw [hLeft, hRight] at h
  exact h


end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
