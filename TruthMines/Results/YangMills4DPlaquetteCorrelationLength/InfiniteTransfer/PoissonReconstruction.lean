module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickPoissonWords
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.MeasuredWickWords
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.ObservableUniqueness

/-! # Reverse Wick reconstruction of measured Wilson observables

Every continuously traced interpolant of a genuine nonnegative-coupling Wilson
limit satisfies a product-Poisson inversion formula. Its real-time boundary
therefore fixes the original positive-gap samples and the cyclic observable theory. -/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open _root_.MeasureTheory ProbabilityTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.TemporalSpectrum
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.Poisson
open scoped NNReal BigOperators

set_option maxHeartbeats 900000 in
/-- Every continuous real-time trace of genuine Wilson observations determines all closed-tube
values and recovers the original positive-integer-gap measurement by a product Cauchy integral. -/
theorem wilson_product_poisson_reconstruction {N : ℕ} {β : ℝ}
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)} (hμ : IsEvenTimePeriodicLimit N β μ)
    (hβ : 0 ≤ β) (n : ℕ) (f : Fin n → C(InfiniteGaugeConfig N,ℂ))
    (hf : ∀ i, GaugeInvariant (f i))
    (hf0 : ∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0}) :
    let c := ordinaryGapSamples μ f
    (∃ F, IsInterpolation c F ∧ ContinuousOn F (tube closedHalf n)) ∧
    ∀ G, IsInterpolation c G → ContinuousOn G (tube closedHalf n) →
      HasProductPoissonTrace G ∧ ∀ d : Fin n → ℕ,
        (∫ u : Fin n → ℝ, G (fun i => timePoint 0 (u i)) ∂(Measure.pi fun i =>
          cauchyMeasure 0 ((d i+1:ℕ):ℝ≥0))) = c d := by
  let T := (measureStep hμ).forward.transfer
  let hT := wilson_transfer_positive hμ hβ
  let hn := (measureStep hμ).forward.norm_transfer_le_one
  let Ω := localQ hμ (vacuumObservable (SUN N))
  obtain ⟨O,_hact,hex,hword⟩ := measured_wick_words hμ hβ n f hf hf0
  refine ⟨hex,?_⟩
  intro G hG hGc
  have values := hword G hG hGc
  have hP : HasProductPoissonTrace G := by
    intro a t
    have bv (u : Fin n → ℝ) : G (fun i => timePoint 0 (u i)) =
        inner ℂ Ω (wordVector (fun r : ℝ => evolution T hT hn (timePoint 0 r)) Ω n O u) :=
      (values _ (fun i => show 0≤(timePoint 0 (u i)).re by simp)).trans
        (congrArg (inner ℂ Ω) (word_reparam (evolution T hT hn) (timePoint 0) Ω n O u).symm)
    have hs := scalar_poisson T hT hn Ω Ω n O a t
    refine ⟨hs.1.congr (Filter.Eventually.of_forall fun u => (bv u).symm),?_⟩
    exact (integral_congr_ae (Filter.Eventually.of_forall bv)).trans (hs.2.trans
      (values _ (fun i => show 0≤(timePoint (a i) (t i)).re by simp)).symm)
  refine ⟨hP,?_⟩
  intro d
  have e : (fun i => timePoint ((d i+1:ℕ):ℝ≥0) 0) = sample d := by
    funext i
    simp [timePoint,sample]
  exact (hP (fun i => ((d i+1:ℕ):ℝ≥0)) (fun _ => 0)).2.trans ((congrArg G e).trans (hG.2.2 d))

/-- Equality of all real-time values of the reconstructed continuations, without
choosing a preferred interpolant. For arbitrary sample data this predicate alone
does not assert existence; the Wilson theorem below proves existence for both laws. -/
def EqualRealTimeTraces {n : ℕ} (c d : (Fin n → ℕ) → ℂ) : Prop :=
  ∀ G V, IsInterpolation c G → IsInterpolation d V → ContinuousOn G (tube closedHalf n) →
    ContinuousOn V (tube closedHalf n) → ∀ u : Fin n → ℝ,
      G (fun i => timePoint 0 (u i)) = V (fun i => timePoint 0 (u i))

theorem wilson_samples_eq_iff_real_time_traces {N : ℕ} {β γ : ℝ}
    {μ ν : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (hν : IsEvenTimePeriodicLimit N γ ν)
    (hβ : 0≤β) (hγ : 0≤γ) (n : ℕ) (f : Fin n → C(InfiniteGaugeConfig N,ℂ))
    (hf : ∀ i, GaugeInvariant (f i))
    (hf0 : ∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0}) :
    ordinaryGapSamples μ f = ordinaryGapSamples ν f ↔
      EqualRealTimeTraces (ordinaryGapSamples μ f) (ordinaryGapSamples ν f) := by
  constructor
  · intro he G V hG hV hGc hVc u
    rw [he] at hG
    exact closed_trace_unique hG hV hGc hVc (fun i => show 0≤(timePoint 0 (u i)).re by simp)
  · intro he
    obtain ⟨⟨G,hG,hGc⟩,hμG⟩ := wilson_product_poisson_reconstruction hμ hβ n f hf hf0
    obtain ⟨⟨V,hV,hVc⟩,hνV⟩ := wilson_product_poisson_reconstruction hν hγ n f hf hf0
    funext d
    rw [← (hμG G hG hGc).2 d,← (hνV V hV hVc).2 d]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (he G V hG hV hGc hVc)

/-- Equality of the actual real-time traces for every ordered sequence in the
same time-zero field algebra, without choosing any distinguished interpolant. -/
def EqualWilsonRealTimeMeasurements {N : ℕ} (μ ν : ProbabilityMeasure (InfiniteGaugeConfig N))
    (A : StarSubalgebra ℂ C(InfiniteGaugeConfig N,ℂ)) : Prop :=
  ∀ (n : ℕ) (f : Fin n → A),
    EqualRealTimeTraces (ordinaryGapSamples μ (fun i => (f i).val)) (ordinaryGapSamples ν (fun i => (f i).val))

private theorem consecutive_of_boundary {N : ℕ} {β γ : ℝ} {μ ν : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (hν : IsEvenTimePeriodicLimit N γ ν) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {A : StarSubalgebra ℂ C(InfiniteGaugeConfig N,ℂ)}
    (hA : ∀ f, f ∈ A ↔ GaugeInvariant f ∧ DependsOn (fun u => f u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0})
    (he : EqualWilsonRealTimeMeasurements μ ν A) : EqualConsecutiveWilsonSamples μ ν A := by
  intro n f
  have hm (i : Fin n) := (hA _).1 (f i).property
  have es := (wilson_samples_eq_iff_real_time_traces hμ hν hβ hγ n (fun i => (f i).val)
    (fun i => (hm i).1) (fun i => (hm i).2)).2 (he n f)
  have clock (i : Fin n) : (∑ _j ∈ Finset.Iic i, (1 : ℤ)) = ((i.val+1 : ℕ):ℤ) := by simp [Fin.card_Iic]
  simpa only [ordinaryGapSamples,Nat.zero_add,Nat.cast_one,clock] using congrFun es (fun _ => 0)

/-- Equality of the real-time measurements identifies the original observable sectors
by a unique unitary preserving the vacuum, transfer, and orthogonal compressions
of the fields. The original fields act by multiplication on the ambient local states;
the theorem does not assert that those fields preserve the sectors. -/
theorem wilson_observable_sector_of_real_time {N : ℕ} {β γ : ℝ}
    {μ ν : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (hν : IsEvenTimePeriodicLimit N γ ν)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    WilsonObservableEquivalenceFrom hμ hν (EqualWilsonRealTimeMeasurements μ ν) := by
  obtain ⟨A,hA,π,ρ,hact,hsT,hsV,hu⟩ := wilson_observable_sector_unique N β γ μ ν hμ hν
  exact ⟨A,hA,π,ρ,hact,hsT,hsV,fun he => hu (consecutive_of_boundary hμ hν hβ hγ hA he)⟩

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
