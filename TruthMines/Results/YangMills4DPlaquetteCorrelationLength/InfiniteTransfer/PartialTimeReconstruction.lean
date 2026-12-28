module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickTwoConstants
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.PoissonReconstruction

/-! # Partial real-time observations identify the measured Wilson theories

The observation set can depend on both the order and the field word, and is only
required to have positive Lebesgue measure. Its data are asserted only almost
everywhere. The unitary acts on generated observable sectors; the ambient
multiplication fields need not preserve those sectors. -/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory ProbabilityTheory Set Filter
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.Poisson
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.HarmonicMeasure
open scoped NNReal

private theorem original_field_bound {N n : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0≤β) (f : Fin n → C(InfiniteGaugeConfig N,ℂ))
    (hf : ∀ i, GaugeInvariant (f i))
    (hf0 : ∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0})
    {G : (Fin n → ℂ) → ℂ} (hG : IsInterpolation (ordinaryGapSamples μ f) G)
    (hGc : ContinuousOn G (tube closedHalf n)) {z} (hz : z ∈ tube closedHalf n) :
    ‖G z‖ ≤ ∏ i, ‖f i‖ := by
  obtain ⟨B,hB⟩ := wilson_ordered_wick_reconstruction N β μ hμ hβ
  obtain ⟨O,hO⟩ := hB.2.2.2.2 n f hf hf0
  exact (congrArg norm (closed_trace_unique hG hO.2.1 hGc hO.2.2.1 hz)).le.trans (hO.2.2.2.1 z hz)

/-- Quantitative comparison of two original Wilson expectations from control on
just one time patch. The complementary bound is proved from the sup norms of the
original fields and is not an assumption about unobserved measurements. -/
theorem wilson_gap_measurement_two_constants {N : ℕ} {β γ : ℝ}
    {μ ν : ProbabilityMeasure (InfiniteGaugeConfig N)} (hμ : IsEvenTimePeriodicLimit N β μ)
    (hν : IsEvenTimePeriodicLimit N γ ν) (hβ : 0≤β) (hγ : 0≤γ)
    (n : ℕ) (f : Fin n → C(InfiniteGaugeConfig N,ℂ)) (hf : ∀ i, GaugeInvariant (f i))
    (hf0 : ∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0})
    (d : Fin n → ℕ) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) {ε : ℝ} (hε : 0≤ε) :
    let c := ordinaryGapSamples μ f
    let v := ordinaryGapSamples ν f
    let m := Measure.pi fun i => cauchyMeasure 0 ((d i+1:ℕ):ℝ≥0)
    (∃ G, IsInterpolation c G ∧ ContinuousOn G (tube closedHalf n)) ∧
    (∃ V, IsInterpolation v V ∧ ContinuousOn V (tube closedHalf n)) ∧
    ∀ G V, IsInterpolation c G → IsInterpolation v V → ContinuousOn G (tube closedHalf n) →
      ContinuousOn V (tube closedHalf n) →
      (∀ᵐ u ∂volume.restrict E, ‖G (fun i => timePoint 0 (u i)) - V (fun i => timePoint 0 (u i))‖ ≤ ε) →
      ‖c d-v d‖ ≤ ε^(m.real E)*(2*∏ i, ‖f i‖)^(1-m.real E) := by
  refine ⟨(wilson_product_poisson_reconstruction hμ hβ n f hf hf0).1,
    (wilson_product_poisson_reconstruction hν hγ n f hf hf0).1,?_⟩
  intro G V hG hV hGc hVc he
  let a := fun i => ((d i+1:ℕ):ℝ≥0)
  let m := Measure.pi fun i => cauchyMeasure 0 (a i)
  let M := 2*∏ i, ‖f i‖
  have bd (z) (hz : z ∈ tube closedHalf n) : ‖G z-V z‖≤ M := by
    have h := add_le_add (original_field_bound hμ hβ f hf hf0 hG hGc hz)
      (original_field_bound hν hγ f hf hf0 hV hVc hz)
    exact (norm_sub_le _ _).trans (by simpa only [M,two_mul] using h)
  have hb (z) (hz : z ∈ tube openHalf n) : ‖G z-V z‖ ≤ M :=
    bd z fun i => show 0≤(z i).re from (show 0<(z i).re from hz i).le
  have ha (i : Fin n) : a i≠0 := by dsimp [a]; positivity
  have ac := cauchy_pi_equivalent_volume n a (fun _ => 0) ha
  have hp := (ac.2.restrict E).ae_le he
  have hm (u : Fin n → ℝ) : ‖G (fun i => timePoint 0 (u i)) - V (fun i => timePoint 0 (u i))‖≤M :=
    bd _ fun i => show 0≤(timePoint 0 (u i)).re by simp
  have hM : 0≤M := by dsimp [M]; positivity
  have hh := half_plane_two_constants (hG.1.sub hV.1) (hGc.sub hVc) hb a (fun _=>0) hE hε hM hp
    (Eventually.of_forall hm)
  have ep : (fun i => timePoint (a i) 0) = sample d := by funext i; simp [timePoint,a,sample]
  simpa only [Pi.sub_apply,ep,hG.2.2 d,hV.2.2 d] using hh

/-- A.e. agreement on a specified real-time observation patch. For arbitrary
sequences this predicate does not supply an interpolant: this is proved separately
for each actual nonnegative-coupling Wilson law. -/
def EqualRealTimeTracesOn {n : ℕ} (E : Set (Fin n → ℝ)) (c d : (Fin n → ℕ) → ℂ) : Prop :=
  ∀ G V, IsInterpolation c G → IsInterpolation d V → ContinuousOn G (tube closedHalf n) →
    ContinuousOn V (tube closedHalf n) → ∀ᵐ u ∂volume.restrict E,
      G (fun i => timePoint 0 (u i)) = V (fun i => timePoint 0 (u i))

/-- A time patch of positive Lebesgue measure, with no product or interior
assumption, is equivalent to knowing every raw positive-gap lattice measurement
for the given ordered family of gauge-invariant fields. -/
theorem wilson_samples_eq_iff_partial_real_time {N : ℕ} {β γ : ℝ}
    {μ ν : ProbabilityMeasure (InfiniteGaugeConfig N)} (hμ : IsEvenTimePeriodicLimit N β μ)
    (hν : IsEvenTimePeriodicLimit N γ ν) (hβ : 0≤β) (hγ : 0≤γ)
    (n : ℕ) (f : Fin n → C(InfiniteGaugeConfig N,ℂ)) (hf : ∀ i, GaugeInvariant (f i))
    (hf0 : ∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0})
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) (hpos : 0<volume E) :
    ordinaryGapSamples μ f = ordinaryGapSamples ν f ↔
      EqualRealTimeTracesOn E (ordinaryGapSamples μ f) (ordinaryGapSamples ν f) := by
  constructor
  · intro eq G V hG hV hGc hVc
    exact Eventually.of_forall ((wilson_samples_eq_iff_real_time_traces hμ hν hβ hγ n f hf hf0).1
      eq G V hG hV hGc hVc)
  · intro he
    obtain ⟨⟨G,hG,hGc⟩,_⟩ := wilson_product_poisson_reconstruction hμ hβ n f hf hf0
    obtain ⟨⟨V,hV,hVc⟩,_⟩ := wilson_product_poisson_reconstruction hν hγ n f hf hf0
    obtain ⟨C,hC⟩ := hG.2.1
    obtain ⟨D,hD⟩ := hV.2.1
    have bd (z) (hz : z ∈ tube openHalf n) : ‖G z-V z‖≤C+D :=
      (norm_sub_le _ _).trans (add_le_add (hC z hz) (hD z hz))
    funext d
    let a := fun i => ((d i+1:ℕ):ℝ≥0)
    have hzero := zero_of_boundary_patch (hG.1.sub hV.1) (hGc.sub hVc) bd a
      (fun i => by dsimp [a]; positivity) (fun _=>0) hE hpos
      ((he G V hG hV hGc hVc).mono fun _ e => sub_eq_zero.mpr e)
    have ep : (fun i => timePoint (a i) 0) = sample d := by funext i; simp [timePoint,a,sample]
    rw [ep] at hzero
    exact (hG.2.2 d).symm.trans ((sub_eq_zero.mp hzero).trans (hV.2.2 d))

/-- Each word may have its own observation patch; there need not be a fixed
observable time interval common to all experiments. -/
def PartialWilsonRealTimeData {N : ℕ} (μ ν : ProbabilityMeasure (InfiniteGaugeConfig N))
    (A : StarSubalgebra ℂ C(InfiniteGaugeConfig N,ℂ)) : Prop :=
  ∀ (n : ℕ) (f : Fin n → A), ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ 0<volume E ∧
    EqualRealTimeTracesOn E (ordinaryGapSamples μ (fun i => (f i).val))
      (ordinaryGapSamples ν (fun i => (f i).val))

/-- A.e. partial-time data identify the unique intertwiner of the vacuum, transfer
and orthogonally compressed fields. Multiplication on local states is asserted
for the original representations on the two ambient physical spaces. -/
theorem wilson_observable_sector_of_partial_real_time {N : ℕ} {β γ : ℝ}
    {μ ν : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (hν : IsEvenTimePeriodicLimit N γ ν)
    (hβ : 0≤β) (hγ : 0≤γ) :
    WilsonObservableEquivalenceFrom hμ hν (PartialWilsonRealTimeData μ ν) := by
  obtain ⟨A,hA,π,ρ,hact,hsT,hsV,hu⟩ := wilson_observable_sector_of_real_time hμ hν hβ hγ
  refine ⟨A,hA,π,ρ,hact,hsT,hsV,fun h => hu ?_⟩
  intro n f
  obtain ⟨E,hE,hpos,he⟩ := h n f
  have hm (i : Fin n) := (hA _).1 (f i).property
  apply (wilson_samples_eq_iff_real_time_traces hμ hν hβ hγ n _ (fun i => (hm i).1) (fun i => (hm i).2)).1
  exact (wilson_samples_eq_iff_partial_real_time hμ hν hβ hγ n _ (fun i => (hm i).1)
    (fun i => (hm i).2) hE hpos).2 he

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
