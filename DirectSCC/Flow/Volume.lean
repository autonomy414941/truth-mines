module

public import DirectSCC.Flow.Weighted
public import DirectSCC.Flow.Geometry

/-! # Metric volume on noncompact smooth four-manifolds -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open MeasureTheory ManifoldDivergence
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
local notation "X" => EuclideanSpace ℝ (Fin 4)
local notation "I₀" => 𝓘(ℝ,X)
namespace Geometry
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace X M] [IsManifold I₀ ∞ M]
  [MeasurableSpace M] [BorelSpace M] (g : Geometry X M)
variable {c d : OpenPartialHomeomorph M X} {s : Set M} {ν : Measure M}


/-- A volume measure agrees with the core metric density on every chart. -/
def IsVolume (ν : Measure M) : Prop :=
  ∀ (c : OpenPartialHomeomorph M X), c ∈ IsManifold.maximalAtlas I₀ ∞ M →
    ∀ s ⊆ c.source, MeasurableSet s → ν s = chartMeasure g.G.toPseudoRiemannianMetric c s

omit [T2Space M] in
lemma chart_overlap (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas I₀ ∞ M) (hs : MeasurableSet s)
    (hi : s ⊆ c.source ∩ d.source) :
    chartMeasure g.G.toPseudoRiemannianMetric c s =
      chartMeasure g.G.toPseudoRiemannianMetric d s := by
  let f : M → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_one.indicator hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs,
    chartMeasure_lintegral _ hc hf,chartMeasure_lintegral _ hd hf]
  refine chartLIntegral_eq_of_support_subset admissibleModel_boundaryless _ hc hd ?_
  intro x hx
  exact hi (by by_contra h; exact hx (indicator_of_notMem h _))

variable [SecondCountableTopology M]

omit [T2Space M] in
lemma split_charts (p : M) :
    ∃ (c : ℕ → OpenPartialHomeomorph M X) (A : ℕ → Set M),
      (∀ i, c i ∈ IsManifold.maximalAtlas I₀ ∞ M) ∧
      (∀ i, A i ⊆ (c i).source) ∧ (∀ i, MeasurableSet (A i)) ∧
      (Pairwise fun i j => Disjoint (A i) (A j)) ∧ ⋃ i, A i = univ := by
  let U := fun x : M => (chartAt X x).source
  obtain ⟨T,hT,hU⟩ := TopologicalSpace.isOpen_iUnion_countable U (fun x => (chartAt X x).open_source)
  have hc : ⋃ x ∈ T, U x = univ := by
    rw [hU,eq_univ_iff_forall]
    exact fun x => mem_iUnion.mpr ⟨x,mem_chart_source X x⟩
  have hn : T.Nonempty := by
    obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp (show p ∈ ⋃ x ∈ T, U x by simp [hc])
    exact ⟨x,hx⟩
  obtain ⟨a,rfl⟩ := hT.exists_eq_range hn
  let B := U ∘ a
  refine ⟨fun n => chartAt X (a n),disjointed B,fun n => IsManifold.chart_mem_maximalAtlas _,
    disjointed_subset B,fun n => MeasurableSet.disjointed (fun i =>
      (chartAt X (a i)).open_source.measurableSet) n,disjoint_disjointed B,?_⟩
  rw [iUnion_disjointed]
  simpa [B,comp_def] using hc

omit [T2Space M] in
lemma volume_exists (p : M) : ∃ ν : Measure M, g.IsVolume ν := by
  obtain ⟨c,A,hc,hi,hm,hd,hU⟩ := split_charts p
  let μ := fun n => (chartMeasure g.G.toPseudoRiemannianMetric (c n)).restrict (A n)
  refine ⟨Measure.sum μ,?_⟩
  intro d he s hs hms
  have h1 : ⋃ n, s ∩ A n = s := by rw [← inter_iUnion,hU,inter_univ]
  have h2 : Pairwise fun i j => Disjoint (s ∩ A i) (s ∩ A j) :=
    fun _ _ hij => (hd hij).mono inter_subset_right inter_subset_right
  rw [Measure.sum_apply _ hms]
  conv_rhs => rw [←h1, measure_iUnion h2 (fun n => hms.inter (hm n))]
  apply tsum_congr
  intro n
  unfold μ
  rw [Measure.restrict_apply hms]
  exact g.chart_overlap (hc n) he (hms.inter (hm n))
    (fun _ hx => ⟨hi n hx.2,hs hx.1⟩)

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
