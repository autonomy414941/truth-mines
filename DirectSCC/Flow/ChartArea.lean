module

public import DirectSCC.Flow.Volume

/-! # The intrinsic measure in an arbitrary smooth chart -/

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


omit [T2Space M] [ChartedSpace X M] [IsManifold I₀ ∞ M]
    [MeasurableSpace M] [BorelSpace M] in
lemma range_ext (c : OpenPartialHomeomorph M X) : (c.extend I₀).target = c.target := by
  rw [c.extend_target]
  change id ⁻¹' c.target ∩ range (id : X → X) = _
  rw [range_id,inter_univ,preimage_id]

omit [T2Space M] [ChartedSpace X M] [IsManifold I₀ ∞ M]
    [MeasurableSpace M] [BorelSpace M] in
lemma in_chart (hi : s ⊆ c.source) :
    c '' s = c.target ∩ c.symm ⁻¹' s := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨c.map_source (hi hx),by rwa [mem_preimage,c.left_inv (hi hx)]⟩
  · rintro ⟨hy,hx⟩
    exact ⟨c.symm y,hx,c.right_inv hy⟩

omit [T2Space M] in
lemma chart_area (hν : g.IsVolume ν) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (hi : s ⊆ c.source) (hs : MeasurableSet s) :
    ν s = ∫⁻ y in c '' s,
      ENNReal.ofReal (chartVolumeDensity g.G.toPseudoRiemannianMetric c y) := by
  rw [hν c hc s hi hs,chartMeasure,range_ext]
  let f := fun y => ENNReal.ofReal (chartVolumeDensity g.G.toPseudoRiemannianMetric c y)
  have ht := c.open_target.measurableSet
  have hm : AEMeasurable c.symm ((volume.restrict c.target).withDensity f) :=
    (c.continuousOn_symm.aemeasurable ht).mono_ac (withDensity_absolutelyContinuous _ _)
  change Measure.map c.symm ((volume.restrict c.target).withDensity f) s = _
  rw [Measure.map_apply_of_aemeasurable hm hs,← restrict_withDensity ht,
    Measure.restrict_apply' ht,inter_comm,←in_chart hi,withDensity_apply f]
  rw [in_chart hi]
  exact measurable_pull ht c.continuousOn_symm hs

omit [T2Space M] in
lemma volume_unique [SecondCountableTopology M] (p : M)
    {ν' : Measure M} (hν : g.IsVolume ν) (hν' : g.IsVolume ν') : ν = ν' := by
  obtain ⟨c,A,hc,hi,hm,hd,hU⟩ := split_charts p
  ext s hs
  have h1 : ⋃ n, s ∩ A n = s := by rw [← inter_iUnion,hU,inter_univ]
  have h2 : Pairwise fun i j => Disjoint (s ∩ A i) (s ∩ A j) :=
    fun _ _ hij => (hd hij).mono inter_subset_right inter_subset_right
  rw [← h1,measure_iUnion h2 (fun i => hs.inter (hm i)),measure_iUnion h2 (fun i => hs.inter (hm i))]
  apply tsum_congr
  intro i
  have hx : s ∩ A i ⊆ (c i).source := inter_subset_right.trans (hi i)
  rw [hν _ (hc i) _ hx (hs.inter (hm i)),hν' _ (hc i) _ hx (hs.inter (hm i))]

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
