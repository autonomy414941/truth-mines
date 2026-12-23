module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelCyclic
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # Strong countable additivity of indicators in finite spectral L² spaces -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelResolution

open MeasureTheory Filter
open scoped Topology ENNReal

variable {K : Type*} [MeasurableSpace K]

private def finiteEvent (b : ℕ → Event K) (s : Finset ℕ) : Event K :=
  ⟨⋃ i ∈ s, (b i).val, MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => (b i).property))⟩

/-- The countable union as one measurable event. -/
def unionEvent (b : ℕ → Event K) : Event K :=
  ⟨⋃ i, (b i).val,MeasurableSet.iUnion (fun i => (b i).property)⟩

private def tailEvent (b : ℕ → Event K) (s : Finset ℕ) : Event K :=
  ⟨(unionEvent b).val \ (finiteEvent b s).val,(unionEvent b).property.diff (finiteEvent b s).property⟩

private theorem tail_antitone (b : ℕ → Event K) : Antitone (fun s => (tailEvent b s).val) := by
  intro s t h k hk
  refine ⟨hk.1,?_⟩
  intro he
  obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp he
  exact hk.2 (Set.mem_iUnion₂.mpr ⟨i,h hi,hit⟩)

private theorem tail_inter (b : ℕ → Event K) : (⋂ s : Finset ℕ, (tailEvent b s).val) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro k hk
  have h := Set.mem_iInter.mp hk
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (h ∅).1
  exact (h {j}).2 (Set.mem_iUnion₂.mpr ⟨j,Finset.mem_singleton_self j,hj⟩)

private theorem finiteSum_indicator (μ : Measure K) [IsFiniteMeasure μ] (b : ℕ → Event K)
    (hd : Pairwise (fun i j => Disjoint (b i).val (b j).val)) (s : Finset ℕ) :
    indicatorVector μ (finiteEvent b s) = ∑ i ∈ s, indicatorVector μ (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    apply Lp.ext
    filter_upwards [indicatorVector_ae μ (finiteEvent b ∅),Lp.coeFn_zero ℂ 2 μ] with k hk hz
    have hk₀ : (indicatorVector μ (finiteEvent b ∅)) k = 0 := by simpa [finiteEvent] using hk
    exact hk₀.trans (by simpa using hz.symm)
  | @insert a s ha rec =>
    have dis : Disjoint (b a).val (finiteEvent b s).val := by
      apply Set.disjoint_left.mpr
      intro k hk he
      obtain ⟨i,hi,hki⟩ := Set.mem_iUnion₂.mp he
      have hai : a ≠ i := by intro h; subst i; exact ha hi
      exact Set.disjoint_left.mp (hd hai) hk hki
    have pair : finiteEvent b (insert a s) =
        ⟨(b a).val ∪ (finiteEvent b s).val,(b a).property.union (finiteEvent b s).property⟩ := by
      apply Subtype.ext
      ext k
      simp [finiteEvent]
    rw [pair,Finset.sum_insert ha,← rec]
    exact indicatorConstLp_disjoint_union (b a).property (finiteEvent b s).property
      (measure_ne_top μ _) (measure_ne_top μ _) dis (1:ℂ)

private theorem tail_difference (μ : Measure K) [IsFiniteMeasure μ] (b : ℕ → Event K)
    (s : Finset ℕ) :
    indicatorVector μ (unionEvent b) - indicatorVector μ (finiteEvent b s) =
      indicatorVector μ (tailEvent b s) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (indicatorVector μ (unionEvent b)) (indicatorVector μ (finiteEvent b s)),
    indicatorVector_ae μ (unionEvent b),indicatorVector_ae μ (finiteEvent b s),indicatorVector_ae μ (tailEvent b s)]
    with k hs hu hf ht
  change (indicatorVector μ (unionEvent b) - indicatorVector μ (finiteEvent b s)) k = _
  rw [hs,Pi.sub_apply,hu,hf,ht]
  have sub : (finiteEvent b s).val ⊆ (unionEvent b).val := by
    intro y hy; obtain ⟨i,_,h⟩ := Set.mem_iUnion₂.mp hy; exact Set.mem_iUnion.mpr ⟨i,h⟩
  by_cases h : k ∈ (finiteEvent b s).val
  · simp [h,sub h,tailEvent]
  · by_cases h' : k ∈ (unionEvent b).val <;> simp [h,h',tailEvent]

/-- Disjoint event indicators sum in the actual Hilbert norm over the net of all
finite subsums. This does not replace strong additivity by scalar weak convergence. -/
theorem hasSum_indicatorVector (μ : Measure K) [IsFiniteMeasure μ] (b : ℕ → Event K)
    (hd : Pairwise (fun i j => Disjoint (b i).val (b j).val)) :
    HasSum (fun i => indicatorVector μ (b i)) (indicatorVector μ (unionEvent b)) := by
  have hm := tendsto_measure_iInter_atTop (μ:=μ) (fun s => (tailEvent b s).property.nullMeasurableSet)
    (tail_antitone b) ⟨∅,measure_ne_top μ _⟩
  rw [tail_inter,measure_empty] at hm
  have hr : Tendsto (fun s : Finset ℕ => μ.real (tailEvent b s).val) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Measure.real,ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0:ENNReal) ≠ ⊤)).tendsto.comp hm
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hr
  change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, indicatorVector μ (b i)) atTop (𝓝 _)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have e (s : Finset ℕ) :
      ‖(∑ i ∈ s, indicatorVector μ (b i)) - indicatorVector μ (unionEvent b)‖ =
      Real.sqrt (μ.real (tailEvent b s).val) := by
    rw [← finiteSum_indicator μ b hd s,norm_sub_rev,tail_difference]
    unfold indicatorVector
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),Real.sqrt_eq_rpow]
    norm_num
  simpa only [Function.comp_def,e,Real.sqrt_zero] using hs

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelResolution
