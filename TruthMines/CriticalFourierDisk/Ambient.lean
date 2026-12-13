module

public import TruthMines.CriticalFourierDisk.Moment

/-!
# Moving the coupling between the closed ball and Euclidean space
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level noise
open TruthMines.WeightedFourier
open Finset

open TruthMines.FourierCritical

variable {d : ℕ} {p D K : ℝ} {μ ν : Measure (Space d)} [IsProbabilityMeasure μ]

lemma restrict_disk (hμ : Inside μ 1) :
    ∃ α : Measure (Disk d), IsProbabilityMeasure α ∧ realize α = μ := by
  let f : Disk d → Space d := Subtype.val
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe measurableSet_closedBall
  have he : realize (μ.comap f) = μ := by
    change (μ.comap f).map f = μ
    rw [hf.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [hμ] with x hx using ⟨⟨x,mem_closedBall_zero_iff.mpr hx⟩,rfl⟩
  refine ⟨μ.comap f,?_,he⟩
  apply (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mp
  rw [show (μ.comap f).map f = μ from he]
  infer_instance

omit [IsProbabilityMeasure μ] in
lemma ambient_weighted {W : ℝ → ℝ} {γ : Measure (Disk d × Disk d)}
    [IsProbabilityMeasure γ] (hl : realize γ.fst = μ) (hr : realize γ.snd = ν)
    (ht : WeightedSquare γ W K) :
    let f := fun z : Disk d × Disk d => (z.1.val,z.2.val)
    IsProbabilityMeasure (γ.map f) ∧ (γ.map f).fst = μ ∧ (γ.map f).snd = ν ∧
      WeightedSquare (γ.map f) W K := by
  intro f
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,?_,?_,?_⟩
  · rw [Measure.fst,Measure.map_map measurable_fst hf]
    rw [realize,Measure.fst,Measure.map_map (by fun_prop) measurable_fst] at hl
    exact hl
  · rw [Measure.snd,Measure.map_map measurable_snd hf]
    rw [realize,Measure.snd,Measure.map_map (by fun_prop) measurable_snd] at hr
    exact hr
  intro t hpos hdec N
  have he (r : ℝ) : weightedTail (γ.map f) W r = weightedTail γ W r := by
    rw [weightedTail,Measure.real,Measure.map_apply hf (by measurability)]
    rfl
  simp_rw [he]
  exact ht t hpos hdec N

omit [IsProbabilityMeasure μ] in
lemma ambient (hp : 1 < p) (hK : 0 < K) {γ : Measure (Disk d × Disk d)}
    [IsProbabilityMeasure γ] (hl : realize γ.fst = μ) (hr : realize γ.snd = ν)
    (ht : TailSquare γ p (K*D)) :
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      TailSquare η p (K*D) ∧ Integrable (fun z => dist z.1 z.2 ^ p) η ∧
      (0 < D → 1 ≤ depth D →
        (∫ z, dist z.1 z.2 ^ p ∂η) ≤ strongFactor p K * D * √(depth D)) := by
  let f := fun z : Disk d × Disk d => (z.1.val,z.2.val)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Continuous (fun z : Space d × Space d => dist z.1 z.2 ^ p) := by
    have hu := zero_lt_one.trans hp
    fun_prop
  obtain ⟨hγ,h1,h2,h3⟩ := ambient_weighted (W := fun r => r^p) hl hr ht
  refine ⟨γ.map f,hγ,h1,h2,h3,?_,?_⟩
  · rw [integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable]
    exact (hg.comp (show Continuous f by unfold f; fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro hD hd
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable]
  exact ht.moment hp hK hD hd

end TruthMines.CriticalFourierDisk
