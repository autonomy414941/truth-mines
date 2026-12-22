module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelCyclic

/-! # Gluing indicator vectors for all states into one bounded Hilbert operator -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelResolution

open MeasureTheory SpacetimeSpectrum Filter
open scoped Topology ENNReal

variable {K H : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Rep" => C(K,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)

theorem tendsto_projected (Φ : Rep) (b : Event K) (x : H) (f : ℕ → C(K,ℂ))
    (h : Tendsto (fun n => ContinuousMap.toLp 2 (vectorMeasure Φ x) ℂ (f n)) atTop
      (𝓝 (indicatorVector (vectorMeasure Φ x) b))) :
    Tendsto (fun n => Φ (f n) x) atTop (𝓝 (projectedVector Φ b x)) := by
  have t := (stateEmbedding Φ x).continuous.continuousAt.tendsto.comp h
  simpa only [Function.comp_def,stateEmbedding_test,projectedVector] using t

theorem projectedVector_add (Φ : Rep) (b : Event K) (x y : H) :
    projectedVector Φ b (x+y) = projectedVector Φ b x + projectedVector Φ b y := by
  let a := vectorMeasure Φ x
  let c := vectorMeasure Φ y
  let d := vectorMeasure Φ (x+y)
  obtain ⟨f,hf⟩ := simultaneous_indicator_approximation (a+c+d) b
  have xlim := tendsto_projected Φ b x f (hf a (Measure.le_add_right (Measure.le_add_right le_rfl)))
  have ylim := tendsto_projected Φ b y f (hf c (Measure.le_add_right (Measure.le_add_left le_rfl)))
  have zlim := tendsto_projected Φ b (x+y) f (hf d (Measure.le_add_left le_rfl))
  apply tendsto_nhds_unique zlim
  simpa only [map_add] using xlim.add ylim

theorem projectedVector_smul (Φ : Rep) (b : Event K) (r : ℂ) (x : H) :
    projectedVector Φ b (r • x) = r • projectedVector Φ b x := by
  let a := vectorMeasure Φ x
  let c := vectorMeasure Φ (r • x)
  obtain ⟨f,hf⟩ := simultaneous_indicator_approximation (a+c) b
  have xlim := tendsto_projected Φ b x f (hf a (Measure.le_add_right le_rfl))
  have zlim := tendsto_projected Φ b (r • x) f (hf c (Measure.le_add_left le_rfl))
  apply tendsto_nhds_unique zlim
  simpa only [map_smul] using (tendsto_const_nhds (x := r)).smul xlim

theorem projectedVector_norm_le (Φ : Rep) (b : Event K) (x : H) :
    ‖projectedVector Φ b x‖ ≤ ‖x‖ := by
  let μ := vectorMeasure Φ x
  let W := stateEmbedding Φ x
  let e := (1 : C(K,ℂ))
  calc
    ‖projectedVector Φ b x‖ = ‖indicatorVector μ b‖ := W.norm_map _
    _ ≤ ‖ContinuousMap.toLp 2 μ ℂ e‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [indicatorVector_ae μ b,ContinuousMap.coeFn_toLp (p:=2) μ (𝕜:=ℂ) e]
        with k hk he
      rw [hk,he]
      by_cases h : k ∈ b.val <;> simp [h,e]
    _ = ‖W (ContinuousMap.toLp 2 μ ℂ e)‖ := (W.norm_map _).symm
    _ = ‖x‖ := by change ‖stateEmbedding Φ x (ContinuousMap.toLp 2 _ ℂ 1)‖ = _; rw [stateEmbedding_test,map_one]; rfl

/-- The common globally bounded event operator, not one operator per cyclic state. -/
def projection (Φ : Rep) (b : Event K) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({toFun := projectedVector Φ b, map_add' := projectedVector_add Φ b,
      map_smul' := projectedVector_smul Φ b} : H →ₗ[ℂ] H) 1
    (fun x => by simpa using projectedVector_norm_le Φ b x)

@[simp] theorem projection_apply (Φ : Rep) (b : Event K) (x : H) :
    projection Φ b x = projectedVector Φ b x := rfl

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelResolution
