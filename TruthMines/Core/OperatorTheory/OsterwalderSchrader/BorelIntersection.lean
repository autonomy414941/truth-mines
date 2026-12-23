module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelOperator

/-!
# Intersection of spectral events is operator composition on the full Hilbert space

The proof uses the same approximants in the measures of x and P(C)x. It never
presumes that independently chosen cyclic embeddings agree on overlapping sectors.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelResolution

open MeasureTheory SpacetimeSpectrum Filter
open TruthMines.Core.OperatorTheory.OsterwalderSchrader (continuousL2Multiplier continuousL2Multiplier_ae
  continuousL2Multiplier_toLp)
open scoped Topology ENNReal

variable {K H : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Rep" => C(K,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)

private def cut (μ : Measure K) [IsFiniteMeasure μ] (b : Event K) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2
    (indicatorConstLp ∞ b.property (measure_ne_top μ b.val) (1:ℂ))

omit [MetricSpace K] [CompactSpace K] [BorelSpace K] in
private theorem cut_ae (μ : Measure K) [IsFiniteMeasure μ] (b : Event K) (v : Lp ℂ 2 μ) :
    cut μ b v =ᵐ[μ] (fun k => b.val.indicator (fun _ => (1:ℂ)) k * v k) := by
  let q := indicatorConstLp ∞ b.property (measure_ne_top μ b.val) (1:ℂ)
  have h : ⇑q =ᵐ[μ] b.val.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=2) q v,h] with k hk he
  exact hk.trans (congrArg (· * v k) he)

private theorem cut_test (μ : Measure K) [IsFiniteMeasure μ] (c : Event K) (g : C(K,ℂ)) :
    cut μ c (ContinuousMap.toLp 2 μ ℂ g) = continuousL2Multiplier μ g (indicatorVector μ c) := by
  apply Lp.ext
  filter_upwards [cut_ae μ c (ContinuousMap.toLp 2 μ ℂ g),continuousL2Multiplier_ae μ g (indicatorVector μ c),
    ContinuousMap.coeFn_toLp (p:=2) μ (𝕜:=ℂ) g,indicatorVector_ae μ c] with k ha hb hf hi
  rw [ha,hb,hf,hi,mul_comm]

omit [MetricSpace K] [CompactSpace K] [BorelSpace K] in
private theorem cut_indicator (μ : Measure K) [IsFiniteMeasure μ] (b c : Event K) :
    cut μ c (indicatorVector μ b) = indicatorVector μ ⟨b.val ∩ c.val,b.property.inter c.property⟩ := by
  apply Lp.ext
  filter_upwards [cut_ae μ c (indicatorVector μ b),indicatorVector_ae μ b,
    indicatorVector_ae μ ⟨b.val ∩ c.val,b.property.inter c.property⟩] with k hc hb hbc
  rw [hc,hb,hbc]
  by_cases a : k ∈ b.val <;> by_cases d : k ∈ c.val <;> simp [a,d]

private theorem stateEmbedding_multiply (Φ : Rep) (x : H) (g : C(K,ℂ))
    (z : Lp ℂ 2 (vectorMeasure Φ x)) :
    stateEmbedding Φ x (continuousL2Multiplier (vectorMeasure Φ x) g z) = Φ g (stateEmbedding Φ x z) := by
  let μ := vectorMeasure Φ x
  let W := stateEmbedding Φ x
  have d : Dense (Set.range (ContinuousMap.toLp 2 μ ℂ : C(K,ℂ) →L[ℂ] Lp ℂ 2 μ)) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)
  refine d.induction (P := fun z => W (continuousL2Multiplier μ g z) = Φ g (W z)) ?_ ?_ z
  · rintro _ ⟨f,rfl⟩
    rw [continuousL2Multiplier_toLp]
    simp only [W,μ,stateEmbedding_test,map_mul]
    rfl
  · exact isClosed_eq (W.continuous.comp (continuousL2Multiplier μ g).continuous) ((Φ g).continuous.comp W.continuous)

/-- Multiplication of the global event operators corresponds to intersection for
every observable simultaneously, not just diagonal matrix elements in one sector. -/
theorem projection_inter (Φ : Rep) (b c : Event K) :
    projection Φ b * projection Φ c = projection Φ ⟨b.val ∩ c.val,b.property.inter c.property⟩ := by
  ext x
  let y := projectedVector Φ c x
  let μ := vectorMeasure Φ x
  let ν := vectorMeasure Φ y
  let W := stateEmbedding Φ x
  obtain ⟨f,hf⟩ := simultaneous_indicator_approximation (μ+ν) b
  have b₁ := tendsto_projected Φ b y f (hf ν (Measure.le_add_left le_rfl))
  have b₂ := ((W.continuous.comp (cut μ c).continuous).continuousAt.tendsto).comp (hf μ (Measure.le_add_right le_rfl))
  have pt (n : ℕ) : W (cut μ c (ContinuousMap.toLp 2 μ ℂ (f n))) = Φ (f n) y := by
    rw [cut_test]; exact stateEmbedding_multiply Φ x (f n) (indicatorVector μ c)
  have lim : Tendsto (fun n => Φ (f n) y) atTop
      (𝓝 (projectedVector Φ ⟨b.val ∩ c.val,b.property.inter c.property⟩ x)) := by
    simpa only [Function.comp_def,pt,cut_indicator,W,μ,projectedVector] using b₂
  exact tendsto_nhds_unique b₁ lim

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelResolution
