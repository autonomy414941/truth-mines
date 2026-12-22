module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelProjectionModel
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Topology.Sequences

/-!
# One continuous approximation for indicators in many spectral measures

Approximation in one dominating finite measure works simultaneously for all smaller
finite measures. This lets a vector-state construction glue different cyclic
spaces without assuming a single common spectral measure at the outset.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelResolution

open MeasureTheory Filter
open scoped Topology ENNReal

variable {K : Type*} [MeasurableSpace K]

/-- The actual class of a Borel indicator in the square-integrable space. -/
def indicatorVector (μ : Measure K) [IsFiniteMeasure μ] (b : Event K) : Lp ℂ 2 μ :=
  indicatorConstLp 2 b.property (measure_ne_top μ b.val) (1:ℂ)

theorem indicatorVector_ae (μ : Measure K) [IsFiniteMeasure μ] (b : Event K) :
    ⇑(indicatorVector μ b) =ᵐ[μ] b.val.indicator (fun _ => (1:ℂ)) :=
  indicatorConstLp_coeFn

variable [MetricSpace K] [CompactSpace K] [BorelSpace K]

private theorem error_ae (μ : Measure K) [IsFiniteMeasure μ] (b : Event K) (f : C(K,ℂ)) :
    ⇑(ContinuousMap.toLp 2 μ ℂ f - indicatorVector μ b) =ᵐ[μ]
      (fun k => f k - b.val.indicator (fun _ => (1:ℂ)) k) := by
  filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 μ ℂ f) (indicatorVector μ b),
    ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℂ) f, indicatorVector_ae μ b] with k h a c
  exact h.trans (congrArg₂ (· - ·) a c)

theorem approximation_error_mono (μ ν : Measure K) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≤ ν) (b : Event K) (f : C(K,ℂ)) :
    ‖ContinuousMap.toLp 2 μ ℂ f - indicatorVector μ b‖ ≤
      ‖ContinuousMap.toLp 2 ν ℂ f - indicatorVector ν b‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
  rw [eLpNorm_congr_ae (error_ae μ b f),eLpNorm_congr_ae (error_ae ν b f)]
  exact eLpNorm_mono_measure _ h

/-- For a fixed Borel event the same sequence works in all measures dominated by ν.
For finitely many vector states one may take ν to be their sum. -/
theorem simultaneous_indicator_approximation (ν : Measure K) [IsFiniteMeasure ν] (b : Event K) :
    ∃ f : ℕ → C(K,ℂ), ∀ (μ : Measure K) [IsFiniteMeasure μ], μ ≤ ν →
      Tendsto (fun n => ContinuousMap.toLp 2 μ ℂ (f n)) atTop (𝓝 (indicatorVector μ b)) := by
  have hd : DenseRange (ContinuousMap.toLp 2 ν ℂ : C(K,ℂ) →L[ℂ] Lp ℂ 2 ν) :=
    ContinuousMap.toLp_denseRange ℂ ν ℂ (by norm_num)
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp (hd (indicatorVector ν b))
  choose f hf using hu
  refine ⟨f,?_⟩
  intro μ _ hm
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp lim ε he
  refine ⟨N,fun n hn => ?_⟩
  have hn' := hN n hn
  rw [← hf n,dist_eq_norm] at hn'
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (approximation_error_mono μ ν hm b (f n)) hn'

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelResolution
