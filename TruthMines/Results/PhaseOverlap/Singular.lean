module

public import TruthMines.Results.PhaseOverlap.Cuts
public import TruthMines.Results.ReciprocalIsotropy.Radial

/-!
# Where two projections can overlap

Two mutually singular inputs may acquire a common part under a random
linear projection. Almost surely all of the new common part has a
Lebesgue density, even when both inputs have infinite cross energy.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma compact_subset {S : Set E} (hs : MeasurableSet S) (hn : μ Sᶜ = 0)
    {ε : ℝ≥0∞} (he : 0 < ε) : ∃ K ⊆ S, IsCompact K ∧ μ Kᶜ < ε := by
  obtain ⟨K, h, hk, hl⟩ := hs.exists_isCompact_sdiff_lt (measure_ne_top μ _) he.ne'
  refine ⟨K, h, hk, ?_⟩
  rw [measure_sdiff h hk.measurableSet.nullMeasurableSet (measure_ne_top _ _)] at hl
  rw [measure_compl hk.measurableSet (measure_ne_top _ _),
    ← measure_add_measure_compl hs, hn, add_zero]
  exact hl

private lemma small_on_null (h : μ ⟂ₘ ν) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∀ᵐ g ∂stdGaussian E, ∀ S : Set ℝ, MeasurableSet S → volume S = 0 →
      (μ.map (slice linear g) ⊓ ν.map (slice linear g)) S ≤ ε + ε := by
  obtain ⟨A, ha, hk, hu⟩ := compact_subset h.measurableSet_nullSet.compl
    (μ := μ) (by rw [compl_compl, h.measure_nullSet]) he
  obtain ⟨B, hb, hj, hv⟩ := compact_subset h.measurableSet_nullSet h.measure_compl_nullSet he
  have hd : Disjoint A B := disjoint_left.mpr fun _ hx hy => ha hx (hb hy)
  obtain ⟨δ, hp, hn⟩ := hd.exists_thickenings hk hj.isClosed
  have hs : ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b := by
    intro a hx b hy
    exact le_of_not_gt fun hl => disjoint_left.mp hn
      (mem_thickening_iff.mpr ⟨a, hx, by simpa using hp⟩)
      (mem_thickening_iff.mpr ⟨b, hy, hl⟩)
  obtain ⟨H, _, _, hH⟩ := cut_bound μ ν hk.measurableSet hj.measurableSet hp hs
  filter_upwards [hH] with g hg
  intro S hS h₀
  refine (hg S hS).trans ?_
  rw [Measure.restrict_eq_zero.mpr h₀, lintegral_zero_measure, add_zero]
  exact add_le_add hu.le hv.le

theorem overlap_ac (h : μ ⟂ₘ ν) :
    ∀ᵐ g ∂(volume : Measure E),
      μ.map (slice linear g) ⊓ ν.map (slice linear g) ≪ volume := by
  let ε (n : ℕ) := ENNReal.ofReal (1 / (n + 1 : ℝ))
  have he (n : ℕ) : 0 < ε n := ENNReal.ofReal_pos.mpr (by positivity)
  have ht : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply ReciprocalIsotropy.volume_ac_gaussian.ae_le
  filter_upwards [ae_all_iff.mpr fun n => small_on_null h (he n)] with g hg
  apply Measure.AbsolutelyContinuous.mk
  intro S hS h₀
  have hl := ge_of_tendsto (ht.add ht) (Eventually.of_forall fun n => hg n S hS h₀)
  rw [add_zero] at hl
  exact le_antisymm hl zero_le

lemma singular_of_inf_ac {α β : Measure ℝ} (ha : α ⟂ₘ volume) (h : α ⊓ β ≪ volume) :
    α ⟂ₘ β := by
  have hs := ha.mono_ac (Measure.absolutelyContinuous_of_le
    (inf_le_left : α ⊓ β ≤ α)) h
  rw [Measure.mutuallySingular_iff_disjoint, disjoint_self] at hs
  exact Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr hs)

theorem one_sided (h : μ ⟂ₘ ν) :
    ∀ᵐ g ∂(volume : Measure E), μ.map (slice linear g) ⟂ₘ volume →
      μ.map (slice linear g) ⟂ₘ ν.map (slice linear g) := by
  filter_upwards [overlap_ac h] with g hg
  exact fun hs => singular_of_inf_ac hs hg

end TruthMines.PhaseOverlap
