module

public import TruthMines.Results.PhaseOverlap.Local
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# No unpaid singular part

It is enough that a subsequence of scales have bounded window energy.
On a compact null set, test at those scales inside successively smaller
neighbourhoods and use continuity of the neighbourhood measures.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

def lowerEnergy (α β σ : Measure ℝ) (r : ℕ → ℝ) : ℝ≥0∞ :=
  liminf (fun n => ∫⁻ t, window α β σ (r n) t ^ 2) atTop

variable {α β σ ρ : Measure ℝ}
variable [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure σ] [IsFiniteMeasure ρ]
variable {r : ℕ → ℝ}

private lemma compact_null (hα : ρ ≤ α) (hβ : ρ ≤ β)
    (hr : Tendsto r atTop (𝓝[>] 0)) (hf : lowerEnergy α β σ r < ∞)
    {K : Set ℝ} (hk : IsCompact K) (hn : volume K = 0) : ρ K ≤ σ K := by
  obtain ⟨C, hC, hc⟩ := exists_between hf
  have ht := tendsto_measure_thickening_of_isClosed (μ := volume)
    ⟨1, one_pos, hk.isBounded.thickening.measure_lt_top.ne⟩ hk.isClosed
  have hs := tendsto_measure_thickening_of_isClosed (μ := σ)
    ⟨1, one_pos, measure_ne_top _ _⟩ hk.isClosed
  have ha : Tendsto (fun u : ℝ => u + u) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.add hid
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact add_pos hu hu
  have hu : ∀ᶠ u in 𝓝[>] (0 : ℝ), (ρ K - σ (thickening (u+u) K)) ^ 2 ≤
      volume (thickening u K) * C := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 < u := hu
    obtain ⟨n, he, hp, hl⟩ := ((frequently_lt_of_liminf_lt (u := fun n =>
      ∫⁻ t, window α β σ (r n) t ^ 2) (f := atTop) (h := hC)).and_eventually
        ((tendsto_nhdsWithin_iff.mp hr).2.and
          ((tendsto_nhdsWithin_iff.mp hr).1.eventually_lt_const hu'))).exists
    have incl (S : Set ℝ) (x : ℝ) (hx : x ∈ S) :
        closedBall x (r n) ⊆ thickening u S :=
      fun _ hy => mem_thickening_iff.mpr ⟨x, hx, lt_of_le_of_lt (mem_closedBall.mp hy) hl⟩
    exact (local_sq_le hα hβ σ hk.measurableSet isOpen_thickening.measurableSet
      hp (incl K) fun t h => (incl _ t h).trans (thickening_thickening_subset u u K)).trans
        (mul_le_mul_right he.le _)
  have hl := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ρ K)) (hs.comp ha)
    (Or.inl (measure_ne_top ρ K))
  have h := le_of_tendsto_of_tendsto (ENNReal.Tendsto.pow hl)
    (ENNReal.Tendsto.mul_const ht (Or.inr hc.ne)) hu
  rw [hn, zero_mul] at h
  exact tsub_eq_zero_iff_le.mp (eq_zero_of_pow_eq_zero (le_antisymm h zero_le))

lemma null_domination (hα : ρ ≤ α) (hβ : ρ ≤ β)
    (hr : Tendsto r atTop (𝓝[>] 0)) (hf : lowerEnergy α β σ r < ∞)
    {S : Set ℝ} (hs : MeasurableSet S) (hn : volume S = 0) : ρ S ≤ σ S := by
  rw [hs.measure_eq_iSup_isCompact ρ]
  exact iSup_le fun _ => iSup_le fun h => iSup_le fun hk =>
    (compact_null hα hβ hr hf hk (measure_mono_null h hn)).trans (measure_mono h)

end TruthMines.PhaseOverlap
