module

public import TruthMines.Results.PhaseOverlap.NullSets
public import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# From window bounds to domination of measures

Lebesgue differentiation controls the absolutely continuous part. The
null-set estimate is essential for the complementary singular part.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

def density (α β σ : Measure ℝ) (r : ℕ → ℝ) (t : ℝ) :=
  liminf (fun n => window α β σ (r n) t) atTop

variable {α β σ ρ : Measure ℝ}
variable [IsFiniteMeasure σ] [IsFiniteMeasure ρ]
variable {r : ℕ → ℝ}

lemma ae_average (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∀ᵐ t ∂volume, Tendsto (fun n => average ρ (r n) t) atTop (𝓝 (ρ.rnDeriv volume t)) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ρ volume] with t ht
  simp_rw [Real.volume_closedBall] at ht
  exact ht.comp hr

private lemma ae_derivative (hα : ρ ≤ α) (hβ : ρ ≤ β) (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hr : Tendsto r atTop (𝓝[>] 0)) :
    ρ.rnDeriv volume ≤ᵐ[volume] σ.rnDeriv volume + density α β σ r := by
  filter_upwards [ae_average ρ hr, ae_average σ hr, ρ.rnDeriv_lt_top volume] with t h₁ h₂ h₃
  rw [Pi.add_apply, ← tsub_le_iff_left, density, ← (ENNReal.Tendsto.sub h₁ h₂ (Or.inl h₃.ne)).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n =>
    tsub_le_iff_left.mpr (average_le hα hβ σ (r n) t))

private lemma ac_domination (hα : ρ ≤ α) (hβ : ρ ≤ β) (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hr : Tendsto r atTop (𝓝[>] 0)) :
    volume.withDensity (ρ.rnDeriv volume) ≤ σ + volume.withDensity (density α β σ r) := by
  refine (withDensity_mono (ae_derivative hα hβ σ hr)).trans ?_
  apply Measure.le_iff.mpr
  intro S hs
  rw [withDensity_apply _ hs, Measure.add_apply, withDensity_apply _ hs]
  simp only [Pi.add_apply]
  rw [lintegral_add_left (σ.measurable_rnDeriv volume), ← withDensity_apply _ hs]
  exact add_le_add_left (σ.withDensity_rnDeriv_le volume S) _

variable [IsFiniteMeasure α] [IsFiniteMeasure β]

/-- A common submeasure can exceed the charge only by a density. -/
theorem domination (hα : ρ ≤ α) (hβ : ρ ≤ β)
    (hr : Tendsto r atTop (𝓝[>] 0)) (hf : lowerEnergy α β σ r < ∞) :
    ρ ≤ σ + volume.withDensity (density α β σ r) := by
  have h := ρ.mutuallySingular_singularPart volume
  let S := h.nullSetᶜ
  have hs : MeasurableSet S := h.measurableSet_nullSet.compl
  apply Measure.le_iff.mpr
  intro A ha
  have he : ρ (A \ S) = volume.withDensity (ρ.rnDeriv volume) (A \ S) := by
    have hc : ρ.singularPart volume (A \ S) = 0 :=
      measure_mono_null (by simpa only [S, compl_compl] using
        (show A \ S ⊆ Sᶜ from sdiff_subset_compl A S)) h.measure_nullSet
    conv => lhs; rw [← ρ.rnDeriv_add_singularPart volume, Measure.add_apply, hc, add_zero]
  rw [← measure_inter_add_sdiff A hs, ← measure_inter_add_sdiff (μ := σ + _) A hs, he]
  exact add_le_add ((null_domination hα hβ hr hf (ha.inter hs)
    (measure_mono_null inter_subset_right h.measure_compl_nullSet)).trans
      (by rw [Measure.add_apply]; exact le_self_add))
    (ac_domination hα hβ σ hr _)

end TruthMines.PhaseOverlap
