module

public import TruthMines.Results.PhaseOverlap.Density
public import TruthMines.Results.ReciprocalCapacity.Dyadic
public import TruthMines.Results.ReciprocalCapacity.Entropy

/-!
# The one-dimensional obstruction

Finiteness of the inverse-distance integral forces a sequence of
shrinking ball averages to vanish. Consequently a measure satisfying
the condition Lebesgue almost everywhere is singular.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

open ReciprocalCapacity

theorem inverse_singular (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ᵐ t ∂volume, (∫⁻ y, inverse (dist y t) ∂μ) < ∞) : μ ⟂ₘ volume := by
  let r (n : ℕ) := radius n / 2
  have hr : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => half_pos (radius_pos n)⟩
    simpa [r] using tendsto_radius.div_const 2
  apply (μ.rnDeriv_eq_zero volume).mp
  filter_upwards [ae_average μ hr, h] with t ht hf
  have hs := (integral_inverse_finite_iff μ (f := fun y => dist y t)
    (by fun_prop) (fun _ => dist_nonneg)).mp hf
  unfold series at hs
  apply le_antisymm _ zero_le
  refine le_of_tendsto_of_tendsto' ht (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs.ne) ?_
  intro n
  have he : (width (r n))⁻¹ = (2 : ℝ≥0∞) ^ n := by
    rw [width, show 2 * r n = radius n from mul_div_cancel₀ _ (by norm_num),
      radius, ENNReal.ofReal_inv_of_pos (by positivity), inv_inv,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  dsimp only
  rw [average, div_eq_mul_inv, he, mul_comm]
  exact mul_le_mul_right (measure_mono
    (closedBall_subset_ball (half_lt_self (radius_pos n)))) _

end TruthMines.PhaseOverlap
