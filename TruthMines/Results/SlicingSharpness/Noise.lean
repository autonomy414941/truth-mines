module

public import TruthMines.Results.MomentSlicing.Endpoint

/-!
# Translation in total variation of a bounded smoothing law
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {d : ℕ}

def noise (d : ℕ) : Measure (Space d) :=
  (volume (ball (0 : Space d) 1))⁻¹ • (volume.restrict (ball 0 1))

instance noise_prob (d : ℕ) : IsProbabilityMeasure (noise d) := by
  constructor
  rw [noise,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

lemma noise_norm (d : ℕ) : ∀ᵐ z ∂noise d, ‖z‖ ≤ 1 := by
  rw [ae_iff,noise,Measure.smul_apply,smul_eq_mul]
  refine mul_eq_zero_of_right _ (ae_iff.mp ?_)
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  simpa only [mem_ball,dist_zero_right] using (mem_ball.mp hx).le

lemma noise_integral (g : Space d → ℝ) :
    (∫ z, g z ∂noise d) = (unitVolume (Space d))⁻¹ * ∫ z in ball (0:Space d) 1, g z := by
  rw [noise,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,unitVolume,Measure.real_def]

private lemma shift_integral (g : Space d → ℝ) (v : Space d) :
    (∫ z in ball (0:Space d) 1, g (z+v)) = ∫ z in ball v 1, g z := by
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball]
  conv_rhs => rw [← integral_add_right_eq_self (μ := volume) _ v]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have he : z+v ∈ ball v 1 ↔ z ∈ ball (0:Space d) 1 := by
    simp [mem_ball,dist_eq_norm]
  dsimp only
  by_cases hz : z ∈ ball (0:Space d) 1
  · rw [indicator_of_mem hz,indicator_of_mem (he.mpr hz)]
  rw [indicator_of_notMem hz,indicator_of_notMem (mt he.mp hz)]

private lemma remainder (g : Space d → ℝ) (hg : Continuous g) {B : ℝ} (hb : ∀ z, |g z| ≤ B)
    {r : ℝ} (hu : r < 1) {v : Space d} (hv : ‖v‖ ≤ r) :
    |(∫ z in ball v 1, g z) - (∫ z in ball (0:Space d) (1-r), g z)| ≤
      B * ((d:ℝ)*r) * unitVolume (Space d) := by
  have hi : ball (0:Space d) (1-r) ⊆ ball v 1 := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz
    rw [mem_ball]
    linarith [dist_le_norm_add_norm z v]
  rw [← setIntegral_sdiff measurableSet_ball (ball_int hg ..) hi,← Real.norm_eq_abs]
  have hv' : volume (ball v 1) < ∞ := measure_ball_lt_top
  refine (norm_setIntegral_le_of_norm_le_const
    ((measure_mono sdiff_subset).trans_lt hv') (fun z _ => by rw [Real.norm_eq_abs]; exact hb z)).trans ?_
  rw [measureReal_sdiff hi measurableSet_ball hv'.ne,ball_real _ _ one_pos,
    ball_real _ _ (by linarith : 0 < 1-r),one_pow,one_mul,finrank_euclideanSpace_fin]
  rw [mul_assoc B,← one_sub_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
    (unitVolume_pos _).le) ((abs_nonneg _).trans (hb 0))
  rw [sub_eq_add_neg 1 r]
  linarith [one_add_mul_le_pow (by linarith : -2 ≤ -r) d]

theorem noise_shift (g : Space d → ℝ) (hg : Continuous g) {B : ℝ} (hb : ∀ z, |g z| ≤ B)
    (v : Space d) :
    |(∫ z, g z ∂noise d) - (∫ z, g (z+v) ∂noise d)| ≤
      2 * (d+1:ℝ) * ‖v‖ * B := by
  have hB := (abs_nonneg _).trans (hb 0)
  by_cases hu : ‖v‖ < 1
  · have h₁ := remainder g hg hb hu (by simp : ‖(0:Space d)‖ ≤ ‖v‖)
    have h₂ := remainder g hg hb hu le_rfl
    have hc := unitVolume_pos (Space d)
    rw [noise_integral,noise_integral,shift_integral,← mul_sub,abs_mul,
      abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc]
    rw [abs_le] at h₁ h₂ ⊢
    have hp : 0 ≤ unitVolume (Space d) * ‖v‖ * B := by positivity
    constructor <;> linarith
  have h (f : Space d → ℝ) (hf : ∀ z, |f z| ≤ B) : |∫ z, f z ∂noise d| ≤ B := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := noise d) (f := f) (C := B) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hf z)
  refine (abs_sub ..).trans ((add_le_add (h g hb) (h _ (fun z => hb (z+v)))).trans ?_)
  rw [← two_mul,← one_mul (2*B)]
  rw [show 2 * ((d:ℝ)+1) * ‖v‖ * B = ((d:ℝ)+1) * ‖v‖ * (2*B) by ring]
  exact mul_le_mul_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le (by simp) (le_of_not_gt hu)) (by positivity)

end TruthMines.SlicingSharpness
