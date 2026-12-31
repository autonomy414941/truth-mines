module

public import TruthMines.Results.PhaseOverlap.Overlap
import TruthMines.Core.Probability.GaussianProjection

/-!
# Gaussian linear projections

For two distinct points the small-ball constant is the reciprocal of
their distance times the value of the standard normal density at zero.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def linear (p : E × E) := ⟪p.2, p.1⟫

def normalHeight : ℝ≥0∞ := (ENNReal.ofReal (√(2 * π)))⁻¹

def kernel (p : E × E) := normalHeight / ENNReal.ofReal (dist p.1 p.2)

lemma height_pos : 0 < normalHeight :=
  ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top

lemma height_ne_top : normalHeight ≠ ∞ :=
  ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'

private lemma normal_bound {a : ℝ} (ha : 0 < a) (x : ℝ) :
    gaussianPDF 0 (a ^ 2).toNNReal x ≤ normalHeight / ENNReal.ofReal a := by
  rw [gaussianPDF, gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg a)]
  have he : exp (-(x - 0) ^ 2 / (2 * a ^ 2)) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) he)).trans ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le, mul_inv,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_inv_of_pos ha, normalHeight, div_eq_mul_inv]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma linear_measurable : Measurable (linear (E := E)) := by unfold linear; fun_prop

theorem linear_transverse (p : E × E) :
    Transverse (stdGaussian E) (gap linear linear p) (kernel p) := by
  intro s hs
  by_cases h : p.1 = p.2
  · rw [kernel, h, dist_self, ENNReal.ofReal_zero, div_eq_mul_inv,
      ENNReal.inv_zero, ENNReal.mul_top height_pos.ne',
      ENNReal.top_mul (width_pos hs).ne']
    exact le_top
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hn := (Real.toNNReal_pos.mpr (sq_pos_of_pos hp)).ne'
  have he : {g | gap linear linear p g < s} =
      (fun g => ⟪p.1 - p.2, g⟫) ⁻¹' ball 0 s := by
    ext g
    simp only [gap, linear, mem_ofPred_eq, mem_preimage, mem_ball, dist_zero_right, inner_sub_left,
      Real.dist_eq, Real.norm_eq_abs]
  rw [he, ← Measure.map_apply (by fun_prop) measurableSet_ball,
    TruthMines.Core.Probability.GaussianProjection.map_inner, gaussianReal_apply _ hn, kernel, dist_eq_norm, width,
    ← Real.volume_ball 0 s, ← setLIntegral_const]
  exact lintegral_mono (normal_bound hp)

variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Shortfall-weighted cross energy controls the overlap under a standard
Gaussian linear observation. The kernel is infinite on the diagonal. -/
theorem linear_overlap (l r : Label E) (hf : energy μ ν l r kernel < ∞) :
    ∃ H : E × ℝ → ℝ≥0∞, Measurable H ∧
      (∫⁻ g, ∫⁻ t, H (g, t) ^ 2 ∂volume ∂stdGaussian E) ≤ energy μ ν l r kernel ∧
      ∀ᵐ g ∂stdGaussian E, μ.map (slice linear g) ⊓ ν.map (slice linear g) ≤
        charge μ ν l r (slice linear g) (slice linear g) +
          volume.withDensity (fun t => H (g, t)) :=
  overlap l r linear_measurable linear_measurable (ae_of_all _ linear_transverse) hf

end TruthMines.PhaseOverlap
