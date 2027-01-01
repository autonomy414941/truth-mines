module

public import TruthMines.Results.PhaseOverlap.Pairs
public import TruthMines.Results.PhaseOverlap.PhaseDensity
import TruthMines.Core.Probability.GaussianProjection

/-!
# Sharpness in Gaussian coordinates

At a pair of different points the lower small-ball density is the
normal density at zero. At a repeated point it is infinite. This gives
a converse for arbitrary finite input measures, including atomic ones.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

private lemma normal_peak {a : ℝ} (ha : 0 < a) :
    gaussianPDF 0 (a ^ 2).toNNReal 0 = normalHeight / ENNReal.ofReal a := by
  rw [gaussianPDF, gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg a), sub_zero,
    zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, exp_zero, mul_one,
    Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le, mul_inv,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_inv_of_pos ha, normalHeight, div_eq_mul_inv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma linear_lower (p : E × E) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (ht : Tendsto s atTop (𝓝 0)) :
    kernel p ≤ liminf (fun n => stdGaussian E {g | gap linear linear p g < s n} /
      width (s n)) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => le_liminf_of_le (h := ?_)
  suffices ∀ᶠ n in atTop, c * width (s n) ≤ stdGaussian E {g | gap linear linear p g < s n} by
    exact this.mono fun n hn => (ENNReal.le_div_iff_mul_le
      (Or.inl (width_pos (hs n)).ne') (Or.inl (width_ne_top _))).mpr hn
  by_cases h : p.1 = p.2
  · have hw : Tendsto (fun n => width (s n)) atTop (𝓝 0) := by
      simpa only [mul_zero, ENNReal.ofReal_zero] using!
        (ENNReal.continuous_ofReal.tendsto _).comp (ht.const_mul (2 : ℝ))
    have hu := ENNReal.Tendsto.const_mul (a := c) hw (Or.inr (ne_top_of_lt hc))
    rw [mul_zero] at hu
    filter_upwards [hu.eventually_lt_const zero_lt_one] with n hn
    have he : {g | gap linear linear p g < s n} = univ := by
      ext g
      simp [gap, linear, h, hs n]
    rw [he, measure_univ]
    exact hn.le
  let a := ‖p.1 - p.2‖
  have hp : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hn := (Real.toNNReal_pos.mpr (sq_pos_of_pos hp)).ne'
  have hm : Continuous (gaussianPDF 0 (a ^ 2).toNNReal) := by
    apply ENNReal.continuous_ofReal.comp (f := gaussianPDFReal 0 (a ^ 2).toNNReal)
    unfold gaussianPDFReal
    fun_prop (disch := positivity)
  have hc' : c < gaussianPDF 0 (a ^ 2).toNNReal 0 := by
    rw [normal_peak hp]
    rwa [kernel, dist_eq_norm] at hc
  obtain ⟨δ, hδ, he⟩ := eventually_nhds_iff_ball.mp
    ((hm.tendsto _).eventually_const_lt hc')
  filter_upwards [ht.eventually_lt_const hδ] with n hδ'
  have he' : {g | gap linear linear p g < s n} =
      (fun g => ⟪p.1 - p.2, g⟫) ⁻¹' ball 0 (s n) := by
    ext g
    simp only [gap, linear, mem_ofPred_eq, mem_preimage, mem_ball, dist_zero_right, inner_sub_left,
      Real.dist_eq, Real.norm_eq_abs]
  rw [he', ← Measure.map_apply (by fun_prop) measurableSet_ball,
    TruthMines.Core.Probability.GaussianProjection.map_inner, gaussianReal_apply _ hn, width,
    ← Real.volume_ball 0 (s n), ← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun t ht' =>
    (he t (ball_subset_ball hδ'.le ht')).le)

variable {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]

local notation "G" => Measure.prod (stdGaussian E) (stdGaussian E)

theorem gaussian_lower {H : (E × E) × ℝ → ℝ≥0∞} (hm : Measurable H)
    (ha : ∀ᵐ p ∂G, μ.map (phase p.1 p.2) ≤ volume.withDensity (fun t => H (p,t))) :
    averageEnergy μ μ 0 0 ≤ ∫⁻ p, cost H p ∂G := by
  rw [lintegral_prod _ (measurable_cost hm).aemeasurable, averageEnergy]
  apply lintegral_mono_ae
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with h hh
  let P (p : E × (sphere (0 : E) 1)) := phase h p.1 p.2
  have hp : Measurable P := by unfold P phase; fun_prop
  let s (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have hk (p : sphere (0 : E) 1 × sphere (0 : E) 1) :
      gap P P p = gap linear linear (chart h p.1, chart h p.2) := by
    ext g
    simp only [gap, P, phase, linear, chart, real_inner_smul_left, div_eq_mul_inv, mul_comm]
  rw [energy_zero]
  refine pair_lower (H := fun z => H ((h,z.1),z.2)) hp
    (hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) hh hs ?_
  intro p
  rw [hk]
  exact linear_lower _ hs tendsto_one_div_add_atTop_nhds_zero_nat

end TruthMines.PhaseOverlap
