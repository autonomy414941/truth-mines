import TruthMines.AbcSpectrum.Boundary
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A positive averaging kernel and its dilations

Squaring the Fourier transform of an even real bump gives an integrable
nonnegative kernel. The bump convolved with itself still has compact support.
-/

open Filter MeasureTheory Set
open scoped FourierTransform Convolution Topology Real SchwartzMap ComplexConjugate

noncomputable section

namespace AbcSpectrum

/-- A nonzero nonnegative integrable kernel with compactly supported spectrum. -/
theorem exists_kernel :
    ∃ (K : ℝ → ℝ) (b : ℝ → ℂ), Integrable K ∧ (∀ t, 0 ≤ K t) ∧ 0 < (∫ t, K t) ∧
      Continuous b ∧ HasCompactSupport b ∧ ∀ t, 𝓕 b t = K t := by
  let c : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hs : HasCompactSupport (fun y => (c y : ℂ)) :=
    c.hasCompactSupport.comp_left Complex.ofReal_zero
  let f : 𝓢(ℝ,ℂ) := hs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp c.contDiff)
  have he (y : ℝ) : f y = (c y : ℂ) := rfl
  have hh : HasCompactSupport (⇑f) := hs
  have hi : Integrable f := f.integrable
  refine ⟨fun t => ‖𝓕 f t‖^2, (⇑f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] ⇑f),
    ((𝓕 f).memLp _).integrable_norm_pow (p := 2) (by decide), fun t => sq_nonneg _, ?_,
    hh.continuous_convolution_right _ hi.locallyIntegrable f.continuous,
    hh.convolution _ hh, fun t => ?_⟩
  · rw [SchwartzMap.integral_norm_sq_fourier]
    refine integral_pos_of_integrable_nonneg_nonzero (f.continuous.norm.pow 2)
      ((f.memLp _).integrable_norm_pow (p := 2) (by decide)) (fun _ => sq_nonneg _) (x := 0) ?_
    have h : c 0 = 1 := c.one_of_mem_closedBall (Metric.mem_closedBall_self c.rIn_pos.le)
    simp [he,h]
  · have hreal : conj (𝓕 (⇑f) t) = 𝓕 (⇑f) t := by
      rw [Real.fourier_real_eq, ← integral_conj]
      conv_rhs => rw [← integral_neg_eq_self]
      simp only [Circle.smul_def, smul_eq_mul, map_mul, ← Circle.coe_inv_eq_conj,
        ← AddChar.map_neg_eq_inv, neg_neg, neg_mul, he, c.neg, Complex.conj_ofReal]
    rw [Real.fourier_mul_convolution_eq hi hi, SchwartzMap.fourier_coe]
    calc
      _ = 𝓕 (⇑f) t * conj (𝓕 (⇑f) t) := by rw [hreal]
      _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma fourier_scale (b : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    𝓕 (fun y => b (y/a)) t = (a : ℂ) * 𝓕 b (a*t) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← Complex.real_smul]
  have h := Measure.integral_comp_div (fun y => 𝐞 (-(y * (a*t))) • b y) a
  rw [abs_of_pos ha] at h
  rw [← h]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by simp only [← mul_assoc, div_mul_cancel₀ _ ha.ne']

/-- Dilations give arbitrarily concentrated averages. -/
theorem exists_averages {g : ℝ → ℝ}
    (h : ∀ b : ℝ → ℂ, Continuous b → HasCompactSupport b → Integrable (𝓕 b) →
      Tendsto (fun x => ∫ t, 𝓕 b t * (g (t+x) : ℂ)) atTop (𝓝 0)) :
    ∃ K : ℝ → ℝ, Integrable K ∧ (∀ t, 0 ≤ K t) ∧ 0 < (∫ t, K t) ∧
      ∀ a : ℝ, 0 < a → Tendsto (fun x => ∫ t, K t * g (t/a+x)) atTop (𝓝 0) := by
  obtain ⟨K,b,hK,hp,hm,hc,hs,hb⟩ := exists_kernel
  refine ⟨K,hK,hp,hm,fun a ha => ?_⟩
  have hs' : HasCompactSupport (fun y => b (y/a)) := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using hs.comp_smul (inv_ne_zero ha.ne')
  have hi : Integrable (𝓕 (fun y => b (y/a))) := by
    simp_rw [show 𝓕 (fun y => b (y/a)) = fun t => (a : ℂ) * (K (a*t) : ℂ)
      from funext fun _ => (fourier_scale b ha _).trans (by rw [hb])]
    exact (((integrable_comp_mul_left_iff K ha.ne').mpr hK).ofReal).const_mul _
  have he (x : ℝ) :
      (∫ t, 𝓕 (fun y => b (y/a)) t * (g (t+x) : ℂ)) =
        ((∫ t, K t * g (t/a+x)) : ℝ) := by
    simp_rw [fourier_scale _ ha, hb, ← Complex.ofReal_mul, integral_complex_ofReal, mul_assoc]
    rw [integral_const_mul]
    have heq := Measure.integral_comp_div (fun t => K (a*t) * g (t+x)) a
    simp only [abs_of_pos ha, smul_eq_mul, mul_div_cancel₀ _ ha.ne'] at heq
    rw [heq]
  have hlim := h (fun y => b (y/a)) (hc.comp (continuous_id.div_const a)) hs' hi
  simp_rw [he] at hlim
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp hlim

end AbcSpectrum
