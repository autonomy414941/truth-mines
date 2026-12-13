import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Fourier.Inversion

/-!
# A boundary value lemma for smoothed translates

The estimates on primes in the counting argument are needed for every large height.
To get them we use the zeta function on the line of real part one. If the Fourier
transforms of a damped bounded function extend continuously to zero damping, its
averages against any integrable band-limited kernel vanish at infinity.
-/

open Filter MeasureTheory Set
open scoped FourierTransform Topology Real

noncomputable section

namespace AbcSpectrum

private lemma translate_pairing {b g : ℝ → ℂ} (hb : Integrable b) (hg : Integrable g) (x : ℝ) :
    (∫ t, 𝓕 b t * g (t + x)) = 𝓕 (fun y => b y * 𝓕 g y) (-x) := by
  have he : (innerₗ ℝ).flip = innerₗ ℝ := by
    exact LinearMap.ext fun a => LinearMap.ext fun b => real_inner_comm a b
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hb (hg.comp_add_right x)
  rw [he] at h
  change (∫ t, 𝓕 b t * g (t + x)) = ∫ y, b y * 𝓕 (g ∘ fun t => t + x) y at h
  have ht : 𝓕 (g ∘ fun t => t + x) = fun y => 𝐞 (x * y) • 𝓕 g y :=
    by simpa only [show ∀ y, (innerₗ ℝ) x y = x * y from Real.inner_apply x] using!
      VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ ℝ) g x
  rw [h, ht, Real.fourier_real_eq]
  simp only [Circle.smul_def, smul_eq_mul, mul_neg, neg_neg, mul_comm x]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

/-- Only compact strips of the Fourier transform need to be controlled. -/
theorem smoothed_translate {G : ℝ → ℝ → ℂ} {F : ℝ × ℝ → ℂ}
    {M : ℝ} (hint : ∀ σ, 0 < σ → Integrable (G σ))
    (hM : ∀ σ, 0 < σ → ∀ t, ‖G σ t‖ ≤ M)
    (ht : ∀ t, Tendsto (fun σ => G σ t) (𝓝[>] 0) (𝓝 (G 0 t)))
    (hF : ContinuousOn F (Ici 0 ×ˢ univ))
    (heq : ∀ σ, 0 < σ → ∀ y, 𝓕 (G σ) y = F (σ,y))
    {b : ℝ → ℂ} (hc : Continuous b) (hs : HasCompactSupport b)
    (hb : Integrable (𝓕 b)) :
    Tendsto (fun x => ∫ t, 𝓕 b t * G 0 (t+x)) atTop (𝓝 0) := by
  have hi : Integrable b := hc.integrable_of_hasCompactSupport hs
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod hs.isCompact).exists_bound_of_continuousOn
    (hF.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
  have hp : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
  suffices (fun x => ∫ t, 𝓕 b t * G 0 (t+x)) =
      fun x => 𝓕 (fun y => b y * F (0,y)) (-x) by
    rw [this]
    exact ((Real.zero_at_infty_fourier _).mono_left atBot_le_cocompact).comp
      tendsto_neg_atTop_atBot
  ext1 x
  have h₁ : Tendsto (fun σ => ∫ t, 𝓕 b t * G σ (t+x)) (𝓝[>] 0)
      (𝓝 (∫ t, 𝓕 b t * G 0 (t+x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖𝓕 b t‖ * M)
      (hp.mono fun σ hσ => hb.1.mul ((hint σ hσ).comp_add_right x).1)
      (hp.mono fun σ hσ => ae_of_all _ fun t => ?_) (hb.norm.mul_const M)
      (ae_of_all _ fun t => tendsto_const_nhds.mul (ht (t+x)))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM σ hσ _) (norm_nonneg _)
  have h₂ : Tendsto (fun σ => ∫ t, 𝓕 b t * G σ (t+x)) (𝓝[>] 0)
      (𝓝 (𝓕 (fun y => b y * F (0,y)) (-x))) := by
    refine Tendsto.congr' (f₁ := fun σ => 𝓕 (fun y => b y * F (σ,y)) (-x)) ?_ ?_
    · filter_upwards [hp] with σ hσ
      simp only [translate_pairing hi (hint σ hσ), heq σ hσ]
    simp only [Real.fourier_real_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖b y‖ * C) ?_ ?_
      (hi.norm.mul_const C) (ae_of_all _ fun y => ?_)
    · filter_upwards [hp] with σ hσ
      have h : Continuous (fun y => F (σ,y)) := hF.comp_continuous
        (show Continuous (fun y => (σ,y)) by fun_prop) (fun _ => ⟨hσ.le, mem_univ _⟩)
      exact (show Continuous (fun y => 𝐞 (-(y * -x)) • (b y * F (σ,y))) by
        simp only [Circle.smul_def, smul_eq_mul]
        exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (show Continuous (fun y => -(y * -x)) by fun_prop))).mul (hc.mul h)).aestronglyMeasurable
    · filter_upwards [hp, (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
        with σ hσ hσ'
      exact ae_of_all _ fun y => by
        simp only [Circle.norm_smul, norm_mul]
        by_cases hy : y ∈ tsupport b
        · exact mul_le_mul_of_nonneg_left (hC (σ,y) ⟨⟨hσ.le,hσ'⟩,hy⟩) (norm_nonneg _)
        · simp [image_eq_zero_of_notMem_tsupport hy]
    · have hlim : Tendsto (fun σ : ℝ => (σ,y)) (𝓝[>] 0) (𝓝[Ici 0 ×ˢ univ] (0,y)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds,
          hp.mono fun _ h => ⟨h.le, mem_univ _⟩⟩
      exact tendsto_const_nhds.smul (tendsto_const_nhds.mul
        ((hF (0,y) ⟨mem_Ici.mpr le_rfl,mem_univ _⟩).tendsto.comp hlim))
  exact tendsto_nhds_unique h₁ h₂

end AbcSpectrum
