import TruthMines.AbcSpectrum.Kernel

/-!
# Removing the smoothing

A large value of a nondecreasing function divided by the exponential forces a
whole interval of large values to its right. Likewise a small value persists
to its left. Either would be detected by the positive kernels.
-/

open Filter MeasureTheory Set Real
open scoped FourierTransform Topology

noncomputable section

namespace AbcSpectrum

private lemma eventually_small {K g : ℝ → ℝ} {M ε r l : ℝ}
    (hi : Integrable K) (hn : ∀ t, 0 ≤ K t) (hp : 0 < (∫ t, K t))
    (hm : Measurable g) (hM : ∀ t, |g t| ≤ M)
    (hl : ∀ a : ℝ, 0 < a → Tendsto (fun x => ∫ t, K t * g (t/a+x)) atTop (𝓝 0))
    (he : 0 < ε) (hr : 0 < r)
    (h : ∀ᶠ x in atTop, ε ≤ g x → ∀ u, |u| ≤ r → ε/2 ≤ g (u+(x+l))) :
    ∀ᶠ x in atTop, g x < ε := by
  let w (a t : ℝ) : ℝ := if |t/a| ≤ r then ε/2 else -M
  have hM₀ := (abs_nonneg _).trans (hM 0)
  have hw (a : ℝ) : Measurable (w a) := by
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const
  have hw' (a t : ℝ) : ‖w a t‖ ≤ M + ε/2 := by
    simp only [w, Real.norm_eq_abs]
    split <;> simp only [abs_neg, abs_of_nonneg hM₀, abs_of_pos (half_pos he)] <;> linarith
  have hlim : Tendsto (fun a => ∫ t, K t * w a t) atTop (𝓝 (∫ t, K t * (ε/2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖K t‖ * (M+ε/2))
      (Eventually.of_forall fun a => hi.1.mul (hw a).aestronglyMeasurable)
      (Eventually.of_forall fun a => ae_of_all _ fun t => ?_)
      (hi.norm.mul_const _) (ae_of_all _ fun t => ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hw' a t) (norm_nonneg _)
    · apply tendsto_const_nhds.mul
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [((tendsto_const_nhds (x := t)).div_atTop tendsto_id).abs.eventually
        (eventually_le_nhds (by simpa using hr : |(0 : ℝ)| < r))] with a ha
      exact (ite_eq_left ha).symm
  have hpos : 0 < (∫ t, K t * (ε/2)) := by
    rw [integral_mul_const]
    exact mul_pos hp (half_pos he)
  obtain ⟨a,ha,ha'⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually (eventually_gt_nhds hpos))).exists
  have hx := (hl a ha).comp (tendsto_atTop_add_const_right atTop l tendsto_id)
  filter_upwards [h,hx.eventually (eventually_lt_nhds ha')] with x hx hx'
  by_contra! hbad
  apply hx'.not_ge
  have hwI : Integrable (fun t => K t * w a t) :=
    hi.mul_bdd (hw a).aestronglyMeasurable (ae_of_all _ (hw' a))
  have hgI : Integrable (fun t => K t * g (t/a+(x+l))) :=
    hi.mul_bdd (hm.comp (show Measurable (fun t => t/a+(x+l)) by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hM (t/a+(x+l)))
  apply integral_mono hwI hgI
  intro t
  apply mul_le_mul_of_nonneg_left _ (hn t)
  dsimp only [w]
  split
  · exact hx hbad _ ‹_›
  · exact (abs_le.mp (hM _)).1

/-- One-sided monotonicity turns the vanishing of smoothed averages into a limit. -/
theorem tendsto_of_averages {g f : ℝ → ℝ} {M : ℝ}
    (hm : Measurable g) (hM : ∀ t, |g t| ≤ M)
    (hf : Monotone f) (hg : ∀ t, 0 < t → g t = f t / exp t - 1)
    (h : ∀ b : ℝ → ℂ, Continuous b → HasCompactSupport b → Integrable (𝓕 b) →
      Tendsto (fun x => ∫ t, 𝓕 b t * (g (t+x) : ℂ)) atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 0) := by
  obtain ⟨K,hi,hn,hp,hl⟩ := exists_averages h
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  let ε := min δ 1
  have he : 0 < ε := lt_min hδ zero_lt_one
  have hr₁ : ∀ᶠ r : ℝ in 𝓝 0, (1+ε/2)*exp (2*r) < 1+ε := by
    exact ((show Continuous (fun r : ℝ => (1+ε/2)*exp (2*r)) by fun_prop).tendsto 0).eventually
      (eventually_lt_nhds (by simp; linarith))
  have hr₂ : ∀ᶠ r : ℝ in 𝓝 0, (1-ε)*exp (2*r) < 1-ε/2 := by
    exact ((show Continuous (fun r : ℝ => (1-ε)*exp (2*r)) by fun_prop).tendsto 0).eventually
      (eventually_lt_nhds (by simp; linarith))
  obtain ⟨r, hr, h₁, h₂⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    ((hr₁.and hr₂).filter_mono nhdsWithin_le_nhds)).exists
  have hplus : ∀ᶠ x in atTop, g x < ε := by
    apply eventually_small (l := r) hi hn hp hm hM hl he hr
    filter_upwards [eventually_gt_atTop 0] with x hx hbad u hu
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
    rw [hg x hx, le_sub_iff_add_le, le_div_iff₀ (exp_pos x)] at hbad
    rw [hg _ (by linarith), le_sub_iff_add_le, le_div_iff₀ (exp_pos _)]
    calc
      _ ≤ (ε/2+1)*exp (2*r+x) := by gcongr _ * exp ?_; linarith
      _ ≤ (ε+1)*exp x := by rw [exp_add, ← mul_assoc]; gcongr; linarith
      _ ≤ _ := hbad.trans (hf (by linarith))
  have hnlim (a : ℝ) (ha : 0 < a) :
      Tendsto (fun x => ∫ t, K t * -g (t/a+x)) atTop (𝓝 0) := by
    simpa only [mul_neg, integral_neg, neg_zero] using (hl a ha).neg
  have hminus : ∀ᶠ x in atTop, -g x < ε := by
    apply eventually_small (g := fun x => -g x) (l := -r) hi hn hp hm.neg
      (fun t => by simpa only [abs_neg] using hM t) hnlim he hr
    filter_upwards [eventually_gt_atTop (2*r)] with x hx hbad u hu
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
    rw [hg x (by linarith), neg_sub, le_sub_comm, div_le_iff₀ (exp_pos x)] at hbad
    rw [hg _ (by linarith), neg_sub, le_sub_comm, div_le_iff₀ (exp_pos _)]
    have he' : 0 ≤ 1 - ε := sub_nonneg.mpr (min_le_right _ _)
    calc
      _ ≤ (1-ε)*exp x := (hf (by linarith)).trans hbad
      _ ≤ (1-ε)*exp (2*r+(u+(x+-r))) := by gcongr _ * exp ?_; linarith
      _ ≤ _ := by rw [exp_add (2*r), ← mul_assoc]; exact mul_le_mul_of_nonneg_right h₂.le (exp_pos _).le
  filter_upwards [hplus,hminus] with x h₁ h₂
  rw [Real.dist_eq, sub_zero, abs_lt]
  have : ε ≤ δ := min_le_left _ _
  constructor <;> linarith

end AbcSpectrum
