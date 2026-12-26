/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Linarith

/-! # Area comparison including endpoints and multiplicity

A measurable part of a chart carries an almost surjective hitting map onto
a target chart. No injectivity, invertibility at critical points or
convergence of the sets of retained angles is required.
-/

public section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
noncomputable section
namespace TruthMines.WeightedFront

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
  {s target domain : Set E} {f : E → E} {df : E → E →L[ℝ] E}

/-- With no assumption on multiplicity, the Jacobian pushforward still dominates
the original volume restricted to the covered target. -/
theorem dominates (hs : MeasurableSet s) (hf : Measurable f)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (df x) s x)
    (hcover : target ≤ᵐ[μ] f '' s) :
    μ.restrict target ≤
      Measure.map f ((μ.restrict s).withDensity fun x => ENNReal.ofReal |(df x).det|) := by
  refine le_trans (restrict_mono_ae hcover) ?_
  apply Measure.le_iff.2
  intro a ha
  rw [restrict_apply ha, map_apply hf ha, withDensity_apply _ (hf ha),
    restrict_restrict (hf ha), ← image_preimage_inter]
  exact addHaar_image_le_lintegral_abs_det_fderiv μ ((hf ha).inter hs)
    fun x hx => (hd x hx.2).mono inter_subset_right

/-- The weighted area inequality. The target density can be arbitrary measurable
and nonnegative, including a nonconstant horizon density. -/
theorem weighted_area (hs : MeasurableSet s) (hf : Measurable f)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (df x) s x)
    (hcover : target ≤ᵐ[μ] f '' s) {g : E → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y in target, g y ∂μ) ≤
      ∫⁻ x in s, ENNReal.ofReal |(df x).det| * g (f x) ∂μ := by
  refine le_trans (lintegral_mono' (dominates hs hf hd hcover) le_rfl) ?_
  rw [lintegral_map hg hf, lintegral_withDensity_eq_lintegral_mul₀ (g := fun x => g (f x))
    (aemeasurable_ofReal_abs_det_fderivWithin μ hs hd) (hg.comp hf).aemeasurable]
  exact le_rfl

/-- The local loss need not vanish off the angular set whose rays have a hit on
the past boundary. Excluded rays can be charged their entire initial density. -/
theorem loss_bound (hs : MeasurableSet s) (hsub : s ⊆ domain) (hf : Measurable f)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (df x) s x)
    (hcover : target ≤ᵐ[μ] f '' s)
    {g v loss : E → ℝ} (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hgt : IntegrableOn g target μ)
    (hv : IntegrableOn v domain μ) (hL : IntegrableOn loss domain μ)
    (hdom : ∀ x ∈ domain, loss x ≤ v x) (hm : MeasurableSet domain)
    {c : ℝ} (hc : 0 ≤ c)
    (hdet : ∀ x ∈ s, |(df x).det| * g (f x) ≤ c * (v x - loss x)) :
    (∫ y in target, g y ∂μ) ≤
      c * ((∫ x in domain, v x ∂μ) - ∫ x in domain, loss x ∂μ) := by
  have hvL : Integrable (fun x => c * (v x - loss x)) (μ.restrict domain) :=
    (hv.sub hL).const_mul c
  have hnn : 0 ≤ᵐ[μ.restrict domain] fun x => c * (v x - loss x) := by
    filter_upwards [ae_restrict_mem hm] with x hx
    exact mul_nonneg hc (sub_nonneg.mpr (hdom x hx))
  have hz : 0 ≤ᵐ[μ.restrict target] g := Eventually.of_forall hg0
  rw [← integral_sub hv hL, ← integral_const_mul]
  refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hgt hz, ofReal_integral_eq_lintegral_ofReal hvL hnn]
  refine le_trans (weighted_area hs hf hd hcover (ENNReal.measurable_ofReal.comp hg)) ?_
  refine le_trans ?_ (lintegral_mono_set hsub)
  apply setLIntegral_mono' hs
  intro x hx
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hdet x hx)


/-- As the two areas tend to the same value, any fixed pre-focal patch with
locally uniformly converging screen losses has zero limiting loss.  The retained
sets, hitting maps, and their derivatives can be chosen again for each index. -/
theorem no_loss_of_cover
    {P : Set E} (hm : MeasurableSet domain) (hop : IsOpen P) (hsub : P ⊆ domain)
    {A : ℝ} {c : ℕ → ℝ} {g v L : ℕ → E → ℝ} {l : E → ℝ}
    (hgt : ∀ n, IntegrableOn (g n) target μ)
    (hg : ∀ n, Measurable (g n)) (hg0 : ∀ n x, 0 ≤ g n x)
    (hv : ∀ n, IntegrableOn (v n) domain μ)
    (hL : ∀ n, IntegrableOn (L n) domain μ)
    (hL0 : ∀ n x, x ∈ domain → 0 ≤ L n x)
    (hdom : ∀ n x, x ∈ domain → L n x ≤ v n x)
    (hc : ∀ n, 0 ≤ c n)
    (hc1 : Tendsto c atTop (𝓝 1))
    (hA : Tendsto (fun n => ∫ x in domain, v n x ∂μ) atTop (𝓝 A))
    (ha : Tendsto (fun n => ∫ y in target, g n y ∂μ) atTop (𝓝 A))
    (hlim : TendstoLocallyUniformlyOn L l atTop P)
    (hl : ContinuousOn l P)
    (hcover : ∀ n, ∃ (s : Set E) (f : E → E) (df : E → E →L[ℝ] E),
      MeasurableSet s ∧ s ⊆ domain ∧ Measurable f ∧
      (∀ x ∈ s, HasFDerivWithinAt f (df x) s x) ∧
      target ≤ᵐ[μ] f '' s ∧
      (∀ x ∈ s, |(df x).det| * g n (f x) ≤ c n * (v n x - L n x)))
    {p : E} (hp : p ∈ P) : l p = 0 := by
  have hn : 0 ≤ l p :=
    ge_of_tendsto (hlim.tendsto_at hp) (Eventually.of_forall fun n => hL0 n p (hsub hp))
  by_contra hne
  have hpos : 0 < l p := hn.lt_of_ne (Ne.symm hne)
  obtain ⟨t, ht, he⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hlim (l p / 4)
    (by linarith) p hp
  rw [nhdsWithin_eq_nhds.2 (hop.mem_nhds hp)] at ht
  have hnear : ∀ᶠ y in 𝓝 p, y ∈ P ∧ y ∈ t ∧ l p / 2 < l y :=
    (hop.eventually_mem hp).and (Filter.Eventually.and ht
      (((hl p hp).continuousAt (hop.mem_nhds hp)).eventually
        (lt_mem_nhds (by linarith : l p / 2 < l p))))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let B := Metric.ball p r
  have hB : B ⊆ domain := fun _ h => hsub (hball h).1
  have hfin : μ B ≠ ∞ := measure_ball_lt_top.ne
  have hmass : 0 < μ.real B := ENNReal.toReal_pos (Metric.measure_ball_pos μ p hr).ne' hfin
  let δ := l p / 4 * μ.real B
  have hδ : 0 < δ := mul_pos (by linarith) hmass
  have hsmall : ∀ᶠ n in atTop,
      (∫ y in target, g n y ∂μ) ≤ c n * ((∫ x in domain, v n x ∂μ) - δ) := by
    filter_upwards [he] with n hn'
    obtain ⟨s, f, df, hs, hsD, hf, hd, hC, hJ⟩ := hcover n
    have hLB : ∀ x ∈ B, l p / 4 ≤ L n x := by
      intro x hx
      have h₁ := (hball hx).2.2
      have h₂ := hn' x (hball hx).2.1
      rw [Real.dist_eq, abs_lt] at h₂
      linarith
    have hbound : δ ≤ ∫ x in domain, L n x ∂μ := by
      have hnn : 0 ≤ᵐ[μ.restrict domain] L n := by
        filter_upwards [ae_restrict_mem hm] with x hx using hL0 n x hx
      exact (setIntegral_ge_of_const_le_real measurableSet_ball hfin hLB
        ((hL n).mono_set hB)).trans
          (setIntegral_mono_set (hL n) hnn (Eventually.of_forall fun _ hx => hB hx))
    exact (loss_bound hs hsD hf hd hC (hg n) (hg0 n) (hgt n) (hv n) (hL n)
      (hdom n) hm (hc n) hJ).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hbound _) (hc n))
  have hex := le_of_tendsto_of_tendsto ha (hc1.mul (hA.sub (tendsto_const_nhds (x := δ)))) hsmall
  linarith

end TruthMines.WeightedFront
end
end

