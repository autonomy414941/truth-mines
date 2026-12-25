module

public import TruthMines.Results.Autoconvolution.Level

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

open Filter Topology

private lemma representative (hg : Density g) (hs : ∀ᵐ x, g (-x) = g x) :
    ∃ h : ℝ → ℝ, Measurable h ∧ Function.Even h ∧ (∀ x, 0 ≤ h x) ∧
      Within h 1 ∧ h =ᵐ[volume] g := by
  let a := hg.1.aestronglyMeasurable
  let b := a.mk g
  let h := (Icc (-1:ℝ) 1).indicator (fun t => max 0 (min (b t) (b (-t))))
  have mb : Measurable b := a.measurable_mk
  refine ⟨h, (measurable_const.max (mb.min (mb.comp measurable_neg))).indicator measurableSet_Icc,
    ?_, ?_, ?_, ?_⟩
  · intro t
    simp only [h, indicator, mem_Icc, ← abs_le, abs_neg, neg_neg, min_comm (b (-t))]
  · intro t
    exact indicator_nonneg (fun _ _ => le_max_left ..) t
  · intro x hx
    simp only [h, indicator, mem_Icc, ← abs_le, ite_eq_right hx.not_ge]
  · have hb : ∀ᵐ x, g (-x) = b (-x) := by
      simpa only [zero_sub] using (quasiMeasurePreserving_sub_left volume (0:ℝ)).ae a.ae_eq_mk
    filter_upwards [a.ae_eq_mk, hb, hs] with t ht hu hv
    change g t = b t at ht
    by_cases hlt : 1 < |t|
    · simp [h, ← abs_le, hlt.not_ge, hg.2.2.1 t hlt]
    simp only [h, indicator, mem_Icc, ← abs_le, ite_eq_left (le_of_not_gt hlt), ← ht, ← hu,
      hv, min_self, max_eq_right (hg.2.1 t)]

/-- A divergent fiber may have been assigned zero by the integral convention.
We compare only outside the null set of such fibers. -/
private lemma trim_le (hp : 0 < p) (hg : Density g) (hi : Integrable (fun x => selfConv g x ^ p))
    (hf : Good f) (hn : ∀ x, 0 ≤ f x) (hfg : f ≤ᵐ[volume] g) :
    energy p f ≤ energy p g := by
  have hc : ∀ᵐ x, Integrable (fun y => g y * g (x-y)) :=
    hg.1.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hg.1
  apply integral_mono_ae (hf.self.rp (conv_nonneg hn hn) hp).int hi
  filter_upwards [hc] with x hx
  refine Real.rpow_le_rpow (conv_nonneg hn hn _) (integral_mono_ae (hf.pair hf x) hx ?_) hp.le
  filter_upwards [hfg, (quasiMeasurePreserving_sub_left volume x).ae hfg] with t ht ht'
  exact mul_le_mul ht ht' (hn _) (hg.2.1 _)

private lemma energy_scale (hn : ∀ x, 0 ≤ f x) (a p : ℝ) :
    energy p (fun x => a * f x) = (a^2) ^ p * energy p f := by
  have eq : ∀ x, selfConv (fun t => a * f t) x = a^2 * selfConv f x := by
    intro x
    unfold selfConv conv
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (fun _ => by ring))
  unfold energy
  have hc : ∀ x, 0 ≤ selfConv f x := conv_nonneg hn hn
  simp_rw [eq, Real.mul_rpow (sq_nonneg _) (hc _),
    integral_const_mul]

lemma bounded_even {b : ℝ} (hp : 0 < p) (hg : Density g)
    (hs : ∀ᵐ x, g (-x) = g x) (hi : Integrable (fun x => selfConv g x ^ p))
    (he : energy p g < b) : ∃ f, Prob f 1 ∧ Function.Even f ∧ energy p f < b := by
  obtain ⟨h, hm, hv, hn, hr, ha⟩ := representative hg hs
  let u (n : ℕ) (x : ℝ) : ℝ := min (h x) n
  have un (n : ℕ) (x : ℝ) : 0 ≤ u n x := le_min (hn _) (Nat.cast_nonneg _)
  have ur (n : ℕ) : Within (u n) 1 := by
    intro x hx
    simp only [u, hr x hx, min_eq_left (Nat.cast_nonneg _)]
  have ug (n : ℕ) : Good (u n) :=
    ⟨hm.min measurable_const, ⟨n, Nat.cast_nonneg _, fun x =>
      (abs_of_nonneg (un n x)).le.trans (min_le_right ..)⟩, 1, ur n⟩
  have ua (n : ℕ) : u n ≤ᵐ[volume] g := by
    filter_upwards [ha] with x hx
    exact (min_le_left (h x) _).trans hx.le
  let m (n : ℕ) := ∫ x, u n x
  have mt : Tendsto m atTop (𝓝 1) := by
    rw [← hg.2.2.2]
    refine tendsto_integral_of_dominated_convergence g
      (fun n => (ug n).meas.aestronglyMeasurable) hg.1 (fun n => ?_) ?_
    · filter_upwards [ua n] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (un n x)]
      exact hx
    filter_upwards [ha] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (h x))]
      with n hle
    exact hx.symm.trans (min_eq_left hle).symm
  have et : Tendsto (fun n => ((m n)⁻¹ ^ 2) ^ p * energy p g) atTop (𝓝 (energy p g)) := by
    simpa using (((mt.inv₀ one_ne_zero).pow 2).rpow_const (p := p) (Or.inr hp.le)).mul_const
      (energy p g)
  obtain ⟨n, hmn, hen⟩ := ((mt.eventually (lt_mem_nhds zero_lt_one)).and
    (et.eventually (gt_mem_nhds he))).exists
  have hmp : 0 < m n := hmn
  refine ⟨fun x => (m n)⁻¹ * u n x, ⟨(ug n).scale _, fun x => mul_nonneg
    (inv_pos.mpr hmp).le (un _ _), ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    simp [(ur n) x hx]
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hmp.ne'
  · intro x
    simp only [u, hv x]
  · rw [energy_scale (un n)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (trim_le hp hg hi (ug n) (un n) (ua n))
      (Real.rpow_nonneg (sq_nonneg _) _)) hen

end TruthMines.Results.Autoconvolution
