import TruthMines.BoussinesqPlaneBlowup.EnergyStability

/-!
# Exponential growth from localized rates with an annular error

If the localized integrals of a density grow at rate `K`, up to an error that involves only the
mass on one annulus, then the full integral grows at rate `K`. The proof averages over dyadic radii.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace TruthMines.BoussinesqPlaneBlowup

/-- Localized growth rates with an error `D (l + l⁻¹ m)`, where `m` is the mass on one annulus and
`l > 0` is arbitrary, give exponential growth of the full integral. -/
theorem labelFlow_integral_le_exp {S K D M : ℝ} (hK : 0 < K) (hD : 0 ≤ D) {e : ℝ → Plane → ℝ}
    (he0 : ∀ t a, 0 ≤ e t a) (hcont : ContinuousOn (Function.uncurry e) (Icc 0 S ×ˢ univ))
    (hdiff : ContDiffOn ℝ 1 (Function.uncurry e) (Ioo 0 S ×ˢ univ))
    (hM : ∀ t ∈ Icc 0 S, Integrable (e t) ∧ ∫ a, e t a ≤ M)
    (hrate : ∀ t ∈ Ioo 0 S, ∀ R : ℝ, 0 < R → ∀ l : ℝ, 0 < l →
      ∫ a, cutoff R a * deriv (fun s => e s a) t ≤
        K * (∫ a, cutoff R a * e t a) + D * (l + l⁻¹ * ∫ a in annulus R, e t a))
    {t : ℝ} (ht : t ∈ Icc 0 S) : ∫ a, e t a ≤ Real.exp (K * t) * ∫ a, e 0 a := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, ht.1.trans ht.2⟩
  have hM0 : 0 ≤ M := (integral_nonneg (he0 0)).trans (hM 0 h0).2
  set F : ℕ → ℝ → ℝ := fun k s => ∫ a, cutoff ((2 : ℝ) ^ k) a * e s a with hF
  have h2k : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k => by positivity
  have hFc : ∀ k, ContinuousOn (F k) (Icc 0 S) := fun k =>
    continuousOn_integral_of_compact_support (hasCompactSupport_cutoff (h2k k))
      (((contDiff_cutoff _).continuous.comp continuous_snd).continuousOn.mul hcont)
      fun s a _ ha => by simp [image_eq_zero_of_notMem_tsupport ha]
  have hFd : ∀ k, ∀ s ∈ Ioo 0 S, HasDerivAt (F k)
      (∫ a, cutoff ((2 : ℝ) ^ k) a * deriv (fun s => e s a) s) s := fun k s hs =>
    (hasDerivAt_integral_mul (contDiff_cutoff _).continuous (hasCompactSupport_cutoff (h2k k))
      hdiff hs).2
  have hFle : ∀ k, ∀ s ∈ Icc 0 S, F k s ≤ ∫ a, e s a := fun k s hs => by
    refine integral_mono_of_nonneg (Eventually.of_forall fun a =>
      mul_nonneg (cutoff_nonneg _ a) (he0 s a)) (hM s hs).1 (Eventually.of_forall fun a => ?_)
    exact mul_le_of_le_one_left (he0 s a) (cutoff_le_one _ a)
  have hsum : ∀ l : ℝ, 0 < l → ∀ n : ℕ,
      (∑ k ∈ Finset.range n, F k t) ≤ Real.exp (K * t) * (n * ∫ a, e 0 a) +
        Real.exp (K * t) / K * (n * (D * l) + D * l⁻¹ * M) := by
    intro l hl n
    set ε := n * (D * l) + D * l⁻¹ * M with hε
    have hε0 : 0 ≤ ε := by positivity
    have hr : ∀ s ∈ Ioo 0 S,
        ∑ k ∈ Finset.range n, ∫ a, cutoff ((2 : ℝ) ^ k) a * deriv (fun s => e s a) s ≤
          K * (∑ k ∈ Finset.range n, F k s) + ε := by
      intro s hs
      have hsI := Ioo_subset_Icc_self hs
      have hann : ∑ k ∈ Finset.range n, ∫ a in annulus ((2 : ℝ) ^ k), e s a ≤ M :=
        (sum_setIntegral_annulus_le (hM s hsI).1 (he0 s) n).trans (hM s hsI).2
      calc _ ≤ ∑ k ∈ Finset.range n, (K * F k s +
              D * (l + l⁻¹ * ∫ a in annulus ((2 : ℝ) ^ k), e s a)) :=
            Finset.sum_le_sum fun k _ => hrate s hs _ (h2k k) l hl
        _ = K * (∑ k ∈ Finset.range n, F k s) + (n * (D * l) +
              D * l⁻¹ * ∑ k ∈ Finset.range n, ∫ a in annulus ((2 : ℝ) ^ k), e s a) := by
            simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
            ring_nf
        _ ≤ _ := by rw [hε]; gcongr
    have key := le_exp_of_hasDerivAt_le (S := fun s => ∑ k ∈ Finset.range n, F k s) hK
      (continuousOn_finsetSum _ fun k _ => hFc k)
      (fun s hs => HasDerivAt.fun_sum fun k _ => hFd k s hs) hr ht
    have hinit : ∑ k ∈ Finset.range n, F k 0 ≤ n * ∫ a, e 0 a := by
      calc _ ≤ ∑ _k ∈ Finset.range n, ∫ a, e 0 a := Finset.sum_le_sum fun k _ => hFle k 0 h0
        _ = _ := by simp
    have h3 : 0 ≤ ε / K := by positivity
    calc _ ≤ Real.exp (K * t) * ((∑ k ∈ Finset.range n, F k 0) + ε / K) := by linarith
      _ ≤ Real.exp (K * t) * (n * (∫ a, e 0 a) + ε / K) := by gcongr
      _ = _ := by ring
  have hlim : Tendsto (fun k => F k t) atTop (𝓝 (∫ a, e t a)) := by
    refine tendsto_integral_of_dominated_convergence (e t) (fun k =>
      ((contDiff_cutoff _).continuous.aestronglyMeasurable.mul (hM t ht).1.aestronglyMeasurable))
      (hM t ht).1 (fun k => Eventually.of_forall fun a => ?_) (Eventually.of_forall fun a => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (cutoff_nonneg _ a) (he0 t a))]
      exact mul_le_of_le_one_left (he0 t a) (cutoff_le_one _ a)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop ‖a‖]
        with k hk
      rw [cutoff_eq_one (h2k k) hk, one_mul]
  have hces := hlim.cesaro
  have hfix : ∀ l : ℝ, 0 < l → ∫ a, e t a ≤ Real.exp (K * t) * (∫ a, e 0 a) +
      Real.exp (K * t) / K * D * l := by
    intro l hl
    have hR : Tendsto (fun n : ℕ => Real.exp (K * t) * (∫ a, e 0 a) +
        Real.exp (K * t) / K * (D * l + (n : ℝ)⁻¹ * (D * l⁻¹ * M)))
        atTop (𝓝 (Real.exp (K * t) * (∫ a, e 0 a) +
          Real.exp (K * t) / K * (D * l + 0 * (D * l⁻¹ * M)))) :=
      ((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const _).const_add _).const_mul
        _).const_add _
    rw [zero_mul, add_zero, ← mul_assoc] at hR
    refine le_of_tendsto_of_tendsto hces hR ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine (mul_le_mul_of_nonneg_left (hsum l hl n) (inv_nonneg.mpr hn'.le)).trans_eq ?_
    field_simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set c := Real.exp (K * t) / K * D with hc
  have hc0 : 0 ≤ c := by positivity
  refine (hfix (ε / (c + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
  calc _ = c / (c + 1) * ε := by ring
    _ ≤ 1 * ε := by gcongr; rw [div_le_one (by positivity)]; linarith
    _ = ε := one_mul ε

end TruthMines.BoussinesqPlaneBlowup
