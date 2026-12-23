import TruthMines.BoussinesqPlaneBlowup.LocalizedEnergy
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# `L²` stability of finite-energy Boussinesq solutions on the plane

An approximate solution stays close to a regular solution, up to its residual. The bound involves
the spatial gradients of the regular solution only.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ} {u v f : ℝ → Plane → Plane} {θ p φ q g : ℝ → Plane → ℝ}

/-- A linear differential inequality on the open interval, with continuity up to the ends. -/
theorem le_exp_of_hasDerivAt_le {S S' : ℝ → ℝ} {K ε : ℝ} (hK : 0 < K)
    (hS : ContinuousOn S (Icc 0 τ)) (hd : ∀ s ∈ Ioo 0 τ, HasDerivAt S (S' s) s)
    (hle : ∀ s ∈ Ioo 0 τ, S' s ≤ K * S s + ε) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    S t + ε / K ≤ Real.exp (K * t) * (S 0 + ε / K) := by
  set H : ℝ → ℝ := fun s => Real.exp (-(K * s)) * (S s + ε / K) with hH
  have hE : ∀ s, HasDerivAt (fun s => Real.exp (-(K * s))) (Real.exp (-(K * s)) * -K) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => -(K * s)) (-(K * 1)) s :=
      ((hasDerivAt_id' s).const_mul K).neg
    rw [mul_one] at h1
    exact h1.exp
  have hHd : ∀ s ∈ Ioo 0 τ, HasDerivAt H
      (Real.exp (-(K * s)) * -K * (S s + ε / K) + Real.exp (-(K * s)) * S' s) s := fun s hs =>
    (hE s).mul ((hd s hs).add_const _)
  have hanti : AntitoneOn H (Icc 0 τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ) ?_ ?_ ?_
    · exact (Continuous.continuousOn (by fun_prop)).mul (hS.add continuousOn_const)
    · rw [interior_Icc]; exact fun s hs => (hHd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro s hs
      rw [(hHd s hs).deriv]
      have h1 : Real.exp (-(K * s)) * -K * (S s + ε / K) + Real.exp (-(K * s)) * S' s =
          Real.exp (-(K * s)) * (S' s - (K * S s + ε)) := by field_simp; ring
      rw [h1]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hle s hs])
  have h2 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [hH, mul_zero, neg_zero, Real.exp_zero, one_mul] at h2
  calc S t + ε / K = Real.exp (K * t) * (Real.exp (-(K * t)) * (S t + ε / K)) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ _ := by gcongr

/-- **`L²` stability.** The energy of the difference of an approximate and a regular solution grows
at most exponentially, at a rate depending only on the gradients of the regular solution. -/
theorem energy_stability (h₁ : IsApproximateSolution τ u θ p f g)
    (h₂ : IsRegularSolution τ v φ q) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hres : ∀ t ∈ Ioo 0 τ, Integrable (residualDensity f g t) ∧ ∫ x, residualDensity f g t x ≤ ρ)
    {L : ℝ} (hL : 0 ≤ L) (hLv : ∀ t ∈ Ioo 0 τ, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ L)
    (hLφ : ∀ t ∈ Ioo 0 τ, ∀ x, ‖fderiv ℝ (φ t) x‖ ≤ L) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ∫ x, energyDensity u v θ φ t x ≤
      Real.exp ((2 + 3 * L) * t) * ((∫ x, energyDensity u v θ φ 0 x) + ρ) := by
  obtain ⟨U, hU⟩ := h₁.bound_u
  obtain ⟨M, hM0, hM⟩ := exists_energy_bound h₁ h₂
  obtain ⟨P, hP0, hP⟩ := exists_pressure_bound h₁ h₂
  obtain ⟨C₀, hC₀, hcut⟩ := exists_norm_fderiv_cutoff_le
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 h0 0)
  set K := 2 + 3 * L with hK
  have hKpos : 0 < K := by positivity
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  set e : ℝ → Plane → ℝ := energyDensity u v θ φ with he
  set F : ℕ → ℝ → ℝ := fun k s => ∫ x, cutoff ((2 : ℝ) ^ k) x * e s x with hF
  have h2k : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k => by positivity
  have hcont : ContinuousOn (Function.uncurry e) (Icc 0 τ ×ˢ univ) :=
    ((h₁.continuousOn_u.sub h₂.continuousOn_u).norm.pow 2).add
      ((h₁.continuousOn_θ.sub h₂.continuousOn_θ).pow 2)
  have hFc : ∀ k, ContinuousOn (F k) (Icc 0 τ) := fun k =>
    continuousOn_integral_of_compact_support (hasCompactSupport_cutoff (h2k k))
      (((contDiff_cutoff _).continuous.comp continuous_snd).continuousOn.mul hcont)
      fun s x _ hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  have hFd : ∀ k, ∀ s ∈ Ioo 0 τ, HasDerivAt (F k)
      (∫ x, cutoff ((2 : ℝ) ^ k) x * deriv (fun s => e s x) s) s := fun k s hs =>
    (hasDerivAt_integral_mul (contDiff_cutoff _).continuous (hasCompactSupport_cutoff (h2k k))
      (contDiffOn_energyDensity h₁ h₂) hs).2
  have hFle : ∀ k, ∀ s ∈ Icc 0 τ, F k s ≤ ∫ x, e s x := fun k s hs => by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
      mul_nonneg (cutoff_nonneg _ x) (energyDensity_nonneg s x)) (hM s hs).1
      (Eventually.of_forall fun x => ?_)
    exact mul_le_of_le_one_left (energyDensity_nonneg s x) (cutoff_le_one _ x)
  -- the averaged inequality at a fixed Young parameter
  have hsum : ∀ l : ℝ, 0 < l → ∀ n : ℕ,
      (∑ k ∈ Finset.range n, F k t) ≤ Real.exp (K * t) * (n * ∫ x, e 0 x) +
        Real.exp (K * t) / K * (n * (ρ + 128 * C₀ * P * l) + (2 * C₀ * l⁻¹ * M + 2 * C₀ * U * M)) := by
    intro l hl n
    set ε := n * (ρ + 128 * C₀ * P * l) + (2 * C₀ * l⁻¹ * M + 2 * C₀ * U * M) with hε
    have hε0 : 0 ≤ ε := by positivity
    have hrate : ∀ s ∈ Ioo 0 τ,
        ∑ k ∈ Finset.range n, ∫ x, cutoff ((2 : ℝ) ^ k) x * deriv (fun s => e s x) s ≤
          K * (∑ k ∈ Finset.range n, F k s) + ε := by
      intro s hs
      have hsI := Ioo_subset_Icc_self hs
      have hw : Integrable fun x => ‖u s x - v s x‖ ^ 2 :=
        (hM s hsI).1.mono' (((contDiff_slice h₁.contDiffOn_u hs).sub
          (contDiff_slice h₂.contDiffOn_u hs)).continuous.norm.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (by positivity)]; exact norm_sub_sq_le_energyDensity s x)
      have hwM : ∑ k ∈ Finset.range n, ∫ x in annulus ((2 : ℝ) ^ k), ‖u s x - v s x‖ ^ 2 ≤ M :=
        ((sum_setIntegral_annulus_le hw (fun x => by positivity) n).trans
          (integral_mono hw (hM s hsI).1 fun x => norm_sub_sq_le_energyDensity s x)).trans
          (hM s hsI).2
      have hgeo : ∑ k ∈ Finset.range n, C₀ * U / (2 : ℝ) ^ k * M ≤ 2 * C₀ * U * M := by
        calc _ = C₀ * U * M * ∑ k ∈ Finset.range n, (1 / (2 : ℝ)) ^ k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
              rw [one_div, inv_pow]; ring
          _ ≤ C₀ * U * M * 2 := by gcongr; exact sum_geometric_two_le n
          _ = _ := by ring
      calc _ ≤ ∑ k ∈ Finset.range n, (K * F k s + ρ + (2 * C₀ * (64 * l * P +
              l⁻¹ * ∫ x in annulus ((2 : ℝ) ^ k), ‖u s x - v s x‖ ^ 2) +
                C₀ * U / (2 : ℝ) ^ k * M)) :=
            Finset.sum_le_sum fun k _ => localized_rate_le h₁ h₂ hs hL (hLv s hs) (hLφ s hs)
              (hU s hsI) hC₀ hcut (h2k k) hl (hP s hs).1 (hP s hs).2 (hM s hsI).1 (hM s hsI).2
              (hres s hs).1 (hres s hs).2
        _ = K * (∑ k ∈ Finset.range n, F k s) + (n * (ρ + 128 * C₀ * P * l) +
              2 * C₀ * l⁻¹ * (∑ k ∈ Finset.range n,
                ∫ x in annulus ((2 : ℝ) ^ k), ‖u s x - v s x‖ ^ 2) +
              ∑ k ∈ Finset.range n, C₀ * U / (2 : ℝ) ^ k * M) := by
            simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
            ring_nf
        _ ≤ _ := by
            rw [hε]
            have : 2 * C₀ * l⁻¹ * (∑ k ∈ Finset.range n,
                ∫ x in annulus ((2 : ℝ) ^ k), ‖u s x - v s x‖ ^ 2) ≤ 2 * C₀ * l⁻¹ * M := by gcongr
            linarith
    have key := le_exp_of_hasDerivAt_le (S := fun s => ∑ k ∈ Finset.range n, F k s) hKpos
      (continuousOn_finsetSum _ fun k _ => hFc k)
      (fun s hs => HasDerivAt.fun_sum fun k _ => hFd k s hs) hrate ht
    have hinit : ∑ k ∈ Finset.range n, F k 0 ≤ n * ∫ x, e 0 x := by
      calc _ ≤ ∑ _k ∈ Finset.range n, ∫ x, e 0 x := Finset.sum_le_sum fun k _ => hFle k 0 h0
        _ = _ := by simp
    have h3 : 0 ≤ ε / K := by positivity
    calc _ ≤ Real.exp (K * t) * ((∑ k ∈ Finset.range n, F k 0) + ε / K) := by
          linarith
      _ ≤ Real.exp (K * t) * (n * (∫ x, e 0 x) + ε / K) := by gcongr
      _ = _ := by ring
  -- the localized energies converge to the full energy
  have hlim : Tendsto (fun k => F k t) atTop (𝓝 (∫ x, e t x)) := by
    refine tendsto_integral_of_dominated_convergence (e t) (fun k =>
      ((contDiff_cutoff _).continuous.mul
        (continuous_energyDensity h₁ h₂ ht)).aestronglyMeasurable) (hM t ht).1
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (cutoff_nonneg _ x) (energyDensity_nonneg t x))]
      exact mul_le_of_le_one_left (energyDensity_nonneg t x) (cutoff_le_one _ x)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop ‖x‖]
        with k hk
      rw [cutoff_eq_one (h2k k) hk, one_mul]
  have hces := hlim.cesaro
  have hfix : ∀ l : ℝ, 0 < l → ∫ x, e t x ≤ Real.exp (K * t) * (∫ x, e 0 x) +
      Real.exp (K * t) / K * (ρ + 128 * C₀ * P * l) := by
    intro l hl
    have hR : Tendsto (fun n : ℕ => Real.exp (K * t) * (∫ x, e 0 x) +
        Real.exp (K * t) / K * (ρ + 128 * C₀ * P * l + (n : ℝ)⁻¹ * (2 * C₀ * l⁻¹ * M + 2 * C₀ * U * M)))
        atTop (𝓝 (Real.exp (K * t) * (∫ x, e 0 x) +
          Real.exp (K * t) / K * (ρ + 128 * C₀ * P * l + 0 * (2 * C₀ * l⁻¹ * M + 2 * C₀ * U * M)))) :=
      ((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const _).const_add _).const_mul _).const_add _
    rw [zero_mul, add_zero] at hR
    refine le_of_tendsto_of_tendsto hces hR ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine (mul_le_mul_of_nonneg_left (hsum l hl n) (inv_nonneg.mpr hn'.le)).trans_eq ?_
    field_simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set c := Real.exp (K * t) / K * (128 * C₀ * P) with hc
  have hc0 : 0 ≤ c := by positivity
  refine (hfix (ε / (c + 1)) (by positivity)).trans ?_
  have h1 : Real.exp (K * t) / K * ρ ≤ Real.exp (K * t) * ρ := by
    gcongr; exact div_le_self (Real.exp_pos _).le hK1
  have h2 : Real.exp (K * t) / K * (128 * C₀ * P * (ε / (c + 1))) ≤ ε := by
    calc _ = c / (c + 1) * ε := by rw [hc]; ring
      _ ≤ 1 * ε := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = ε := one_mul ε
  rw [mul_add, mul_add]
  linarith

end TruthMines.BoussinesqPlaneBlowup
