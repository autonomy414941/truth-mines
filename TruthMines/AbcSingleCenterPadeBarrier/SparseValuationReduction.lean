import TruthMines.AbcSingleCenterPadeBarrier.SparseShellPigeonhole
import TruthMines.AbcSingleCenterPadeBarrier.SparseArcThreshold

/-!
# Sub-Quadratic Log-Valuation Reduction for `NumberFieldAbcLogDenominatorQuestion`

Combines `exists_tracked_generator_decomposition`, `exists_sparse_shell_pigeonhole`, and
`sparse_pigeonhole_card_ge_arc_threshold` to deduce `NumberFieldAbcLogDenominatorQuestion` from
sub-quadratic log-valuation growth over every algebraic number field `K`.
-/

set_option autoImplicit false

namespace TruthMines.AbcSingleCenterPadeBarrier

open scoped Classical Finset BigOperators NumberField
open TruthMines.NumberFieldSubexponentialAbc

/-- Core pure `W / Real.log W` contradiction theorem at large radical `abcRadFloor K ≤ logarithmicRadical x`. -/
theorem logHeight₁_le_exp_pure_of_subquadratic_at_large_W {K : Type*} [Field K] [NumberField K]
    {κ : ℝ} (hκ : 0 < κ) {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hWK_le : abcRadFloor K ≤ logarithmicRadical x)
    (hval_sum :
      let W := logarithmicRadical x
      abcLogValuationSum hx0 hx1 ≤
        κ * (W ^ 2 / ((Real.log W) ^ 2 * Real.log (Real.log W)))) :
    let W : ℝ := logarithmicRadical x
    Height.logHeight₁ x ≤ Real.exp (sparseMainExpC K κ * (W / Real.log W)) := by
  intro W
  by_contra h_gt
  push Not at h_gt
  have hW_rad : logarithmicRadical x ≤ W := le_rfl
  obtain ⟨hW_pos, hW_ge16, _, _, hlogW_ge64, _, _, hΦ_ge64, hW_le_expΦ⟩ :=
    sparse_W_scale_bounds hWK_le
  obtain ⟨_, hHy_ge_half, hHy_le_two, hz0, hz1,
      hd_ge16384, hd_le_ratio, hHxd_lo, hHxd_hi, hfourth_d_ge, hHx_boost⟩ :=
    sparse_large_height_dyadic_bounds hx0 hx1 hWK_le hκ h_gt
  let d : ℕ := Nat.floor (Height.logHeight₁ x / (abcScaleC1 K * W))
  have hd_ge1 : 1 ≤ d := (by omega : 1 ≤ 16384).trans hd_ge16384
  -- Tracked generator decomposition
  obtain ⟨r_gen, g, e, A, S_unit, P_y, ψ, _, hA_pos, hg_ne, hz_prod, hg_vx,
      _, hsum_g_le, hsum_eg_le, _, hA_lower, hA_upper,
      hS_unit_card, hPy_sub, hcover, he_ψ⟩ :=
    exists_tracked_generator_decomposition hx0 hx1 hz1 hW_ge16 hW_rad
  -- Deduce exponential lower bound on A and 16 * W ≤ sqrt A
  have hA_exp :
      Real.exp ((4 * sparseStarC K + 16 * κ + 4 * (torsionCard K : ℝ)) * (W / Real.log W)) ≤
        (A : ℝ) := by
    have hM1 : (1 : ℝ) ≤ (fieldExponent K : ℝ) := Nat.one_le_cast.mpr (fieldExponent_pos K)
    have hCW_pos : 0 < genConstantW K := zero_lt_one.trans_le (one_le_genConstantW K)
    have hHx_nn : 0 ≤ Height.logHeight₁ x := Height.zero_le_logHeight₁ x
    have h1 : Height.logHeight₁ x / 2 ≤ (fieldExponent K : ℝ) * Height.logHeight₁ (abcInvolution x) := by
      calc
        Height.logHeight₁ x / 2 = 1 * (Height.logHeight₁ x / 2) := (one_mul _).symm
        _ ≤ (fieldExponent K : ℝ) * Height.logHeight₁ (abcInvolution x) :=
            mul_le_mul hM1 hHy_ge_half (div_nonneg hHx_nn (by norm_num)) (by positivity)
    have h2 : Height.logHeight₁ x ≤ (A : ℝ) * (2 * genConstantW K * W) := by
      have hm := h1.trans hA_lower
      linarith only [hm]
    exact le_of_mul_le_mul_right (hHx_boost.trans h2) (by positivity : 0 < 2 * genConstantW K * W)
  have hA_sqrt_big : 16 * W ≤ Real.sqrt (A : ℝ) := by
    have hΦ_ge1 : 1 ≤ W / Real.log W := by linarith only [hΦ_ge64]
    have hCs_ge17 : 17 ≤ sparseStarC K := by
      have hd : sparseStarC K = (genConstantW K + abcNetC K +
          (Module.finrank ℚ K : ℝ) * (2 * shellArchFactor K + 3000 * genConstantW K) +
          655360 * genConstantH K * abcScaleC1 K + 16 * genConstantW K + 32) + 10 := rfl
      have hCW := one_le_genConstantW K
      have hCH := one_le_genConstantH K
      have hB0 := shellArchFactor_ge_four K
      have hn : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr (finrank_rat_pos K)
      have hC1 : 4 ≤ abcScaleC1 K := by
        have hd1 : abcScaleC1 K = 4 * (Module.finrank ℚ K : ℝ) := rfl; linarith
      have hCn : 0 < abcNetC K := by
        have hd2 : abcNetC K = 2048 * genConstantH K * abcScaleC1 K +
            64 * abcScaleC1 K + 128 * genConstantW K + 128 * (Module.finrank ℚ K : ℝ) := rfl
        nlinarith
      nlinarith
    have h16W_sq : (16 * W) * (16 * W) ≤ (A : ℝ) := by
      have h16W : 16 * W ≤ Real.exp (2 * sparseStarC K * (W / Real.log W)) := by
        calc
          16 * W ≤ Real.exp 16 * Real.exp (W / Real.log W) :=
            mul_le_mul (self_le_exp 16) hW_le_expΦ hW_pos.le (Real.exp_pos _).le
          _ = Real.exp (16 + W / Real.log W) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (2 * sparseStarC K * (W / Real.log W)) := by
              apply Real.exp_le_exp.mpr
              nlinarith only [hCs_ge17, hΦ_ge64]
      calc
        (16 * W) * (16 * W)
          ≤ Real.exp (2 * sparseStarC K * (W / Real.log W)) *
              Real.exp (2 * sparseStarC K * (W / Real.log W)) :=
            mul_self_le_mul_self (by positivity) h16W
        _ = Real.exp (4 * sparseStarC K * (W / Real.log W)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((4 * sparseStarC K + 16 * κ + 4 * (torsionCard K : ℝ)) *
              (W / Real.log W)) := by
            apply Real.exp_le_exp.mpr
            have hw_nn : 0 ≤ (torsionCard K : ℝ) := Nat.cast_nonneg _
            have hΦ_pos : 0 < W / Real.log W := by linarith only [hΦ_ge64]
            have hextra : 0 ≤ (16 * κ + 4 * (torsionCard K : ℝ)) * (W / Real.log W) := by
              positivity
            linarith only [hextra]
        _ ≤ (A : ℝ) := hA_exp
    rw [← Real.sqrt_mul_self (by positivity : 0 ≤ 16 * W)]
    exact Real.sqrt_le_sqrt h16W_sq
  -- Restricted shift window J = Nat.sqrt A / (4 * m) and active coordinates S_act
  let m : ℕ := Nat.floor ((1 / 4) * Real.log W)
  have hm_ge16 : 16 ≤ m := Nat.le_floor (by linarith only [hlogW_ge64])
  have hm_ge2 : 2 ≤ m := by omega
  have hμ_ge1 : 1 ≤ m := by omega
  let J : ℕ := Nat.sqrt A / (4 * m)
  let S_act : Finset (Fin r_gen) :=
    Finset.univ.filter (fun ℓ : Fin r_gen => A ≤ 2 * m * J * (e ℓ).natAbs)
  have hm_pow_le : (m : ℝ) ^ S_act.card ≤ Real.exp (genConstantW K * (W / Real.log W)) :=
    active_generator_pow_le hx0 hx1 hWK_le hκ e S_unit hS_unit_card P_y hPy_sub
      ψ hcover he_ψ hA_exp hval_sum
  have h8m_le_nsqrt : 8 * m + 1 ≤ Nat.sqrt A := by
    rw [Nat.le_sqrt]
    have hm_le : (m : ℝ) ≤ (1 / 4) * Real.log W := Nat.floor_le (by linarith only [hlogW_ge64])
    have hm_le_W : (m : ℝ) ≤ W := by
      have hsq := log_le_sqrt_of_one_le (by linarith only [hW_ge16] : 1 ≤ W)
      have hsr : Real.sqrt W ≤ W := by
        have hm0 : 1 * Real.sqrt W ≤ Real.sqrt W * Real.sqrt W :=
          mul_le_mul_of_nonneg_right
            (by have := Real.sqrt_le_sqrt (by linarith only [hW_ge16] : (1 : ℝ) ≤ W); rwa [Real.sqrt_one] at this)
            (Real.sqrt_nonneg W)
        rwa [one_mul, Real.mul_self_sqrt hW_pos.le] at hm0
      linarith only [hm_le, hsq, hsr]
    have hr : ((8 * m + 1 : ℕ) : ℝ) ≤ Real.sqrt (A : ℝ) := by
      push_cast
      linarith only [hm_le_W, hW_ge16, hA_sqrt_big]
    have hsq := mul_self_le_mul_self (Nat.cast_nonneg _) hr
    rw [Real.mul_self_sqrt (Nat.cast_nonneg A)] at hsq
    exact_mod_cast hsq
  have hJ_ge1 : 1 ≤ J := by
    dsimp only [J]
    have h1 : 4 * m * 1 ≤ Nat.sqrt A := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [h1])
  have hJ_le_A4 : J ≤ A / 4 := by
    have h1 : 4 * J ≤ 4 * m * J := by nlinarith only [hμ_ge1]
    have h2 : 4 * m * J ≤ Nat.sqrt A := Nat.mul_div_le (Nat.sqrt A) (4 * m)
    have h3 : Nat.sqrt A ≤ A := Nat.sqrt_le_self A
    omega
  -- Proximity data at scale d
  obtain ⟨S_fin, e_fin, g_arch, hS_vx, _, hδ_bounds, hδ_log_eq,
      hv_prox_z, hg_nn, hw_active_z, hG_lo, hG_hi⟩ :=
    extract_proximity_data hx0 hx1 hW_rad hd_ge1
  let δ_fin : NumberField.FinitePlace K → ℝ :=
    fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
  let G_tot : ℝ :=
    (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w
  have hG_lo_X0 :
      abcScaleC1 K * W - (Module.finrank ℚ K : ℝ) * W -
        (Module.finrank ℚ K : ℝ) * Real.log (8 * (fieldExponent K : ℝ)) ≤ G_tot :=
    (sub_le_sub_right (sub_le_sub_right hHxd_lo _) _).trans hG_lo
  have hG_le_2X0 : G_tot ≤ 2 * (abcScaleC1 K * W) := hG_hi.trans hHxd_hi
  obtain ⟨hR_ge1, hB_ge1, hGnet_le_diff, hG_gt_shell, hR_pow⟩ :=
    sparse_shell_box_budget_bounds hWK_le hG_lo_X0
  let R_box : ℕ := sparseShellBoxRadius K W G_tot
  let B_arch : ℝ := shellArchFactor K * (R_box : ℝ)
  -- Nearest-integer exponents and selective-coordinate sparse pigeonhole
  let f : ℕ → Fin r_gen → ℤ :=
    fun j ℓ => ⌊(e ℓ : ℝ) * ((j : ℝ) / (A : ℝ)) + 1 / 2⌋
  let p_err : ℕ → Fin r_gen → ℝ :=
    fun j ℓ => (f j ℓ : ℝ) - (e ℓ : ℝ) * ((j : ℝ) / (A : ℝ))
  have hfp : ∀ (j : ℕ) (ℓ : Fin r_gen),
      (f j ℓ : ℝ) = (e ℓ : ℝ) * ((j : ℝ) / (A : ℝ)) + p_err j ℓ := by
    intro j ℓ; dsimp only [p_err]; ring
  have hp_err_A4 : ∀ j ∈ Finset.Icc 1 (A / 4), ∀ ℓ : Fin r_gen,
      -1 / 2 < p_err j ℓ ∧ p_err j ℓ ≤ 1 / 2 := by
    intro j _ ℓ
    dsimp only [p_err, f]
    have h1 := Int.floor_le ((e ℓ : ℝ) * ((j : ℝ) / (A : ℝ)) + 1 / 2)
    have h2 := Int.lt_floor_add_one ((e ℓ : ℝ) * ((j : ℝ) / (A : ℝ)) + 1 / 2)
    exact ⟨by linarith only [h2], by linarith only [h1]⟩
  have hJ_sub_A4 : Finset.Icc 1 J ⊆ Finset.Icc 1 (A / 4) :=
    Finset.Icc_subset_Icc_right hJ_le_A4
  have hp_err_J : ∀ j ∈ Finset.Icc 1 J, ∀ ℓ : Fin r_gen,
      -1 / 2 < p_err j ℓ ∧ p_err j ℓ ≤ 1 / 2 :=
    fun j hj => hp_err_A4 j (hJ_sub_A4 hj)
  have hp_abs_A4 : ∀ j ∈ Finset.Icc 1 (A / 4), ∀ ℓ : Fin r_gen, |p_err j ℓ| ≤ 1 / 2 :=
    fun j hj ℓ => abs_le.mpr ⟨by linarith only [(hp_err_A4 j hj ℓ).1], (hp_err_A4 j hj ℓ).2⟩
  have hp_inactive : ∀ j ∈ Finset.Icc 1 J, ∀ ℓ : Fin r_gen,
      ℓ ∉ S_act → |p_err j ℓ| ≤ 1 / (2 * (m : ℝ)) := by
    intro j hj ℓ hnot
    have hlt : 2 * m * J * (e ℓ).natAbs < A := by
      by_contra hge
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Nat.le_of_not_lt hge⟩)
    exact inactive_p_err_abs_le hA_pos hμ_ge1 e hj hlt
  have hL_one : 1 ≤ 1 + genConstantW K * W :=
    le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (one_le_genConstantW K)) hW_pos.le)
  have hL_log : ∀ j ∈ Finset.Icc 1 J, ∀ w : NumberField.InfinitePlace K,
      0 < g_arch w →
        |Real.log (w (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f j ℓ)))| ≤
          1 + genConstantW K * W := by
    intro j hj w hgw
    obtain ⟨hw_lo, hw_hi, _⟩ := hw_active_z w hgw
    exact active_log_generator_prod_le g hg_ne e hz_prod hA_pos f p_err hfp hp_abs_A4
      hsum_g_le (hJ_sub_A4 hj) hw_lo hw_hi
  have hg_unit_S : ∀ v ∈ S_fin, ∀ ℓ : Fin r_gen, v ((g ℓ : 𝓞 K) : K) = 1 :=
    fun v hv ℓ => hg_vx v (hS_vx v hv) ℓ
  obtain ⟨Jset, ρ_map, hJset_ne, hJset_sub, hJset_card_raw,
      hρ_ne, hw_ρ_le, hp_diff_pair, hv_res_pair, hw_arch_pair⟩ :=
    exists_sparse_shell_pigeonhole g hg_ne hJ_ge1 hμ_ge1 f p_err hp_err_J
      S_act hp_inactive S_fin e_fin hg_unit_S g_arch hg_nn hL_one hL_log hR_ge1 hG_gt_shell
  obtain ⟨hN_large, _, _⟩ :=
    sparse_pigeonhole_card_ge_arc_threshold hWK_le hHy_ge_half hHy_le_two
      hm_pow_le hA_lower hA_upper hA_sqrt_big hd_ge1 hd_le_ratio hHxd_hi
      hfourth_d_ge hR_pow hJset_card_raw
  -- Prime q ∈ (d / 2, d] and Fejér arc points
  obtain ⟨j_star, hj_star⟩ := hJset_ne
  have hJ_range : ∀ j ∈ Jset, 1 ≤ j ∧ j ≤ A / 4 :=
    fun j hj => Finset.mem_Icc.mp (hJ_sub_A4 (hJset_sub hj))
  obtain ⟨q, j_sel, v_vec, hq_prime, hq_gt, hq_le, hj_mem, hv_mod, hv_approx, hv_le_real⟩ :=
    exists_good_prime_and_arc_points hA_pos hm_ge2 hd_ge16384 hj_star hJ_range hN_large
  have hv_le_int : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ) := by
    intro i
    have hr := hv_le_real i
    rw [← Int.cast_abs] at hr
    exact_mod_cast hr
  let z_tilde : K := (abcInvolution x) ^ fieldExponent K
  let ρ_star : K := ((ρ_map j_star : 𝓞 K) : K)
  let ρ : Fin m → K := fun i => ((ρ_map (j_sel i) : 𝓞 K) : K)
  let ϖ : Fin m → K :=
    fun i => ∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f (j_sel i) ℓ - f j_star ℓ)
  have hρ_star_ne : ρ_star ≠ 0 :=
    NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hρ_ne j_star hj_star)
  have hρ_i_ne : ∀ i : Fin m, ρ i ≠ 0 :=
    fun i => NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hρ_ne (j_sel i) (hj_mem i))
  have hϖ_ne : ∀ i : Fin m, ϖ i ≠ 0 :=
    fun _ => Finset.prod_ne_zero_iff.mpr fun ℓ _ =>
      zpow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ))
  have hv_int_star : ∀ v : NumberField.FinitePlace K, v ρ_star ≤ 1 := by
    intro v
    dsimp only [ρ_star]
    rw [← NumberField.FinitePlace.norm_embedding_eq,
      NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal (ρ_map j_star)
  have hv_int_ρ : ∀ (v : NumberField.FinitePlace K) (i : Fin m), v (ρ i) ≤ 1 := by
    intro v i
    dsimp only [ρ]
    rw [← NumberField.FinitePlace.norm_embedding_eq,
      NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal (ρ_map (j_sel i))
  have hv_unit_z : ∀ v ∈ S_fin, v z_tilde = 1 := by
    intro v hv
    dsimp only [z_tilde]
    rw [hz_prod, map_prod]
    refine Finset.prod_eq_one fun ℓ _ => ?_
    rw [map_zpow₀, hg_unit_S v hv ℓ, one_zpow]
  have hv_unit_ϖ : ∀ v ∈ S_fin, ∀ i : Fin m, v (ϖ i) = 1 := by
    intro v hv i
    dsimp only [ϖ]
    rw [map_prod]
    refine Finset.prod_eq_one fun ℓ _ => ?_
    rw [map_zpow₀, hg_unit_S v hv ℓ, one_zpow]
  have hv_prox_zq : ∀ v ∈ S_fin, v (z_tilde - 1) ≤ (δ_fin v) ^ q :=
    fun v hv => hv_prox_z v hv q hq_le
  have hv_prox_f : ∀ v ∈ S_fin, ∀ i : Fin m, v (ρ i * ϖ i - ρ_star) ≤ δ_fin v :=
    fun v hv i => hv_res_pair (j_sel i) (hj_mem i) j_star hj_star v hv
  have hw_ρs : ∀ w : NumberField.InfinitePlace K, w ρ_star ≤ B_arch :=
    fun w => hw_ρ_le j_star hj_star w
  have hw_ρ : ∀ (w : NumberField.InfinitePlace K) (i : Fin m), w (ρ i) ≤ B_arch :=
    fun w i => hw_ρ_le (j_sel i) (hj_mem i) w
  have hw_active : ∀ w : NumberField.InfinitePlace K, 0 < g_arch w →
      1 / 2 ≤ w z_tilde ∧
      w (z_tilde - 1) ≤ Real.exp (-(q : ℝ) * g_arch w) ∧
      ∀ i : Fin m, w (ρ i * ϖ i / ρ_star - 1) ≤ Real.exp (-g_arch w) := by
    intro w hgw
    obtain ⟨hlo, _, hsub⟩ := hw_active_z w hgw
    exact ⟨hlo, hsub q hq_le, fun i => hw_arch_pair (j_sel i) (hj_mem i) j_star hj_star w hgw⟩
  have hadelic := adelic_height_determinant_bound
    hm_ge2 hq_prime hv_le_int hv_mod hz0 hz1 hϖ_ne hρ_star_ne hρ_i_ne
    hv_int_star hv_int_ρ S_fin δ_fin
    (fun v hv => (hδ_bounds v hv).1) (fun v hv => (hδ_bounds v hv).2)
    hv_unit_z hv_unit_ϖ hv_prox_zq hv_prox_f hB_ge1 hw_ρs hw_ρ g_arch hg_nn hw_active
  dsimp only at hadelic
  rw [hδ_log_eq] at hadelic
  have hstep7 := logHeight_pastenPsi_le
    hm_ge2 hq_prime.two_le hv_le_int hA_pos hμ_ge1 g hg_ne e hz_prod f p_err hfp
    (fun _ => rfl)
    (fun i ℓ => hp_diff_pair (j_sel i) (hj_mem i) j_star hj_star ℓ)
    hv_approx
  exact sparse_adelic_step7_contradiction hWK_le hHy_le_two hd_ge16384 hHxd_hi hG_le_2X0
    hGnet_le_diff hsum_g_le hsum_eg_le hq_gt hadelic hstep7

/-- **Sub-Quadratic Log-Valuation Reduction for Pure `W / log W` Number-Field `abc` (Single Field)**:
For any algebraic number field `K` (`[Field K] [NumberField K]`, with zero class-number or unit-rank
hypotheses), if there exists `κ_K > 0` such that
`abcLogValuationSum hx0 hx1 ≤ κ_K * (W ^ 2 / ((Real.log W) ^ 2 * Real.log (Real.log W)))`
for all `x ∈ K \ {0, 1}` with `W = max (logarithmicRadical x) 16`, then there exists `C_K > 0`
such that `Real.posLog (absoluteLogHeight x) ≤ C_K * (W / Real.log W)` for all `x ∈ K \ {0, 1}`. -/
theorem number_field_abc_log_denominator_of_subquadratic_log_valuations
    (K : Type*) [Field K] [NumberField K]
    {κ_K : ℝ} (hκ : 0 < κ_K)
    (hval : ∀ (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1),
      let W := max (logarithmicRadical x) 16
      abcLogValuationSum hx0 hx1 ≤
        κ_K * (W ^ 2 / ((Real.log W) ^ 2 * Real.log (Real.log W)))) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ x : K, x ≠ 0 → x ≠ 1 →
        let W := max (logarithmicRadical x) 16
        Real.posLog (absoluteLogHeight x) ≤ C_K * (W / Real.log W) := by
  obtain ⟨C_sub, hC_sub_pos, hsub⟩ := number_field_abc_subexponential_quantitative K
  let W_K : ℝ := abcRadFloor K
  have hWK_ge16 : 16 ≤ W_K := (sparse_W_scale_bounds (K := K) le_rfl).2.1
  have hMain_pos : 0 < sparseMainExpC K κ_K := by
    unfold sparseMainExpC sparseStarC abcStarC abcNetC abcScaleC1
    have hW := one_le_genConstantW K
    have hH := one_le_genConstantH K
    have hB := shellArchFactor_ge_four K
    have hn := finrank_rat_cast_pos K
    have hw : (0 : ℝ) < (torsionCard K : ℝ) := by exact_mod_cast (torsionCard_pos K)
    nlinarith
  let C_K : ℝ := sparseMainExpC K κ_K + C_sub * W_K
  have hCK_pos : 0 < C_K := by dsimp only [C_K]; positivity
  refine ⟨C_K, hCK_pos, ?_⟩
  intro x hx0 hx1 W₀
  have hW₀_ge16 : 16 ≤ W₀ := le_max_right _ _
  have hΦ₀_ge4 : 4 ≤ W₀ / Real.log W₀ := four_le_W_div_log hW₀_ge16
  rcases lt_or_ge (logarithmicRadical x) W_K with hsmall | hlarge
  · -- Small radical branch: W₀ ≤ W_K, controlled unconditionally by number_field_abc_subexponential_quantitative
    have hW₀_le : W₀ ≤ W_K := max_le hsmall.le hWK_ge16
    have hlogW₀_ge2 : 2 ≤ Real.log W₀ := by
      have hexp2_le16 : Real.exp 2 ≤ 16 := by
        have h4 : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two 4).trans (by norm_num)
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact hexp2_le16.trans hW₀_ge16
    have hratio_le1 : Real.log (Real.log W₀) / Real.log W₀ ≤ 1 := by
      rw [div_le_one (by linarith)]
      have h := self_le_exp (Real.log (Real.log W₀))
      rwa [Real.exp_log (by linarith)] at h
    have hΨ₀_le_WK : W₀ * Real.log (Real.log W₀) / Real.log W₀ ≤ W_K := by
      rw [mul_div_assoc]
      calc
        W₀ * (Real.log (Real.log W₀) / Real.log W₀)
          ≤ W₀ * 1 := mul_le_mul_of_nonneg_left hratio_le1 (by linarith)
        _ = W₀ := mul_one W₀
        _ ≤ W_K := hW₀_le
    have hq := hsub x hx0 hx1
    dsimp only at hq
    have hpos_le : Real.posLog (absoluteLogHeight x) ≤ C_sub * W_K :=
      hq.trans (mul_le_mul_of_nonneg_left hΨ₀_le_WK hC_sub_pos.le)
    calc
      Real.posLog (absoluteLogHeight x)
        ≤ C_sub * W_K := hpos_le
      _ ≤ (C_sub * W_K) * ((W₀ / Real.log W₀) / 4) := by
          have : 1 ≤ (W₀ / Real.log W₀) / 4 := by linarith only [hΦ₀_ge4]
          exact le_mul_of_one_le_right (by positivity) this
      _ ≤ C_K * (W₀ / Real.log W₀) := by
          dsimp only [C_K]
          nlinarith [hMain_pos, hΦ₀_ge4, mul_pos hC_sub_pos (by linarith : 0 < W_K)]
  · -- Large radical branch: W_K ≤ logarithmicRadical x, so W₀ = logarithmicRadical x
    have hW₀_eq : W₀ = logarithmicRadical x := max_eq_left (hWK_ge16.trans hlarge)
    have hv_large :
        abcLogValuationSum hx0 hx1 ≤
          κ_K * ((logarithmicRadical x) ^ 2 /
            ((Real.log (logarithmicRadical x)) ^ 2 *
              Real.log (Real.log (logarithmicRadical x)))) := by
      have hv := hval x hx0 hx1
      dsimp only at hv
      have hmax_eq : max (logarithmicRadical x) 16 = logarithmicRadical x := hW₀_eq
      rwa [hmax_eq] at hv
    have hexp_bound :=
      logHeight₁_le_exp_pure_of_subquadratic_at_large_W hκ hx0 hx1 hlarge hv_large
    dsimp only at hexp_bound
    rw [← hW₀_eq] at hexp_bound
    have habs_le_exp :
        absoluteLogHeight x ≤ Real.exp (sparseMainExpC K κ_K * (W₀ / Real.log W₀)) := by
      unfold absoluteLogHeight
      have hn1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) :=
        Nat.one_le_cast.mpr (finrank_rat_pos K)
      exact (div_le_self (Height.zero_le_logHeight₁ x) hn1).trans hexp_bound
    have hpos_le :
        Real.posLog (absoluteLogHeight x) ≤ sparseMainExpC K κ_K * (W₀ / Real.log W₀) := by
      rw [Real.posLog_eq_log_max_one (absoluteLogHeight_nonneg x)]
      have hmax_le :
          max 1 (absoluteLogHeight x) ≤
            Real.exp (sparseMainExpC K κ_K * (W₀ / Real.log W₀)) :=
        max_le (Real.one_le_exp (mul_nonneg hMain_pos.le (by linarith))) habs_le_exp
      have hlog := Real.log_le_log (lt_max_of_lt_left zero_lt_one) hmax_le
      rwa [Real.log_exp] at hlog
    refine hpos_le.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hΦ₀_ge4])
    dsimp only [C_K]
    have : 0 ≤ C_sub * W_K := by positivity
    linarith

/-- **Global Strict Reduction Theorem for `NumberFieldAbcLogDenominatorQuestion`**:
Reduces `NumberFieldAbcLogDenominatorQuestion` over all algebraic number fields `K` to the
sub-quadratic log-valuation bound
`abcLogValuationSum hx0 hx1 ≤ κ_K * (W ^ 2 / ((Real.log W) ^ 2 * Real.log (Real.log W)))`
(a `(log log W) ^ 2` tightening of the unconditional baseline `unconditional_abcLogValuationSum_le`). -/
theorem numberFieldAbcLogDenominator_of_subquadratic_log_valuations
    (h : ∀ (K : Type) [Field K] [NumberField K],
      ∃ κ_K : ℝ, 0 < κ_K ∧
        ∀ (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1),
          let W := max (logarithmicRadical x) 16
          abcLogValuationSum hx0 hx1 ≤
            κ_K * (W ^ 2 / ((Real.log W) ^ 2 * Real.log (Real.log W)))) :
    NumberFieldAbcLogDenominatorQuestion := by
  intro K _ _
  obtain ⟨κ_K, hκ, hval⟩ := h K
  exact number_field_abc_log_denominator_of_subquadratic_log_valuations K hκ hval

/-- **Linear Log-Valuation Corollary (Number-Field Analogue of Pasten 2024 JNT Theorem 1.2)**:
For any algebraic number field `K`, linear log-valuation growth
`abcLogValuationSum hx0 hx1 ≤ κ_K * max (logarithmicRadical x) 16` immediately implies the pure
`W / log W` height bound `Real.posLog (absoluteLogHeight x) ≤ C_K * (W / Real.log W)`. -/
theorem number_field_abc_log_denominator_of_linear_log_valuations
    (K : Type*) [Field K] [NumberField K]
    {κ_K : ℝ} (hκ : 0 < κ_K)
    (hlin : ∀ (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1),
      abcLogValuationSum hx0 hx1 ≤ κ_K * max (logarithmicRadical x) 16) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ x : K, x ≠ 0 → x ≠ 1 →
        let W := max (logarithmicRadical x) 16
        Real.posLog (absoluteLogHeight x) ≤ C_K * (W / Real.log W) := by
  refine number_field_abc_log_denominator_of_subquadratic_log_valuations K
    (κ_K := 4 * κ_K) (by positivity) ?_
  intro x hx0 hx1 W
  have hW_ge16 : 16 ≤ W := le_max_right _ _
  have hW_pos : 0 < W := by linarith
  have hlog2_le : Real.log 2 ≤ 3 / 4 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]
    have h1 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
      have h := Real.add_one_le_exp (1 / 8 : ℝ)
      linarith
    have h6 : (2 : ℝ) ≤ (9 / 8 : ℝ) ^ 6 := by norm_num
    calc
      (2 : ℝ) ≤ (9 / 8 : ℝ) ^ 6 := h6
      _ ≤ (Real.exp (1 / 8 : ℝ)) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
      _ = Real.exp (3 / 4 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
  set s : ℝ := Real.sqrt (Real.sqrt W)
  have hs_ge2 : 2 ≤ s := by
    have h1 : (4 : ℝ) ≤ Real.sqrt W := by
      have hs16 := Real.sqrt_le_sqrt hW_ge16
      have h4 : Real.sqrt (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [h4] at hs16
    have hs4 := Real.sqrt_le_sqrt h1
    have h2 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h2] at hs4
  have hs_pos : 0 < s := by linarith
  have hs4_eq : s ^ 4 = W := by
    have h1 : s * s = Real.sqrt W := Real.mul_self_sqrt (Real.sqrt_nonneg W)
    have h2 : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt hW_pos.le
    nlinarith
  have hlogs_le : Real.log s ≤ s / 2 - 1 / 4 := by
    have hdiv : s = 2 * (s / 2) := by ring
    have hsub1 := Real.log_le_sub_one_of_pos (by positivity : 0 < s / 2)
    have hmul : Real.log s = Real.log 2 + Real.log (s / 2) := by
      nth_rw 1 [hdiv]
      exact Real.log_mul two_ne_zero (by positivity)
    linarith
  have hlogW_eq : Real.log W = 4 * Real.log s := by
    have h := log_sqrt_sqrt hW_pos
    dsimp only [s]
    linarith
  have hlogW_ge2 : 2 ≤ Real.log W := by
    have hexp2_le16 : Real.exp 2 ≤ 16 := by
      have h4 : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two 4).trans (by norm_num)
    rw [Real.le_log_iff_exp_le hW_pos]
    exact hexp2_le16.trans hW_ge16
  have hlogW_pos : 0 < Real.log W := by linarith
  have hloglog_pos : 0 < Real.log (Real.log W) := Real.log_pos (by linarith)
  have hlogW_le_2s : Real.log W ≤ 2 * s := by linarith
  have hloglog_le_s : Real.log (Real.log W) ≤ s := by
    have h1 := Real.log_le_log hlogW_pos hlogW_le_2s
    rw [Real.log_mul two_ne_zero hs_pos.ne'] at h1
    linarith
  have hdenom_le_4W : (Real.log W) ^ 2 * Real.log (Real.log W) ≤ 4 * W := by
    have hsq : (Real.log W) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
    have hprod : (Real.log W) ^ 2 * Real.log (Real.log W) ≤ (4 * s ^ 2) * s :=
      mul_le_mul hsq hloglog_le_s hloglog_pos.le (by positivity)
    have hs3_le_s4 : 4 * s ^ 3 ≤ 4 * s ^ 4 := by nlinarith [sq_nonneg s]
    linarith
  have hW_le_4subq : W ≤ 4 * (W ^ 2 / ((Real.log W) ^ 2 * Real.log (Real.log W))) := by
    have hrew :
        4 * (W ^ 2 / ((Real.log W) ^ 2 * Real.log (Real.log W))) =
          (4 * W ^ 2) / ((Real.log W) ^ 2 * Real.log (Real.log W)) := by ring
    rw [hrew, le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hdenom_le_4W hW_pos.le
    linarith [show W * (4 * W) = 4 * W ^ 2 by ring]
  calc
    abcLogValuationSum hx0 hx1
      ≤ κ_K * W := hlin x hx0 hx1
    _ ≤ κ_K * (4 * (W ^ 2 / ((Real.log W) ^ 2 * Real.log (Real.log W)))) :=
        mul_le_mul_of_nonneg_left hW_le_4subq hκ.le
    _ = (4 * κ_K) * (W ^ 2 / ((Real.log W) ^ 2 * Real.log (Real.log W))) := by ring



end TruthMines.AbcSingleCenterPadeBarrier
