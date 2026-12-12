import TruthMines.LonelyRunnerShiftedLacunary.TwoStepPhaseSeparation

set_option autoImplicit false

/-!
# Shifted Superincreasing and `2`-Lacunary Uniform Loneliness Bounds

Machine-checked shifted Lonely Runner gap lower bounds via the two-step phase-separation method
(`TwoStepPhaseSeparation.lean`), valid uniformly for arbitrary finite or infinite positive real
speed sequences and arbitrary real phase shifts `s_k ∈ ℝ`:

1. **Shifted Weakly-Superincreasing Loneliness (`superincreasingShiftedThreshold = (2√3 - 3)/10`)**:
   Every finite or infinite positive real sequence with `v_0 > 0` and `v_k ≥ ∑_{j < k} v_j` (`k ≥ 1`)
   and arbitrary shifts `s_k ∈ ℝ` admits `t ∈ ℝ` (and `t ∈ [0, 1)` when `v_k ∈ ℤ`) such that
   `distInt (v_k * t + s_k) ≥ (2√3 - 3)/10 > 9/194 > 1/22` for all `k`.
   For integer superincreasing sequences, `(2√3 - 3)/10 ≈ 0.046410` improves the `1/69 ≈ 0.014493`
   shifted superincreasing existence record of Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`, Dec 2026,
   Appendix A7, Theorem A7.1) by `3.20×` and their positive-measure threshold `1/97 ≈ 0.010309`
   (Corollary 21.3(a)) by `4.50×` (for broader context, specializing Rosenfeld–Shen's per-dyadic-block
   bound `|T ∩ [2^j, 2^{j+1})| ≤ 2` in `arXiv:2503.20529v1`, Theorem 8 gives `1/128`).
2. **Shifted `2`-Lacunary Uniform Loneliness (`twoLacunaryShiftedThreshold = (√2 - 1)/4 > 1/10`)**:
   Every finite or infinite positive real sequence with `v_{k+1} ≥ 2 v_k` and arbitrary shifts
   `s_k ∈ ℝ` admits `t ∈ ℝ` (and `t ∈ [0, 1)` when `v_k ∈ ℤ`) such that
   `distInt (v_k * t + s_k) ≥ (√2 - 1)/4 ≈ 0.103553 > 1/10` for all `k`, bypassing the `λ = 2`
   collapse of 1-step nested intervals and improving Dubickas's ratio-`2` bound `1/81`
   (`Math. Scand. 99 (2006), 136–146`) by `8.39×` (for context, specializing Rosenfeld–Shen's
   broader per-dyadic-block bound `|T ∩ [2^j, 2^{j+1})| ≤ 1` in Theorem 8 yields `1/64`, and in the
   unshifted finite-`n` setting Barajas–Serra `Discrete Math. 309 (2009), 5687–5696` give `1/(n + 1)`).
-/

namespace TruthMines.LonelyRunnerShiftedLacunary

open scoped BigOperators
open Set TruthMines.LonelyRunnerSpectralGap

/-! ### Shared base-interval helper -/

private lemma exists_base_validGoodInterval {v s : ℕ → ℝ} {δ α : ℝ}
    (hv0 : 0 < v 0) (hα_ub : α ≤ 1 - 2 * δ) :
    ∃ a₀ b₀ : ℝ, IsValidGoodInterval v s δ 0 (α / v 0) a₀ b₀ := by
  have hv0_ne : v 0 ≠ 0 := ne_of_gt hv0
  refine ⟨(δ - s 0) / v 0, (δ + α - s 0) / v 0, ?_, ?_⟩
  · rw [div_sub_div_same]
    congr 1
    ring
  · intro j hj t ht
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    have hlow : ((0 : ℤ) : ℝ) + δ ≤ v 0 * t + s 0 := by
      have h1 : (δ - s 0) / v 0 ≤ t := ht.1
      rw [div_le_iff₀ hv0] at h1
      push_cast
      linarith
    have hhigh : v 0 * t + s 0 ≤ ((0 : ℤ) : ℝ) + 1 - δ := by
      have h2 : t ≤ (δ + α - s 0) / v 0 := ht.2
      rw [le_div_iff₀ hv0] at h2
      push_cast
      linarith
    exact distInt_ge_of_mem_Icc_int hlow hhigh

/-! ### Headline Theorem 1: Shifted weakly-superincreasing loneliness `(2√3 - 3) / 10` -/

/-- Closed-form shifted loneliness threshold `(2√3 - 3) / 10 ≈ 0.04641016` for weakly
superincreasing positive real speed sequences. -/
noncomputable def superincreasingShiftedThreshold : ℝ :=
  (2 * Real.sqrt 3 - 3) / 10

private lemma sqrt_three_bounds : (336 : ℝ) / 194 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-- `(2√3 - 3) / 10 > 9 / 194 = (9 / 2) * (1 / 97)`: strictly exceeds `4.5×` the `1 / 97` shifted
superincreasing bound of Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`, Corollary 21.3(a)). -/
theorem superincreasingShiftedThreshold_gt_nine_over_194 :
    (9 : ℝ) / 194 < superincreasingShiftedThreshold := by
  unfold superincreasingShiftedThreshold
  linarith [sqrt_three_bounds.1]

/-- `(2√3 - 3) / 10 > 1 / 22`. -/
theorem superincreasingShiftedThreshold_gt_one_over_22 :
    (1 : ℝ) / 22 < superincreasingShiftedThreshold :=
  lt_trans (by norm_num) superincreasingShiftedThreshold_gt_nine_over_194

lemma superincreasingShiftedThreshold_pos : 0 < superincreasingShiftedThreshold :=
  lt_trans (by norm_num) superincreasingShiftedThreshold_gt_nine_over_194

/-- Weakly superincreasing positive real speed sequence: `v 0 > 0` and `v (k + 1) ≥ ∑_{j ≤ k} v j`
for every `k : ℕ`. -/
def IsWeaklySuperincreasingReal (v : ℕ → ℝ) : Prop :=
  0 < v 0 ∧ ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), v j) ≤ v (k + 1)

/-- Partial sum `S_k = ∑_{j = 0}^k v_j` of a speed sequence. -/
def speedPartialSum (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), v j

private lemma speedPartialSum_pos_and_term_pos {v : ℕ → ℝ}
    (hv : IsWeaklySuperincreasingReal v) :
    ∀ k : ℕ, 0 < speedPartialSum v k ∧ 0 < v k := by
  intro k
  induction k with
  | zero =>
      simp [speedPartialSum, hv.1]
  | succ k ih =>
      have hv_next : 0 < v (k + 1) := lt_of_lt_of_le ih.1 (hv.2 k)
      have hS_next : speedPartialSum v (k + 1) = speedPartialSum v k + v (k + 1) := by
        simp [speedPartialSum, Finset.sum_range_succ]
      exact ⟨by linarith [ih.1], hv_next⟩

private lemma superincreasing_algebraic_step {β₁ β₂ : ℝ} (hβ1 : 1 ≤ β₁) (hβ2 : 1 ≤ β₂) :
    let δ₀ := superincreasingShiftedThreshold
    let L := 8 * β₁ * δ₀
    let T₁ := 8 * β₁ * δ₀ / (β₁ + 1)
    let r₂ := β₂ * (β₁ + 1) / β₁
    let T₂ := 8 * β₂ * δ₀ / (β₂ + 1)
    T₁ ≤ 1 - 2 * δ₀ ∧
      T₂ ≤ 1 - 2 * δ₀ ∧
      T₁ + 2 * δ₀ ≤ L ∧
      T₂ ≤ r₂ * (L - T₁ - 2 * δ₀) ∧
      2 * T₂ + 2 * δ₀ - r₂ * (L - 2 * δ₀) / 2 ≤ distInt (r₂ * (L + 2 * δ₀) / 2) := by
  intro δ₀ L T₁ r₂ T₂
  have hδ_pos : 0 < δ₀ := superincreasingShiftedThreshold_pos
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hrt3_Bounds := sqrt_three_bounds
  have h10δ : 10 * δ₀ ≤ 1 := by
    dsimp [δ₀, superincreasingShiftedThreshold]
    linarith [hrt3_Bounds.2]
  have hβ1_pos : 0 < β₁ := by linarith
  have hβ2_pos : 0 < β₂ := by linarith
  have hβ1p_pos : 0 < β₁ + 1 := by linarith
  have hβ2p_pos : 0 < β₂ + 1 := by linarith
  have hT1_le_8 : T₁ ≤ 8 * δ₀ := by
    dsimp [T₁]
    rw [div_le_iff₀ hβ1p_pos]
    nlinarith
  have hT2_le_8 : T₂ ≤ 8 * δ₀ := by
    dsimp [T₂]
    rw [div_le_iff₀ hβ2p_pos]
    nlinarith
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · dsimp [T₁, L]
    have hdiff : 8 * β₁ * δ₀ - (8 * β₁ * δ₀ / (β₁ + 1) + 2 * δ₀) =
        ((8 * β₁ ^ 2 - 2 * β₁ - 2) / (β₁ + 1)) * δ₀ := by
      rw [eq_comm, mul_comm, ← mul_div_assoc, div_eq_iff (ne_of_gt hβ1p_pos)]
      have h1 : (8 * β₁ * δ₀ - (8 * β₁ * δ₀ / (β₁ + 1) + 2 * δ₀)) * (β₁ + 1) =
          (8 * β₁ * δ₀ - 2 * δ₀) * (β₁ + 1) - 8 * β₁ * δ₀ / (β₁ + 1) * (β₁ + 1) := by ring
      rw [h1, div_mul_cancel₀ _ (ne_of_gt hβ1p_pos)]
      ring
    have hnum_nn : 0 ≤ 8 * β₁ ^ 2 - 2 * β₁ - 2 := by nlinarith
    have hquot_nn : 0 ≤ ((8 * β₁ ^ 2 - 2 * β₁ - 2) / (β₁ + 1)) * δ₀ :=
      mul_nonneg (div_nonneg hnum_nn (le_of_lt hβ1p_pos)) (le_of_lt hδ_pos)
    linarith
  · dsimp [T₂, r₂, L, T₁]
    have hrhs_eq :
        (β₂ * (β₁ + 1) / β₁) * (8 * β₁ * δ₀ - 8 * β₁ * δ₀ / (β₁ + 1) - 2 * δ₀) =
          (β₂ * (8 * β₁ ^ 2 - 2 * β₁ - 2) / β₁) * δ₀ := by
      have hsub : 8 * β₁ * δ₀ - 8 * β₁ * δ₀ / (β₁ + 1) - 2 * δ₀ =
          (8 * β₁ ^ 2 - 2 * β₁ - 2) * δ₀ / (β₁ + 1) := by
        rw [eq_comm, div_eq_iff (ne_of_gt hβ1p_pos)]
        have h1 : (8 * β₁ * δ₀ - 8 * β₁ * δ₀ / (β₁ + 1) - 2 * δ₀) * (β₁ + 1) =
            (8 * β₁ * δ₀ - 2 * δ₀) * (β₁ + 1) - 8 * β₁ * δ₀ / (β₁ + 1) * (β₁ + 1) := by ring
        rw [h1, div_mul_cancel₀ _ (ne_of_gt hβ1p_pos)]
        ring
      rw [hsub]
      field_simp [ne_of_gt hβ1_pos, ne_of_gt hβ1p_pos]
    rw [hrhs_eq]
    have hge4 : 4 * β₂ ≤ β₂ * (8 * β₁ ^ 2 - 2 * β₁ - 2) / β₁ := by
      rw [le_div_iff₀ hβ1_pos]
      have hquad1 : 4 * β₁ ≤ 8 * β₁ ^ 2 - 2 * β₁ - 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hquad1 (le_of_lt hβ2_pos)
      linarith
    have hle4 : 8 * β₂ / (β₂ + 1) ≤ 4 * β₂ := by
      rw [div_le_iff₀ hβ2p_pos]
      nlinarith
    have h1 : 8 * β₂ * δ₀ / (β₂ + 1) = (8 * β₂ / (β₂ + 1)) * δ₀ := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (le_trans hle4 hge4) (le_of_lt hδ_pos)
  · set Y := r₂ * (L - 2 * δ₀) / 2
    set X := r₂ * (L + 2 * δ₀) / 2
    by_cases hneg_le : 2 * T₂ + 2 * δ₀ ≤ Y
    · exact le_trans (by linarith) (distInt_nonneg X)
    · have hneg : Y < 2 * T₂ + 2 * δ₀ := not_le.mp hneg_le
      have hXY : X = Y + 2 * r₂ * δ₀ := by
        dsimp [X, Y]
        ring
      have hY_ge : 6 * β₂ * δ₀ ≤ Y := by
        dsimp [Y, r₂, L]
        have heq : (β₂ * (β₁ + 1) / β₁) * (8 * β₁ * δ₀ - 2 * δ₀) / 2 =
            (β₂ * ((4 * β₁ - 1) * (β₁ + 1)) / β₁) * δ₀ := by
          field_simp [ne_of_gt hβ1_pos]
          ring
        rw [heq]
        have h6 : 6 * β₂ ≤ β₂ * ((4 * β₁ - 1) * (β₁ + 1)) / β₁ := by
          rw [le_div_iff₀ hβ1_pos]
          have hquad1 : 6 * β₁ ≤ (4 * β₁ - 1) * (β₁ + 1) := by nlinarith
          have hmul := mul_le_mul_of_nonneg_left hquad1 (le_of_lt hβ2_pos)
          linarith
        exact mul_le_mul_of_nonneg_right h6 (le_of_lt hδ_pos)
      have hquad_lt : 3 * (β₂ - 1) ^ 2 < 4 := by
        have hlt : 6 * β₂ * δ₀ < 2 * (8 * β₂ * δ₀ / (β₂ + 1)) + 2 * δ₀ :=
          lt_of_le_of_lt hY_ge hneg
        have hlt2 : 6 * β₂ < 16 * β₂ / (β₂ + 1) + 2 := by
          have hrew : 2 * (8 * β₂ * δ₀ / (β₂ + 1)) + 2 * δ₀ =
              (16 * β₂ / (β₂ + 1) + 2) * δ₀ := by ring
          rw [hrew] at hlt
          exact lt_of_mul_lt_mul_right hlt (le_of_lt hδ_pos)
        have hmul : 6 * β₂ * (β₂ + 1) < 16 * β₂ + 2 * (β₂ + 1) := by
          have h1 : 16 * β₂ / (β₂ + 1) + 2 = (16 * β₂ + 2 * (β₂ + 1)) / (β₂ + 1) := by
            rw [div_add' _ _ _ (ne_of_gt hβ2p_pos)]
          rw [h1, lt_div_iff₀ hβ2p_pos] at hlt2
          exact hlt2
        nlinarith
      set β_star : ℝ := 1 + 2 * Real.sqrt 3 / 3
      have hβ2_lt_star : β₂ < β_star := by
        dsimp [β_star]
        have hsq_diff : (Real.sqrt 3 * (β₂ - 1)) ^ 2 < 2 ^ 2 := by
          calc
            (Real.sqrt 3 * (β₂ - 1)) ^ 2 = Real.sqrt 3 ^ 2 * (β₂ - 1) ^ 2 := by ring
            _ = 3 * (β₂ - 1) ^ 2 := by rw [hsq3]
            _ < 4 := hquad_lt
            _ = 2 ^ 2 := by norm_num
        have hprod_lt : Real.sqrt 3 * (β₂ - 1) < 2 := by nlinarith
        have hmul_rt3 : Real.sqrt 3 * (Real.sqrt 3 * (β₂ - 1)) < Real.sqrt 3 * 2 :=
          mul_lt_mul_of_pos_left hprod_lt (by linarith [hrt3_Bounds.1])
        have hsimp : Real.sqrt 3 * (Real.sqrt 3 * (β₂ - 1)) = 3 * (β₂ - 1) := by
          calc
            Real.sqrt 3 * (Real.sqrt 3 * (β₂ - 1)) = Real.sqrt 3 ^ 2 * (β₂ - 1) := by ring
            _ = 3 * (β₂ - 1) := by rw [hsq3]
        linarith
      have hr2_le : 2 * r₂ ≤ 4 * β₂ := by
        dsimp [r₂]
        have h1 : β₂ * (β₁ + 1) / β₁ ≤ 2 * β₂ := by
          rw [div_le_iff₀ hβ1_pos]
          nlinarith
        linarith
      have hsum_lt_one : (2 * T₂ + 2 * δ₀) + 2 * r₂ * δ₀ < 1 := by
        have hle_f : (2 * T₂ + 2 * δ₀) + 2 * r₂ * δ₀ ≤
            (16 * β₂ / (β₂ + 1) + 2 + 4 * β₂) * δ₀ := by
          dsimp [T₂]
          have h1 : 2 * (8 * β₂ * δ₀ / (β₂ + 1)) + 2 * δ₀ + 2 * r₂ * δ₀ =
              (16 * β₂ / (β₂ + 1) + 2 + 2 * r₂) * δ₀ := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hδ_pos)
        have hstar_p_pos : 0 < β_star + 1 := by
          dsimp [β_star]
          linarith [hrt3_Bounds.1]
        have hmono_frac : 16 * β₂ / (β₂ + 1) < 16 * β_star / (β_star + 1) := by
          rw [div_lt_div_iff₀ hβ2p_pos hstar_p_pos]
          nlinarith
        have hlt_star_val :
            (16 * β₂ / (β₂ + 1) + 2 + 4 * β₂) * δ₀ <
              (16 * β_star / (β_star + 1) + 2 + 4 * β_star) * δ₀ :=
          mul_lt_mul_of_pos_right (by linarith) hδ_pos
        have hstar_eval : (16 * β_star / (β_star + 1) + 2 + 4 * β_star) * δ₀ = 1 := by
          have hstar_quad : 16 * β_star + 2 * (β_star + 1) = 6 * β_star * (β_star + 1) := by
            dsimp [β_star]
            nlinarith [hsq3]
          have hdiv_eq : 16 * β_star / (β_star + 1) + 2 = 6 * β_star := by
            rw [div_add' _ _ _ (ne_of_gt hstar_p_pos), hstar_quad,
              mul_div_cancel_right₀ _ (ne_of_gt hstar_p_pos)]
          rw [hdiv_eq]
          dsimp [β_star, δ₀, superincreasingShiftedThreshold]
          nlinarith [hsq3]
        linarith
      have hX_pos : 0 ≤ X := by
        dsimp [X, L, r₂]
        positivity
      have hX_lt_one : X < 1 := by
        rw [hXY]
        linarith
      rw [distInt_of_mem_Ico_zero_one hX_pos hX_lt_one]
      refine le_min ?_ ?_
      · have hXY_sum : X + Y = 8 * β₂ * (β₁ + 1) * δ₀ := by
          dsimp [X, Y, r₂, L]
          field_simp [ne_of_gt hβ1_pos]
          ring
        have h2T2_le : 2 * T₂ + 2 * δ₀ ≤ 8 * β₂ * (β₁ + 1) * δ₀ := by
          dsimp [T₂]
          have h1 : 2 * (8 * β₂ * δ₀ / (β₂ + 1)) + 2 * δ₀ =
              ((16 * β₂ + 2 * (β₂ + 1)) / (β₂ + 1)) * δ₀ := by
            rw [eq_comm, mul_comm, ← mul_div_assoc, div_eq_iff (ne_of_gt hβ2p_pos)]
            have hsub : (2 * (8 * β₂ * δ₀ / (β₂ + 1)) + 2 * δ₀) * (β₂ + 1) =
                2 * (8 * β₂ * δ₀ / (β₂ + 1) * (β₂ + 1)) + 2 * δ₀ * (β₂ + 1) := by ring
            rw [hsub, div_mul_cancel₀ _ (ne_of_gt hβ2p_pos)]
            ring
          rw [h1]
          have h2 : (16 * β₂ + 2 * (β₂ + 1)) / (β₂ + 1) ≤ 8 * β₂ * (β₁ + 1) := by
            rw [div_le_iff₀ hβ2p_pos]
            have hq1 : 16 * β₂ + 2 * (β₂ + 1) ≤ 16 * β₂ * (β₂ + 1) := by nlinarith
            have hq2 : 16 * β₂ ≤ 8 * β₂ * (β₁ + 1) := by nlinarith
            have hq3 := mul_le_mul_of_nonneg_right hq2 (le_of_lt hβ2p_pos)
            linarith
          have h3 : 8 * β₂ * (β₁ + 1) * δ₀ = (8 * β₂ * (β₁ + 1)) * δ₀ := by ring
          rw [h3]
          exact mul_le_mul_of_nonneg_right h2 (le_of_lt hδ_pos)
        linarith
      · rw [hXY]
        linarith

/-- **Headline Theorem 1 (Infinite Shifted Weakly-Superincreasing Loneliness)**:
for every positive real sequence `v : ℕ → ℝ` with `v_0 > 0` and `v_{k+1} ≥ ∑_{j ≤ k} v_j`, and
every sequence of real phase shifts `s : ℕ → ℝ`, there exists `t : ℝ` such that
`distInt (v k * t + s k) ≥ (2√3 - 3) / 10` simultaneously for all `k : ℕ`. -/
theorem weakly_superincreasing_shifted_loneliness_infinite {v s : ℕ → ℝ}
    (hv : IsWeaklySuperincreasingReal v) :
    ∃ t : ℝ, ∀ k : ℕ, superincreasingShiftedThreshold ≤ distInt (v k * t + s k) := by
  set δ₀ := superincreasingShiftedThreshold
  have hδ0 : 0 ≤ δ₀ := le_of_lt superincreasingShiftedThreshold_pos
  have hpos := speedPartialSum_pos_and_term_pos hv
  set w : ℕ → ℝ := fun k ↦ 8 * δ₀ / speedPartialSum v k
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k ↦ div_nonneg (by positivity) (le_of_lt (hpos k).1)
  have h8δ_ub : 8 * δ₀ ≤ 1 - 2 * δ₀ := by
    dsimp [δ₀, superincreasingShiftedThreshold]
    linarith [sqrt_three_bounds.2]
  have hbase : ∃ a₀ b₀ : ℝ, IsValidGoodInterval v s δ₀ 0 (w 0) a₀ b₀ := by
    have hw0 : w 0 = 8 * δ₀ / v 0 := by simp [w, speedPartialSum]
    rw [hw0]
    exact exists_base_validGoodInterval hv.1 h8δ_ub
  refine exists_shifted_lonely_time_of_advancement hw_nn hbase ?_
  intro k a b hcur
  set S₀ := speedPartialSum v k
  set S₁ := speedPartialSum v (k + 1)
  set S₂ := speedPartialSum v (k + 2)
  have hS0_pos : 0 < S₀ := (hpos k).1
  have hS1_pos : 0 < S₁ := (hpos (k + 1)).1
  have hv1_pos : 0 < v (k + 1) := (hpos (k + 1)).2
  have hv2_pos : 0 < v (k + 2) := (hpos (k + 2)).2
  set β₁ := v (k + 1) / S₀
  set β₂ := v (k + 2) / S₁
  have hβ1 : 1 ≤ β₁ := (one_le_div hS0_pos).mpr (hv.2 k)
  have hβ2 : 1 ≤ β₂ := (one_le_div hS1_pos).mpr (hv.2 (k + 1))
  have hS1_eq : S₁ = (β₁ + 1) * S₀ := by
    have hrec : S₁ = S₀ + v (k + 1) := by simp [S₀, S₁, speedPartialSum, Finset.sum_range_succ]
    rw [hrec]
    dsimp [β₁]
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hS0_pos), one_mul, add_comm]
  have hS2_eq : S₂ = (β₂ + 1) * S₁ := by
    have hrec : S₂ = S₁ + v (k + 2) := by simp [S₁, S₂, speedPartialSum, Finset.sum_range_succ]
    rw [hrec]
    dsimp [β₂]
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hS1_pos), one_mul, add_comm]
  have hL_eq : v (k + 1) * w k = 8 * β₁ * δ₀ := by
    dsimp [w, S₀, β₁]
    field_simp [ne_of_gt hS0_pos]
  have hT1_eq : v (k + 1) * w (k + 1) = 8 * β₁ * δ₀ / (β₁ + 1) := by
    change v (k + 1) * (8 * δ₀ / S₁) = 8 * β₁ * δ₀ / (β₁ + 1)
    rw [hS1_eq]
    dsimp [β₁]
    have hβ1p_ne : β₁ + 1 ≠ 0 := by linarith
    field_simp [ne_of_gt hS0_pos, hβ1p_ne]
  have hT2_eq : v (k + 2) * w (k + 2) = 8 * β₂ * δ₀ / (β₂ + 1) := by
    change v (k + 2) * (8 * δ₀ / S₂) = 8 * β₂ * δ₀ / (β₂ + 1)
    rw [hS2_eq]
    dsimp [β₂]
    have hβ2p_ne : β₂ + 1 ≠ 0 := by linarith
    field_simp [ne_of_gt hS1_pos, hβ2p_ne]
  have hr2_eq : v (k + 2) / v (k + 1) = β₂ * (β₁ + 1) / β₁ := by
    have hv1_eq : v (k + 1) = β₁ * S₀ := by
      dsimp [β₁]
      exact (div_mul_cancel₀ _ (ne_of_gt hS0_pos)).symm
    have hv2_eq : v (k + 2) = β₂ * (β₁ + 1) * S₀ := by
      have h1 : v (k + 2) = β₂ * S₁ := by
        dsimp [β₂]
        exact (div_mul_cancel₀ _ (ne_of_gt hS1_pos)).symm
      rw [h1, hS1_eq]
      ring
    rw [hv1_eq, hv2_eq]
    have hβ1_ne : β₁ ≠ 0 := by linarith
    field_simp [ne_of_gt hS0_pos, hβ1_ne]
  rcases superincreasing_algebraic_step hβ1 hβ2 with ⟨h1, h2, h3, h4, h5⟩
  refine one_or_two_step_advance hv1_pos hv2_pos hδ0 ?_ ?_ ?_ ?_ ?_ hcur
  · rw [hT1_eq]; exact h1
  · rw [hT2_eq]; exact h2
  · rw [hT1_eq, hL_eq]; exact h3
  · rw [hT2_eq, hr2_eq, hL_eq, hT1_eq]; exact h4
  · rw [hT2_eq, hr2_eq, hL_eq]; exact h5

/-- Finite positive real weakly-superincreasing shifted loneliness for arbitrary `n : ℕ`. -/
theorem weakly_superincreasing_shifted_loneliness_finite {n : ℕ} {v s : Fin n → ℝ}
    (hv_pos : ∀ i : Fin n, 0 < v i)
    (hv_sup : ∀ i : Fin n, 0 < (i : ℕ) →
      (∑ j ∈ Finset.univ.filter (· < i), v j) ≤ v i) :
    ∃ t : ℝ, ∀ i : Fin n, superincreasingShiftedThreshold ≤ distInt (v i * t + s i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun i ↦ Fin.elim0 i⟩
  · set Stot : ℝ := ∑ i : Fin n, v i
    have hStot_pos : 0 < Stot :=
      Finset.sum_pos (fun i _ ↦ hv_pos i) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    set vExt : ℕ → ℝ := fun k ↦
      if hk : k < n then v ⟨k, hk⟩ else (2 : ℝ) ^ (k - n) * Stot
    set sExt : ℕ → ℝ := fun k ↦
      if hk : k < n then s ⟨k, hk⟩ else 0
    have hvExt_sup : IsWeaklySuperincreasingReal vExt := by
      refine ⟨by simp [vExt, hn, hv_pos ⟨0, hn⟩], fun k ↦ ?_⟩
      by_cases hk1 : k + 1 < n
      · have hsum_eq :
            (∑ j ∈ Finset.range (k + 1), vExt j) =
              ∑ j ∈ Finset.univ.filter (· < (⟨k + 1, hk1⟩ : Fin n)), v j := by
          refine Finset.sum_bij (fun j hj ↦ ⟨j, lt_trans (Finset.mem_range.mp hj) hk1⟩) ?_ ?_ ?_ ?_
          · intro j hj
            have hjk : j < k + 1 := Finset.mem_range.mp hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
            exact hjk
          · intro j₁ _ j₂ _ heq
            exact congrArg Fin.val heq
          · intro j hj
            have hj_lt : (j : ℕ) < k + 1 := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
              exact hj
            exact ⟨j.1, Finset.mem_range.mpr hj_lt, Fin.ext rfl⟩
          · intro j hj
            have hj_n : j < n := lt_trans (Finset.mem_range.mp hj) hk1
            simp [vExt, hj_n]
        rw [hsum_eq]
        simp only [vExt, hk1, ↓reduceDIte]
        exact hv_sup ⟨k + 1, hk1⟩ (Nat.succ_pos k)
      · have hsplit :
            (∑ j ∈ Finset.range (k + 1), vExt j) =
              (∑ j ∈ Finset.range n, vExt j) +
                ∑ m ∈ Finset.range (k + 1 - n), vExt (n + m) := by
          have hlen : k + 1 = n + (k + 1 - n) := by omega
          conv_lhs => rw [hlen, Finset.sum_range_add]
        have hfirst : (∑ j ∈ Finset.range n, vExt j) = Stot := by
          dsimp [Stot]
          refine Finset.sum_bij (fun j hj ↦ ⟨j, Finset.mem_range.mp hj⟩) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ heq; exact congrArg Fin.val heq
          · intro j _; exact ⟨j.1, Finset.mem_range.mpr j.2, Fin.ext rfl⟩
          · intro j hj
            have hjn : j < n := Finset.mem_range.mp hj
            simp [vExt, hjn]
        have hsecond :
            (∑ m ∈ Finset.range (k + 1 - n), vExt (n + m)) =
              ((2 : ℝ) ^ (k + 1 - n) - 1) * Stot := by
          have hterm : ∀ m ∈ Finset.range (k + 1 - n), vExt (n + m) = (2 : ℝ) ^ m * Stot := by
            intro m _
            have hnot : ¬ (n + m < n) := by omega
            have hsub : n + m - n = m := by omega
            simp [vExt, hnot, hsub]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
          have hgeom : ∀ M : ℕ, (∑ m ∈ Finset.range M, (2 : ℝ) ^ m) = (2 : ℝ) ^ M - 1 := by
            intro M
            induction M with
            | zero => simp
            | succ M ih =>
                rw [Finset.sum_range_succ, ih]
                ring
          rw [hgeom]
        have hrhs : vExt (k + 1) = (2 : ℝ) ^ (k + 1 - n) * Stot := by
          simp [vExt, hk1]
        rw [hsplit, hfirst, hsecond, hrhs]
        linarith
    rcases weakly_superincreasing_shifted_loneliness_infinite (s := sExt) hvExt_sup with ⟨t, ht⟩
    refine ⟨t, fun i ↦ ?_⟩
    have hi := ht i.1
    simp only [vExt, sExt, i.2, ↓reduceDIte] at hi
    exact hi

/-- **Corollary to Theorem 1 (Shifted Integer Superincreasing Loneliness on `[0, 1)`)**:
for any finite tuple of positive integers `v : Fin n → ℤ` satisfying `v_i ≥ ∑_{j < i} v_j` for
`i > 0` (in particular every strictly superincreasing integer sequence) and any real shifts
`s : Fin n → ℝ`, there exists `t ∈ [0, 1)` such that for every `i : Fin n`,
`distInt (v_i * t + s_i) ≥ (2√3 - 3) / 10 > 9 / 194 = (9 / 2) * (1 / 97)`. -/
theorem superincreasing_int_shifted_loneliness_finite {n : ℕ} {v : Fin n → ℤ} {s : Fin n → ℝ}
    (hv_pos : ∀ i : Fin n, 0 < v i)
    (hv_sup : ∀ i : Fin n, 0 < (i : ℕ) →
      (∑ j ∈ Finset.univ.filter (· < i), v j) ≤ v i) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ i : Fin n,
      superincreasingShiftedThreshold ≤ distInt ((v i : ℝ) * t + s i) ∧
        (9 : ℝ) / 194 < distInt ((v i : ℝ) * t + s i) := by
  have hv_pos_r : ∀ i : Fin n, 0 < (v i : ℝ) := fun i ↦ Int.cast_pos.mpr (hv_pos i)
  have hv_sup_r : ∀ i : Fin n, 0 < (i : ℕ) →
      (∑ j ∈ Finset.univ.filter (· < i), (v j : ℝ)) ≤ (v i : ℝ) := by
    intro i hi
    rw [← Int.cast_sum]
    exact Int.cast_le.mpr (hv_sup i hi)
  rcases weakly_superincreasing_shifted_loneliness_finite (s := s) hv_pos_r hv_sup_r with ⟨t₀, ht₀⟩
  refine ⟨Int.fract t₀, ⟨Int.fract_nonneg t₀, Int.fract_lt_one t₀⟩, fun i ↦ ?_⟩
  rw [distInt_int_mul_fract_add]
  exact ⟨ht₀ i, lt_of_lt_of_le superincreasingShiftedThreshold_gt_nine_over_194 (ht₀ i)⟩

/-- Infinite integer superincreasing shifted loneliness on `[0, 1)`, directly improving
Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`, Corollary 21.3(a)) from `1 / 97` to `(2√3 - 3) / 10 > 9 / 194`. -/
theorem superincreasing_int_shifted_loneliness_infinite {v : ℕ → ℤ} {s : ℕ → ℝ}
    (hv0 : 0 < v 0)
    (hv_sup : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), v j) ≤ v (k + 1)) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ,
      superincreasingShiftedThreshold ≤ distInt ((v k : ℝ) * t + s k) ∧
        (9 : ℝ) / 194 < distInt ((v k : ℝ) * t + s k) := by
  have hv_r : IsWeaklySuperincreasingReal (fun k ↦ (v k : ℝ)) := by
    refine ⟨Int.cast_pos.mpr hv0, fun k ↦ ?_⟩
    dsimp
    rw [← Int.cast_sum]
    exact Int.cast_le.mpr (hv_sup k)
  rcases weakly_superincreasing_shifted_loneliness_infinite (s := s) hv_r with ⟨t₀, ht₀⟩
  refine ⟨Int.fract t₀, ⟨Int.fract_nonneg t₀, Int.fract_lt_one t₀⟩, fun k ↦ ?_⟩
  rw [distInt_int_mul_fract_add]
  exact ⟨ht₀ k, lt_of_lt_of_le superincreasingShiftedThreshold_gt_nine_over_194 (ht₀ k)⟩

/-! ### Headline Theorem 2: Shifted `2`-lacunary and `λ > (1 + √5) / 2` lacunary loneliness -/

/-- Positive real `λ`-lacunary speed sequence: `v 0 > 0` and `v (k + 1) ≥ λ * v k` for all `k`. -/
def IsLacunaryReal (lam : ℝ) (v : ℕ → ℝ) : Prop :=
  0 < v 0 ∧ ∀ k : ℕ, lam * v k ≤ v (k + 1)

private lemma lacunary_term_pos {lam : ℝ} (hlam : 0 < lam) {v : ℕ → ℝ}
    (hv : IsLacunaryReal lam v) : ∀ k : ℕ, 0 < v k := by
  intro k
  induction k with
  | zero => exact hv.1
  | succ k ih => exact lt_of_lt_of_le (mul_pos hlam ih) (hv.2 k)

/-- Closed-form shifted loneliness threshold `(√2 - 1) / 4 ≈ 0.10355339` for `2`-lacunary positive
real speed sequences (`v_{k+1} ≥ 2 v_k`). -/
noncomputable def twoLacunaryShiftedThreshold : ℝ :=
  (Real.sqrt 2 - 1) / 4

private lemma sqrt_two_bounds : (7 : ℝ) / 5 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- `(√2 - 1) / 4 > 1 / 10` (improving Dubickas's ratio-`2` bound `1 / 81` by `8.39×`, and also
exceeding the `1 / 64` specialization of Rosenfeld–Shen's broader `C = 1` dyadic-block bound). -/
theorem twoLacunaryShiftedThreshold_gt_one_tenth :
    (1 : ℝ) / 10 < twoLacunaryShiftedThreshold := by
  unfold twoLacunaryShiftedThreshold
  linarith [sqrt_two_bounds.1]

/-- **Headline Theorem 2a (Infinite Shifted `2`-Lacunary Loneliness)**:
for every positive real `2`-lacunary sequence `v : ℕ → ℝ` (`v 0 > 0`, `v (k + 1) ≥ 2 * v k`) and
every sequence of real phase shifts `s : ℕ → ℝ`, there exists `t : ℝ` such that
`distInt (v k * t + s k) ≥ (√2 - 1) / 4 > 1 / 10` simultaneously for all `k : ℕ`. -/
theorem two_lacunary_shifted_loneliness_infinite {v s : ℕ → ℝ}
    (hv : IsLacunaryReal 2 v) :
    ∃ t : ℝ, ∀ k : ℕ, twoLacunaryShiftedThreshold ≤ distInt (v k * t + s k) := by
  set δ₀ := twoLacunaryShiftedThreshold
  set α₀ : ℝ := (Real.sqrt 2 + 1) / 4
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hrt2 := sqrt_two_bounds
  have hδ_pos : 0 < δ₀ := lt_trans (by norm_num) twoLacunaryShiftedThreshold_gt_one_tenth
  have hδ0 : 0 ≤ δ₀ := le_of_lt hδ_pos
  have hα0_pos : 0 < α₀ := by
    dsimp [α₀]
    linarith [hrt2.1]
  have hα0_ub : α₀ ≤ 1 - 2 * δ₀ := by
    dsimp [α₀, δ₀, twoLacunaryShiftedThreshold]
    linarith [hrt2.2]
  have hv_pos : ∀ k : ℕ, 0 < v k := lacunary_term_pos (by norm_num) hv
  set w : ℕ → ℝ := fun k ↦ α₀ / v k
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k ↦ div_nonneg (le_of_lt hα0_pos) (le_of_lt (hv_pos k))
  refine exists_shifted_lonely_time_of_advancement hw_nn
    (exists_base_validGoodInterval hv.1 hα0_ub) ?_
  intro k a b hcur
  have hv0_k : 0 < v k := hv_pos k
  have hv1_k : 0 < v (k + 1) := hv_pos (k + 1)
  have hv2_k : 0 < v (k + 2) := hv_pos (k + 2)
  set r₁ := v (k + 1) / v k
  set r₂ := v (k + 2) / v (k + 1)
  have hr1 : 2 ≤ r₁ := (le_div_iff₀ hv0_k).mpr (hv.2 k)
  have hr2 : 2 ≤ r₂ := (le_div_iff₀ hv1_k).mpr (hv.2 (k + 1))
  have hL_eq : v (k + 1) * w k = r₁ * α₀ := by
    dsimp [w, r₁]
    field_simp [ne_of_gt hv0_k]
  have hT1_eq : v (k + 1) * w (k + 1) = α₀ := by
    dsimp [w]
    field_simp [ne_of_gt hv1_k]
  have hT2_eq : v (k + 2) * w (k + 2) = α₀ := by
    dsimp [w]
    field_simp [ne_of_gt hv2_k]
  have hr1α_ge : 2 * α₀ ≤ r₁ * α₀ := mul_le_mul_of_nonneg_right hr1 (le_of_lt hα0_pos)
  have hbase_ge_one : 1 ≤ r₁ * α₀ - 2 * δ₀ := by
    have h2 : 2 * α₀ - 2 * δ₀ = 1 := by
      dsimp [α₀, δ₀, twoLacunaryShiftedThreshold]
      ring
    linarith
  refine one_or_two_step_advance hv1_k hv2_k hδ0 ?_ ?_ ?_ ?_ ?_ hcur
  · rw [hT1_eq]; exact hα0_ub
  · rw [hT2_eq]; exact hα0_ub
  · rw [hT1_eq, hL_eq]
    have h1 : α₀ < 1 := by
      dsimp [α₀]
      linarith [hrt2.2]
    linarith
  · rw [hT2_eq, hL_eq, hT1_eq]
    change α₀ ≤ r₂ * (r₁ * α₀ - α₀ - 2 * δ₀)
    have h1 : 1 - α₀ ≤ r₁ * α₀ - α₀ - 2 * δ₀ := by linarith
    have h1_nn : 0 ≤ 1 - α₀ := by
      dsimp [α₀]
      linarith [hrt2.2]
    have h2 : 2 * (1 - α₀) ≤ r₂ * (r₁ * α₀ - α₀ - 2 * δ₀) :=
      mul_le_mul hr2 h1 h1_nn (by linarith)
    have h3 : α₀ ≤ 2 * (1 - α₀) := by
      dsimp [α₀]
      linarith [hrt2.2]
    linarith
  · rw [hT2_eq, hL_eq]
    change 2 * α₀ + 2 * δ₀ - r₂ * (r₁ * α₀ - 2 * δ₀) / 2 ≤
      distInt (r₂ * (r₁ * α₀ + 2 * δ₀) / 2)
    set Y := r₂ * (r₁ * α₀ - 2 * δ₀) / 2
    set X := r₂ * (r₁ * α₀ + 2 * δ₀) / 2
    have h2αδ : 2 * α₀ + 2 * δ₀ = Real.sqrt 2 := by
      dsimp [α₀, δ₀, twoLacunaryShiftedThreshold]
      ring
    by_cases hneg_le : 2 * α₀ + 2 * δ₀ ≤ Y
    · exact le_trans (by linarith) (distInt_nonneg X)
    · have hneg : Y < 2 * α₀ + 2 * δ₀ := not_le.mp hneg_le
      have hr2_lt : r₂ < 2 * Real.sqrt 2 := by
        have hY_ge : r₂ / 2 ≤ Y := by
          dsimp [Y]
          have hmul := mul_le_mul_of_nonneg_left hbase_ge_one (by linarith : 0 ≤ r₂)
          linarith
        linarith
      have hXY : X = Y + 2 * r₂ * δ₀ := by
        dsimp [X, Y]
        ring
      have hdiff_lt : 2 * r₂ * δ₀ < 2 - Real.sqrt 2 := by
        have h1 : 2 * r₂ < 4 * Real.sqrt 2 := by linarith
        have hmul : (2 * r₂) * δ₀ < (4 * Real.sqrt 2) * δ₀ :=
          mul_lt_mul_of_pos_right h1 hδ_pos
        have heval : (4 * Real.sqrt 2) * δ₀ = 2 - Real.sqrt 2 := by
          dsimp [δ₀, twoLacunaryShiftedThreshold]
          nlinarith [hsq2]
        linarith
      have hX_ge_one : 1 ≤ X := by
        dsimp [X]
        have hsum_ge : 1 ≤ r₁ * α₀ + 2 * δ₀ := by linarith
        have hmul := mul_le_mul hr2 hsum_ge (by norm_num) (by linarith)
        linarith
      have hX_lt_two : X < 2 := by
        rw [hXY]
        linarith
      rw [distInt_of_mem_Ico_one_two hX_ge_one hX_lt_two]
      refine le_min ?_ ?_
      · have hXY_sum : X + Y = r₂ * r₁ * α₀ := by
          dsimp [X, Y]
          ring
        have hprod4 : 4 ≤ r₂ * r₁ := by nlinarith
        have hprod4α : 4 * α₀ ≤ (r₂ * r₁) * α₀ :=
          mul_le_mul_of_nonneg_right hprod4 (le_of_lt hα0_pos)
        have h4α : 4 * α₀ = 1 + Real.sqrt 2 := by
          dsimp [α₀]
          ring
        linarith
      · rw [hXY]
        linarith

private lemma extend_finite_lacunary {lam : ℝ} {n : ℕ}
    {v s : Fin n → ℝ} (hn : 0 < n)
    (hv0 : 0 < v ⟨0, hn⟩)
    (hv_lac : ∀ i : Fin n, (h : (i : ℕ) + 1 < n) → lam * v i ≤ v ⟨(i : ℕ) + 1, h⟩) :
    ∃ vExt sExt : ℕ → ℝ, IsLacunaryReal lam vExt ∧
      ∀ i : Fin n, vExt i.1 = v i ∧ sExt i.1 = s i := by
  have hn1 : n - 1 < n := by omega
  set vExt : ℕ → ℝ := fun k ↦
    if hk : k < n then v ⟨k, hk⟩ else lam ^ (k - (n - 1)) * v ⟨n - 1, hn1⟩
  set sExt : ℕ → ℝ := fun k ↦
    if hk : k < n then s ⟨k, hk⟩ else 0
  refine ⟨vExt, sExt, ⟨by simp [vExt, hn, hv0], fun k ↦ ?_⟩, fun i ↦ ?_⟩
  · by_cases hk1 : k + 1 < n
    · have hk : k < n := by omega
      simp only [vExt, hk, hk1, ↓reduceDIte]
      exact hv_lac ⟨k, hk⟩ hk1
    · by_cases hk : k < n
      · have hkeq : k = n - 1 := by omega
        have hsub : k + 1 - (n - 1) = 1 := by omega
        simp only [vExt, hk, hk1, ↓reduceDIte, hsub, pow_one]
        have hfin : (⟨k, hk⟩ : Fin n) = ⟨n - 1, hn1⟩ := Fin.ext hkeq
        rw [hfin]
      · have hsub : k + 1 - (n - 1) = (k - (n - 1)) + 1 := by omega
        simp only [vExt, hk, hk1, ↓reduceDIte, hsub, pow_succ']
        linarith
  · simp [vExt, sExt, i.2]

/-- Finite positive real `2`-lacunary shifted loneliness for arbitrary `n : ℕ`. -/
theorem two_lacunary_shifted_loneliness_finite {n : ℕ} {v s : Fin n → ℝ}
    (hv_pos : ∀ i : Fin n, 0 < v i)
    (hv_lac : ∀ i : Fin n, (h : (i : ℕ) + 1 < n) → 2 * v i ≤ v ⟨(i : ℕ) + 1, h⟩) :
    ∃ t : ℝ, ∀ i : Fin n, twoLacunaryShiftedThreshold ≤ distInt (v i * t + s i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun i ↦ Fin.elim0 i⟩
  · rcases extend_finite_lacunary (lam := 2) hn (hv_pos ⟨0, hn⟩) hv_lac with
      ⟨vExt, sExt, hvExt, hmatch⟩
    rcases two_lacunary_shifted_loneliness_infinite (s := sExt) hvExt with ⟨t, ht⟩
    refine ⟨t, fun i ↦ ?_⟩
    have hi := ht i.1
    rw [(hmatch i).1, (hmatch i).2] at hi
    exact hi

/-- Shifted integer `2`-lacunary loneliness on `[0, 1)`: every finite `2`-lacunary tuple of
positive integers and arbitrary real shifts achieves simultaneous torus distance at least
`(√2 - 1) / 4 > 1 / 10`. -/
theorem two_lacunary_int_shifted_loneliness_finite {n : ℕ} {v : Fin n → ℤ} {s : Fin n → ℝ}
    (hv_pos : ∀ i : Fin n, 0 < v i)
    (hv_lac : ∀ i : Fin n, (h : (i : ℕ) + 1 < n) → 2 * v i ≤ v ⟨(i : ℕ) + 1, h⟩) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ i : Fin n,
      twoLacunaryShiftedThreshold ≤ distInt ((v i : ℝ) * t + s i) ∧
        (1 : ℝ) / 10 < distInt ((v i : ℝ) * t + s i) := by
  have hv_pos_r : ∀ i : Fin n, 0 < (v i : ℝ) := fun i ↦ Int.cast_pos.mpr (hv_pos i)
  have hv_lac_r : ∀ i : Fin n, (h : (i : ℕ) + 1 < n) →
      2 * (v i : ℝ) ≤ (v ⟨(i : ℕ) + 1, h⟩ : ℝ) := by
    intro i h
    exact_mod_cast hv_lac i h
  rcases two_lacunary_shifted_loneliness_finite (s := s) hv_pos_r hv_lac_r with ⟨t₀, ht₀⟩
  refine ⟨Int.fract t₀, ⟨Int.fract_nonneg t₀, Int.fract_lt_one t₀⟩, fun i ↦ ?_⟩
  rw [distInt_int_mul_fract_add]
  exact ⟨ht₀ i, lt_of_lt_of_le twoLacunaryShiftedThreshold_gt_one_tenth (ht₀ i)⟩

end TruthMines.LonelyRunnerShiftedLacunary
