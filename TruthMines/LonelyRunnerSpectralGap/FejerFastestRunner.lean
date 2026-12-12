import TruthMines.LonelyRunnerSpectralGap.SupercriticalWeightSurplus
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

/-!
# Fastest-Runner Fejér Weight Elimination and Borderline Odd Signed Relations

By exploiting `fastest_runner_spectral_gap` (`|r| ≥ k - 1` on the fastest coordinate `x_{k-1}`),
this module constructs two classes of asymmetric trigonometric minorants that break the
`{-1, 0, 1}^k` Riesz-product optimality barrier of Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`,
Theorem 1.19(b) and Proposition 18.1):

1. **General-`k` Fejér Fastest-Runner Minorant (`fejerFastestPoly`, `∀ k = m + 1 ≥ 3`)**:
   `h_{k, N}(y) = 2 sin²(π y) F_N(k y)` is nonnegative, bounded above by `2 N`, bounded on
   `‖y‖ ≤ 1 / (k + 1)` by `2 / N` (and `O(1 / N)` on any `‖y‖ ≤ δ_{k-1} < 1 / k`), and has all
   cosine frequencies above `1` inside `{r ≥ k - 1}`. Consequently, the fastest runner's weight
   `tan²(π δ_{k-1})` is eliminated completely from the good-times criterion whenever
   `δ_{k-1} < 1 / k` (`fejer_fastest_runner_weight_elimination`), and an explicit positive
   Lebesgue measure bound holds at every finite `N` (`fejer_asymmetric_good_times_measure`).
2. **Unconditional `k ≥ 8` LRC-Threshold Odd Signed Relations (`lrc_threshold_odd_signed_relation`)**:
   Every `k = m + 1 ≥ 8` ordered positive integer speeds `0 < v₀ < ⋯ < v_m` with
   `MaxLonelinessAtMost v (1 / (k + 1))` satisfy an odd signed relation (`∃ c, IsOddSignedRelation v c`,
   with odd support `≤ 7` at `k = 8`), extending Yi–Gill–Kim–Bu Theorem 1.14 from `k ≥ 9` to
   `k ≥ 8`, improving Table 3 at `k = 8` from `|m|₁ ≤ 13` to `|m|₁ ≤ 7` (`±1` coefficients), and
   removing the support-`4` hypothesis of Corollary 18.4 at `k = 8`.
3. **Strengthened Odd-Relation Counting Bound (`fastest_runner_odd_relation_count_ge`, `∀ k ≥ 3`)**:
   Replaces `k tan²(π δ)` by `(k - 1) tan²(π δ)` in the odd signed-relation lower bound across all
   `k` with `δ < 1 / k` (including the arXiv-open regime `k ≥ 15` at `δ = 1 / (k + 1)`).
4. **Unconditional `k ≥ 10` Barely-Lonely Odd Signed Relations (`barely_lonely_odd_signed_relation`)**:
   At the critical boundary `k = 10, δ = 1 / 10 = 1 / k`, an exact rational degree-`11` Chebyshev
   sum-of-squares minorant `k10FastestPoly` supported on harmonics `{0, 1, 9, 10, 11}` proves that
   every `k ≥ 10` ordered positive integer speeds with `MaxLonelinessAtMost v (1 / k)` satisfy an
   odd signed relation, extending Yi–Gill–Kim–Bu Corollary 1.16(b) from `k ≥ 11` to `k ≥ 10` and
   removing the support-`4` hypothesis of Corollary 18.4 at `k = 10`.
-/

namespace TruthMines.LonelyRunnerSpectralGap

open scoped BigOperators
open MeasureTheory Set

/-! ### Elementary `sin θ ≤ θ` and rational `tan²` bounds via `π < 3.1416` -/

lemma sin_le_self_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : Real.sin θ ≤ θ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) θ, HasDerivAt Real.sin (Real.cos t) t :=
    fun t _ ↦ Real.hasDerivAt_sin t
  have hint_cos : IntervalIntegrable Real.cos volume 0 θ :=
    Real.continuous_cos.intervalIntegrable 0 θ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cos
  rw [Real.sin_zero, sub_zero] at hftc
  rw [← hftc]
  have hmono : (∫ t in (0 : ℝ)..θ, Real.cos t) ≤ ∫ _t in (0 : ℝ)..θ, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hθ hint_cos
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 θ)
      (fun t _ ↦ Real.cos_le_one t)
  simpa using hmono

lemma tan_sq_lt_inv_of_pi_div {D M : ℝ} (hD : 0 < D) (hM : 1 ≤ M)
    (hbound : (M + 1) * (3.1416 : ℝ) ^ 2 < D ^ 2) :
    M * Real.tan (Real.pi / D) ^ 2 < 1 := by
  let θ : ℝ := Real.pi / D
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hD
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hθ_sq : θ ^ 2 < 1 / (M + 1) := by
    dsimp [θ]
    rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hD) (by linarith)]
    have hpi_sq : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hpi_lt (le_of_lt Real.pi_pos) (by decide)
    nlinarith
  have hsin_nn : 0 ≤ Real.sin θ := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ_pos)
    have hD_ge2 : (2 : ℝ) < D := by nlinarith
    have h1 : Real.pi / D ≤ Real.pi / 1 := by
      rw [div_le_div_iff₀ hD zero_lt_one]
      nlinarith [Real.pi_pos]
    dsimp [θ]; linarith
  have hsin_le : Real.sin θ ≤ θ := sin_le_self_of_nonneg (le_of_lt hθ_pos)
  have hsin_sq : Real.sin θ ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hsin_nn hsin_le 2
  have hsin_sq_lt : Real.sin θ ^ 2 < 1 / (M + 1) := lt_of_le_of_lt hsin_sq hθ_sq
  have hcos_sq : M / (M + 1) < Real.cos θ ^ 2 := by
    have hid : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq θ
    have h1 : 1 - 1 / (M + 1) = M / (M + 1) := by
      field_simp [show M + 1 ≠ 0 by linarith]
      ring
    linarith
  have hcos_sq_pos : 0 < Real.cos θ ^ 2 := lt_trans (by positivity) hcos_sq
  rw [Real.tan_eq_sin_div_cos, div_pow]
  change M * (Real.sin θ ^ 2 / Real.cos θ ^ 2) < 1
  rw [mul_div_assoc', div_lt_one hcos_sq_pos]
  have hM_mul : M * (1 / (M + 1)) = M / (M + 1) := by ring
  nlinarith

lemma mul_tan_sq_pi_div_succ_succ_lt_one {m : ℕ} (hm : 7 ≤ m) :
    (m : ℝ) * Real.tan (Real.pi / ((m + 2 : ℕ) : ℝ)) ^ 2 < 1 := by
  have hmR : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  apply tan_sq_lt_inv_of_pi_div (by positivity) (by linarith)
  push_cast
  nlinarith

lemma mul_tan_sq_pi_div_self_lt_one {k : ℕ} (hk : 11 ≤ k) :
    (k : ℝ) * Real.tan (Real.pi / (k : ℝ)) ^ 2 < 1 := by
  have hkR : (11 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  apply tan_sq_lt_inv_of_pi_div (by positivity) (by linarith)
  nlinarith

/-! ### Fejér cosine kernel and fastest-runner minorant `fejerFastestPoly` -/

/-- Classical Fejér cosine sum `F_N(u) = 1 + 2 ∑_{j=1}^{N-1} (1 - j / N) cos(2π j u)`. -/
noncomputable def fejerCosSum (N : ℕ) (u : ℝ) : ℝ :=
  1 + 2 * ∑ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * u)

private lemma dirichlet_mul_sin (n : ℕ) (u : ℝ) :
    (1 + 2 * ∑ j ∈ Finset.Ico 1 (n + 1), Real.cos (2 * Real.pi * (j : ℝ) * u)) *
      Real.sin (Real.pi * u) =
    Real.sin ((2 * (n : ℝ) + 1) * Real.pi * u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
    have hstep :
        2 * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u) * Real.sin (Real.pi * u) =
          Real.sin ((2 * ((n + 1 : ℕ) : ℝ) + 1) * Real.pi * u) -
            Real.sin ((2 * (n : ℝ) + 1) * Real.pi * u) := by
      have hp : (2 * ((n + 1 : ℕ) : ℝ) + 1) * Real.pi * u =
          2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u + Real.pi * u := by push_cast; ring
      have hm : (2 * (n : ℝ) + 1) * Real.pi * u =
          2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u - Real.pi * u := by push_cast; ring
      rw [hp, hm, Real.sin_add, Real.sin_sub]
      ring
    calc
      (1 + 2 * ((∑ j ∈ Finset.Ico 1 (n + 1), Real.cos (2 * Real.pi * (j : ℝ) * u)) +
          Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u))) * Real.sin (Real.pi * u)
        = (1 + 2 * ∑ j ∈ Finset.Ico 1 (n + 1), Real.cos (2 * Real.pi * (j : ℝ) * u)) *
            Real.sin (Real.pi * u) +
          2 * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u) * Real.sin (Real.pi * u) := by ring
      _ = Real.sin ((2 * ((n + 1 : ℕ) : ℝ) + 1) * Real.pi * u) := by rw [ih, hstep]; ring

private lemma unnormalized_fejer_mul_sin_sq (N : ℕ) (u : ℝ) :
    ((N : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 N,
      ((N : ℝ) - (j : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * u)) *
      Real.sin (Real.pi * u) ^ 2 =
    Real.sin ((N : ℝ) * Real.pi * u) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN0 : N = 0
    · subst hN0; simp
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      rw [Finset.sum_Ico_succ_top hN1]
      have hsplit_sum :
          (∑ j ∈ Finset.Ico 1 N,
            (((N + 1 : ℕ) : ℝ) - (j : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * u)) +
            (((N + 1 : ℕ) : ℝ) - (N : ℝ)) * Real.cos (2 * Real.pi * (N : ℝ) * u) =
          (∑ j ∈ Finset.Ico 1 N,
            ((N : ℝ) - (j : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * u)) +
          (∑ j ∈ Finset.Ico 1 (N + 1), Real.cos (2 * Real.pi * (j : ℝ) * u)) := by
        rw [Finset.sum_Ico_succ_top hN1, ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
        · push_cast; ring
      have hdiff_sin_sq :
          Real.sin (((N + 1 : ℕ) : ℝ) * Real.pi * u) ^ 2 -
            Real.sin ((N : ℝ) * Real.pi * u) ^ 2 =
          Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u) * Real.sin (Real.pi * u) := by
        have hp : (2 * (N : ℝ) + 1) * Real.pi * u =
            ((N + 1 : ℕ) : ℝ) * Real.pi * u + (N : ℝ) * Real.pi * u := by push_cast; ring
        have hm : Real.pi * u =
            ((N + 1 : ℕ) : ℝ) * Real.pi * u - (N : ℝ) * Real.pi * u := by push_cast; ring
        rw [hp, hm, Real.sin_add, Real.sin_sub]
        linear_combination
          Real.sin ((N : ℝ) * Real.pi * u) ^ 2 *
            Real.sin_sq_add_cos_sq (((N + 1 : ℕ) : ℝ) * Real.pi * u) -
          Real.sin (((N + 1 : ℕ) : ℝ) * Real.pi * u) ^ 2 *
            Real.sin_sq_add_cos_sq ((N : ℝ) * Real.pi * u)
      rw [hsplit_sum]
      calc
        (((N + 1 : ℕ) : ℝ) + 2 *
            ((∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * u)) +
             (∑ j ∈ Finset.Ico 1 (N + 1), Real.cos (2 * Real.pi * (j : ℝ) * u)))) *
            Real.sin (Real.pi * u) ^ 2
          = ((N : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 N,
              ((N : ℝ) - (j : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * u)) *
              Real.sin (Real.pi * u) ^ 2 +
            ((1 + 2 * ∑ j ∈ Finset.Ico 1 (N + 1), Real.cos (2 * Real.pi * (j : ℝ) * u)) *
              Real.sin (Real.pi * u)) * Real.sin (Real.pi * u) := by push_cast; ring
        _ = Real.sin ((N : ℝ) * Real.pi * u) ^ 2 +
            Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u) * Real.sin (Real.pi * u) := by
              rw [ih, dirichlet_mul_sin]
        _ = Real.sin (((N + 1 : ℕ) : ℝ) * Real.pi * u) ^ 2 := by linarith

/-- Exact closed-form Fejér kernel identity `F_N(u) sin²(π u) = (1 / N) sin²(N π u)`. -/
theorem fejerCosSum_mul_sin_sq {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    fejerCosSum N u * Real.sin (Real.pi * u) ^ 2 =
      (1 / (N : ℝ)) * Real.sin ((N : ℝ) * Real.pi * u) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hscale :
      (N : ℝ) * fejerCosSum N u =
        (N : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 N,
          ((N : ℝ) - (j : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * u) := by
    unfold fejerCosSum
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (N : ℝ) 2, mul_assoc, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hN_ne]
  have hid := unnormalized_fejer_mul_sin_sq N u
  rw [← hscale] at hid
  calc
    fejerCosSum N u * Real.sin (Real.pi * u) ^ 2
      = (1 / (N : ℝ)) * ((N : ℝ) * fejerCosSum N u * Real.sin (Real.pi * u) ^ 2) := by
          field_simp [hN_ne]
    _ = (1 / (N : ℝ)) * Real.sin ((N : ℝ) * Real.pi * u) ^ 2 := by rw [hid]

private lemma cos_two_pi_nat_mul_eq_one_of_sin_pi_eq_zero {u : ℝ}
    (hsin : Real.sin (Real.pi * u) = 0) (j : ℕ) :
    Real.cos (2 * Real.pi * (j : ℝ) * u) = 1 := by
  have hcos1 : Real.cos (2 * Real.pi * u) = 1 := by
    have h1 := sin_sq_pi_eq_half_sub_cos u
    rw [hsin] at h1
    linarith
  have hsin1 : Real.sin (2 * Real.pi * u) = 0 := by
    have harg : 2 * Real.pi * u = 2 * (Real.pi * u) := by ring
    rw [harg, Real.sin_two_mul, hsin]
    ring
  induction j with
  | zero => simp
  | succ j ih =>
    have harg : 2 * Real.pi * ((j + 1 : ℕ) : ℝ) * u =
        2 * Real.pi * (j : ℝ) * u + 2 * Real.pi * u := by push_cast; ring
    rw [harg, Real.cos_add, ih, hcos1, hsin1]
    ring

lemma fejerCosSum_nonneg {N : ℕ} (hN : 1 ≤ N) (u : ℝ) : 0 ≤ fejerCosSum N u := by
  by_cases hsin : Real.sin (Real.pi * u) = 0
  · unfold fejerCosSum
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    refine add_nonneg zero_le_one (mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj ↦ ?_))
    rw [cos_two_pi_nat_mul_eq_one_of_sin_pi_eq_zero hsin j, mul_one]
    have hj_lt : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt (Finset.mem_Ico.mp hj).2)
    have hdiv : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hj_lt
    linarith
  · have hsin_sq_pos : 0 < Real.sin (Real.pi * u) ^ 2 := sq_pos_of_ne_zero hsin
    have hprod_nn : 0 ≤ fejerCosSum N u * Real.sin (Real.pi * u) ^ 2 := by
      rw [fejerCosSum_mul_sin_sq hN u]
      positivity
    exact nonneg_of_mul_nonneg_left hprod_nn hsin_sq_pos

lemma fejerCosSum_le_nat {N : ℕ} (hN : 1 ≤ N) (u : ℝ) : fejerCosSum N u ≤ (N : ℝ) := by
  unfold fejerCosSum
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hterm : ∀ j ∈ Finset.Ico 1 N,
      (1 - (j : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * u) ≤ 1 - (j : ℝ) / (N : ℝ) := by
    intro j hj
    have hj_lt : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt (Finset.mem_Ico.mp hj).2)
    have hcoeff_nn : 0 ≤ 1 - (j : ℝ) / (N : ℝ) := by
      have hdiv : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hj_lt
      linarith
    calc
      (1 - (j : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * u)
        ≤ (1 - (j : ℝ) / (N : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) hcoeff_nn
      _ = 1 - (j : ℝ) / (N : ℝ) := mul_one _
  have hsum_le :
      (∑ j ∈ Finset.Ico 1 N,
        (1 - (j : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * u)) ≤
      ∑ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / (N : ℝ)) :=
    Finset.sum_le_sum hterm
  have harith : 1 + 2 * (∑ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / (N : ℝ))) = (N : ℝ) := by
    have hnat : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) + 2 * (∑ j ∈ Finset.Ico 1 n, ((n : ℝ) - (j : ℝ))) = (n : ℝ) ^ 2 := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ihn =>
        by_cases hn0 : n = 0
        · subst hn0; simp
        · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
          rw [Finset.sum_Ico_succ_top hn1]
          have hshift :
              (∑ j ∈ Finset.Ico 1 n, (((n + 1 : ℕ) : ℝ) - (j : ℝ))) =
                (∑ j ∈ Finset.Ico 1 n, ((n : ℝ) - (j : ℝ))) + ((n : ℝ) - 1) := by
            have hones : (∑ _j ∈ Finset.Ico 1 n, (1 : ℝ)) = (n : ℝ) - 1 := by
              have hcard : (Finset.Ico 1 n).card = n - 1 := Nat.card_Ico 1 n
              rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_sub hn1, Nat.cast_one]
            rw [← hones, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
          rw [hshift]
          have prev := ihn hn1
          push_cast
          linarith
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hmulN :
        (N : ℝ) * (1 + 2 * ∑ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / (N : ℝ))) = (N : ℝ) ^ 2 := by
      have hrew :
          (N : ℝ) * (1 + 2 * ∑ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / (N : ℝ))) =
            (N : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) := by
        rw [mul_add, mul_one, ← mul_assoc, mul_comm (N : ℝ) 2, mul_assoc, Finset.mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ by field_simp [hN_ne]
      rw [hrew]
      exact hnat N hN
    nlinarith
  linarith

/-- Fastest-runner Fejér trigonometric minorant `h_{k, N}(y) = 2 sin²(π y) F_N(k y)`. -/
noncomputable def fejerFastestPoly (k N : ℕ) (y : ℝ) : ℝ :=
  2 * Real.sin (Real.pi * y) ^ 2 * fejerCosSum N ((k : ℝ) * y)

lemma continuous_fejerFastestPoly (k N : ℕ) : Continuous (fejerFastestPoly k N) := by
  have hsum : Continuous (fun y : ℝ ↦ ∑ j ∈ Finset.Ico 1 N,
      (1 - (j : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * ((k : ℝ) * y))) :=
    continuous_finsetSum (Finset.Ico 1 N) fun j _ ↦
      (Real.continuous_cos.comp
        ((continuous_id.const_mul (k : ℝ)).const_mul (2 * Real.pi * (j : ℝ)))).const_mul _
  have hfejer : Continuous (fun y : ℝ ↦ fejerCosSum N ((k : ℝ) * y)) := by
    have heq : (fun y : ℝ ↦ fejerCosSum N ((k : ℝ) * y)) = fun y ↦
        1 + 2 * ∑ j ∈ Finset.Ico 1 N,
          (1 - (j : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * ((k : ℝ) * y)) := rfl
    rw [heq]
    exact (hsum.const_mul 2).const_add 1
  have hsin : Continuous (fun y : ℝ ↦ 2 * Real.sin (Real.pi * y) ^ 2) :=
    ((Real.continuous_sin.comp (continuous_id.const_mul Real.pi)).pow 2).const_mul 2
  exact hsin.mul hfejer

lemma fejerFastestPoly_nonneg {k N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    0 ≤ fejerFastestPoly k N y := by
  unfold fejerFastestPoly
  exact mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (fejerCosSum_nonneg hN _)

lemma fejerFastestPoly_le_two_mul_nat {k N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    fejerFastestPoly k N y ≤ 2 * (N : ℝ) := by
  unfold fejerFastestPoly
  have h1 : 2 * Real.sin (Real.pi * y) ^ 2 ≤ 2 := by linarith [Real.sin_sq_le_one (Real.pi * y)]
  have h2 : fejerCosSum N ((k : ℝ) * y) ≤ (N : ℝ) := fejerCosSum_le_nat hN _
  have h3 : 0 ≤ fejerCosSum N ((k : ℝ) * y) := fejerCosSum_nonneg hN _
  calc
    2 * Real.sin (Real.pi * y) ^ 2 * fejerCosSum N ((k : ℝ) * y)
      ≤ 2 * fejerCosSum N ((k : ℝ) * y) := mul_le_mul_of_nonneg_right h1 h3
    _ ≤ 2 * (N : ℝ) := mul_le_mul_of_nonneg_left h2 zero_le_two

lemma fejerFastestPoly_eq_distInt (k N : ℕ) (y : ℝ) :
    fejerFastestPoly k N y = fejerFastestPoly k N (distInt y) := by
  unfold fejerFastestPoly fejerCosSum
  rw [sin_sq_pi_eq_sin_sq_pi_distInt y]
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have h1 : 2 * Real.pi * (j : ℝ) * ((k : ℝ) * y) =
      2 * Real.pi * (((j * k : ℕ) : ℝ)) * y := by push_cast; ring
  have h2 : 2 * Real.pi * (j : ℝ) * ((k : ℝ) * distInt y) =
      2 * Real.pi * (((j * k : ℕ) : ℝ)) * distInt y := by push_cast; ring
  rw [h1, h2]
  exact cos_two_pi_nat_mul_eq_distInt (j * k) y

/-- Sharp LRC-threshold bound: for `1 ≤ k`, `1 ≤ N`, and `distInt y ≤ 1 / (k + 1)`,
`fejerFastestPoly k N y ≤ 2 / N`. -/
theorem fejerFastestPoly_le_two_div_of_distInt_le_inv_succ {k N : ℕ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) {y : ℝ} (hy : distInt y ≤ 1 / ((k + 1 : ℕ) : ℝ)) :
    fejerFastestPoly k N y ≤ 2 / (N : ℝ) := by
  rw [fejerFastestPoly_eq_distInt]
  let t : ℝ := distInt y
  have ht0 : 0 ≤ t := distInt_nonneg y
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have ht_mul : t * ((k + 1 : ℕ) : ℝ) ≤ 1 := (le_div_iff₀ hkp1_pos).mp hy
  by_cases ht_eq0 : t = 0
  · change fejerFastestPoly k N t ≤ 2 / (N : ℝ)
    rw [ht_eq0]
    unfold fejerFastestPoly
    simp only [mul_zero, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]
    positivity
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq0)
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsin_t_nn : 0 ≤ Real.sin (Real.pi * t) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
      have ht_le1 : t ≤ 1 := by
        have h2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      nlinarith [Real.pi_pos]
    have hsin_le_sin_kt : Real.sin (Real.pi * t) ≤ Real.sin ((k : ℝ) * Real.pi * t) := by
      by_cases hhalf : (k : ℝ) * t ≤ 1 / 2
      · apply Real.sin_le_sin_of_le_of_le_pi_div_two
        · nlinarith [Real.pi_pos]
        · nlinarith [Real.pi_pos]
        · nlinarith [Real.pi_pos, mul_pos Real.pi_pos ht_pos]
      · have hgt : 1 / 2 < (k : ℝ) * t := not_le.mp hhalf
        rw [← Real.sin_pi_sub ((k : ℝ) * Real.pi * t)]
        apply Real.sin_le_sin_of_le_of_le_pi_div_two
        · nlinarith [Real.pi_pos]
        · nlinarith [Real.pi_pos]
        · have hkp1 : t * ((k + 1 : ℕ) : ℝ) = (k : ℝ) * t + t := by push_cast; ring
          nlinarith [Real.pi_pos]
    have hsin_kt_pos : 0 < Real.sin ((k : ℝ) * Real.pi * t) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      have hkp1 : t * ((k + 1 : ℕ) : ℝ) = (k : ℝ) * t + t := by push_cast; ring
      nlinarith [Real.pi_pos]
    have hsin_sq_le : Real.sin (Real.pi * t) ^ 2 ≤ Real.sin ((k : ℝ) * Real.pi * t) ^ 2 :=
      pow_le_pow_left₀ hsin_t_nn hsin_le_sin_kt 2
    have hprod :
        fejerFastestPoly k N t * Real.sin ((k : ℝ) * Real.pi * t) ^ 2 ≤
          (2 / (N : ℝ)) * Real.sin ((k : ℝ) * Real.pi * t) ^ 2 := by
      unfold fejerFastestPoly
      have hid := fejerCosSum_mul_sin_sq hN ((k : ℝ) * t)
      have harg : Real.pi * ((k : ℝ) * t) = (k : ℝ) * Real.pi * t := by ring
      have hargN : (N : ℝ) * Real.pi * ((k : ℝ) * t) = (N : ℝ) * (k : ℝ) * Real.pi * t := by ring
      rw [harg, hargN] at hid
      calc
        2 * Real.sin (Real.pi * t) ^ 2 * fejerCosSum N ((k : ℝ) * t) *
            Real.sin ((k : ℝ) * Real.pi * t) ^ 2
          = 2 * Real.sin (Real.pi * t) ^ 2 *
              (fejerCosSum N ((k : ℝ) * t) * Real.sin ((k : ℝ) * Real.pi * t) ^ 2) := by ring
        _ = (2 / (N : ℝ)) * Real.sin (Real.pi * t) ^ 2 *
              Real.sin ((N : ℝ) * (k : ℝ) * Real.pi * t) ^ 2 := by rw [hid]; ring
        _ ≤ (2 / (N : ℝ)) * Real.sin (Real.pi * t) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (by positivity)
        _ = (2 / (N : ℝ)) * Real.sin (Real.pi * t) ^ 2 := mul_one _
        _ ≤ (2 / (N : ℝ)) * Real.sin ((k : ℝ) * Real.pi * t) ^ 2 :=
            mul_le_mul_of_nonneg_left hsin_sq_le (by positivity)
    exact le_of_mul_le_mul_right hprod (sq_pos_of_pos hsin_kt_pos)

/-- General sub-`1 / k` bound: for any `δ_last < 1 / k` and `distInt y ≤ δ_last`,
`fejerFastestPoly k N y ≤ max (2 / N) (2 / (N * sin(k π δ_last)²))`, vanishing at rate `O(1 / N)`. -/
theorem fejerFastestPoly_le_of_distInt_le_lt_inv {k N : ℕ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) {δ_last y : ℝ}
    (hδ_lt : δ_last < 1 / (k : ℝ)) (hy : distInt y ≤ δ_last) :
    fejerFastestPoly k N y ≤
      max (2 / (N : ℝ)) (2 / ((N : ℝ) * Real.sin ((k : ℝ) * Real.pi * δ_last) ^ 2)) := by
  by_cases hsmall : distInt y ≤ 1 / ((k + 1 : ℕ) : ℝ)
  · exact le_trans (fejerFastestPoly_le_two_div_of_distInt_le_inv_succ hk hN hsmall)
      (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [fejerFastestPoly_eq_distInt]
    let t : ℝ := distInt y
    have ht_gt : 1 / ((k + 1 : ℕ) : ℝ) < t := not_le.mp hsmall
    have ht_le_δ : t ≤ δ_last := hy
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hδ_mul_lt1 : δ_last * (k : ℝ) < 1 := (lt_div_iff₀ hk_pos).mp hδ_lt
    have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have ht_pos : 0 < t := lt_trans (div_pos zero_lt_one hkp1_pos) ht_gt
    have hδ_pos : 0 < δ_last := lt_of_lt_of_le ht_pos ht_le_δ
    have hkt_gt_half : 1 / 2 ≤ (k : ℝ) * t := by
      have h1 : 1 < t * ((k + 1 : ℕ) : ℝ) := (div_lt_iff₀ hkp1_pos).mp ht_gt
      have h2 : t * ((k + 1 : ℕ) : ℝ) ≤ 2 * ((k : ℝ) * t) := by
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        nlinarith
      linarith
    have hsin_δ_pos : 0 < Real.sin ((k : ℝ) * Real.pi * δ_last) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      nlinarith [Real.pi_pos]
    have hsin_δ_le_t :
        Real.sin ((k : ℝ) * Real.pi * δ_last) ≤ Real.sin ((k : ℝ) * Real.pi * t) := by
      rw [← Real.sin_pi_sub ((k : ℝ) * Real.pi * δ_last),
        ← Real.sin_pi_sub ((k : ℝ) * Real.pi * t)]
      have hkπ_le : (k : ℝ) * Real.pi * t ≤ (k : ℝ) * Real.pi * δ_last :=
        mul_le_mul_of_nonneg_left ht_le_δ (by positivity)
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
      · linarith
    have hsin_sq_ge :
        Real.sin ((k : ℝ) * Real.pi * δ_last) ^ 2 ≤ Real.sin ((k : ℝ) * Real.pi * t) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hsin_δ_pos) hsin_δ_le_t 2
    have hprod :
        fejerFastestPoly k N t * Real.sin ((k : ℝ) * Real.pi * δ_last) ^ 2 ≤ 2 / (N : ℝ) := by
      calc
        fejerFastestPoly k N t * Real.sin ((k : ℝ) * Real.pi * δ_last) ^ 2
          ≤ fejerFastestPoly k N t * Real.sin ((k : ℝ) * Real.pi * t) ^ 2 :=
            mul_le_mul_of_nonneg_left hsin_sq_ge (fejerFastestPoly_nonneg hN t)
        _ = 2 * Real.sin (Real.pi * t) ^ 2 *
              (fejerCosSum N ((k : ℝ) * t) * Real.sin (Real.pi * ((k : ℝ) * t)) ^ 2) := by
            unfold fejerFastestPoly
            have harg : Real.pi * ((k : ℝ) * t) = (k : ℝ) * Real.pi * t := by ring
            rw [harg]; ring
        _ = (2 / (N : ℝ)) * Real.sin (Real.pi * t) ^ 2 *
              Real.sin ((N : ℝ) * Real.pi * ((k : ℝ) * t)) ^ 2 := by
            rw [fejerCosSum_mul_sin_sq hN ((k : ℝ) * t)]; ring
        _ ≤ (2 / (N : ℝ)) * 1 * 1 := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (by positivity))
              (Real.sin_sq_le_one _) (sq_nonneg _) (by positivity)
        _ = 2 / (N : ℝ) := by ring
    have hden_pos : 0 < Real.sin ((k : ℝ) * Real.pi * δ_last) ^ 2 := sq_pos_of_pos hsin_δ_pos
    rw [← div_div]
    exact (le_div_iff₀ hden_pos).mpr hprod

/-! ### Harmonic decomposition of `fejerFastestPoly (m + 1) N` into `{0, 1} ∪ {r ≥ m}` -/

/-- Disjoint 3-element harmonic triple `{j(m+1) - 1, j(m+1), j(m+1) + 1}` for `j ≥ 1`. -/
def fejerTriple (m j : ℕ) : Finset ℤ :=
  {(j : ℤ) * ((m + 1 : ℕ) : ℤ) - 1, (j : ℤ) * ((m + 1 : ℕ) : ℤ), (j : ℤ) * ((m + 1 : ℕ) : ℤ) + 1}

/-- High-frequency support of `fejerFastestPoly (m + 1) N`. -/
def fejerHighModes (m N : ℕ) : Finset ℤ :=
  (Finset.Ico 1 N).biUnion (fejerTriple m)

/-- High-frequency cosine coefficients of `fejerFastestPoly (m + 1) N` for `m ≥ 2`. -/
noncomputable def fejerHighCoeff (m N : ℕ) (r : ℤ) : ℝ :=
  let kZ : ℤ := ((m + 1 : ℕ) : ℤ)
  let jZ : ℤ := (r + 1) / kZ
  let rem : ℤ := (r + 1) % kZ
  if rem = 0 then -(1 - (jZ : ℝ) / (N : ℝ))
  else if rem = 1 then 2 * (1 - (jZ : ℝ) / (N : ℝ))
  else if rem = 2 then -(1 - (jZ : ℝ) / (N : ℝ))
  else 0

lemma fejerHighModes_ge_m {m N : ℕ} (hm : 2 ≤ m) {r : ℤ} (hr : r ∈ fejerHighModes m N) :
    (m : ℤ) ≤ |r| := by
  unfold fejerHighModes fejerTriple at hr
  rcases Finset.mem_biUnion.mp hr with ⟨j, hj, hrj⟩
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrj
  have hge : (m : ℤ) ≤ r := by
    rcases hrj with rfl | rfl | rfl
    · have hprod : ((m + 1 : ℕ) : ℤ) ≤ (j : ℤ) * ((m + 1 : ℕ) : ℤ) := by
        simpa using Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hj1 : (1 : ℤ) ≤ (j : ℤ)) (by omega : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ))
      omega
    · have hprod : ((m + 1 : ℕ) : ℤ) ≤ (j : ℤ) * ((m + 1 : ℕ) : ℤ) := by
        simpa using Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hj1 : (1 : ℤ) ≤ (j : ℤ)) (by omega : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ))
      omega
    · have hprod : ((m + 1 : ℕ) : ℤ) ≤ (j : ℤ) * ((m + 1 : ℕ) : ℤ) := by
        simpa using Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hj1 : (1 : ℤ) ≤ (j : ℤ)) (by omega : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ))
      omega
  exact le_trans hge (le_abs_self r)

lemma fejerFastestPoly_eq_high_sum {m N : ℕ} (hm : 2 ≤ m) (y : ℝ) :
    fejerFastestPoly (m + 1) N y =
      1 + (-1 : ℝ) * Real.cos (2 * Real.pi * y) +
        ∑ r ∈ fejerHighModes m N, fejerHighCoeff m N r * Real.cos (2 * Real.pi * (r : ℝ) * y) := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 1 N) : Set ℕ) (fejerTriple m) := by
    intro j₁ _ j₂ _ hne
    change Disjoint (fejerTriple m j₁) (fejerTriple m j₂)
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    unfold fejerTriple at hr₁ hr₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
    have hkZ : (3 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
    have hdiff_lt : |((j₁ : ℤ) - (j₂ : ℤ)) * ((m + 1 : ℕ) : ℤ)| ≤ 2 := by
      rw [sub_mul, abs_le]
      rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with h2 | h2 | h2 <;> constructor <;> omega
    have hge3 : (3 : ℤ) ≤ |((j₁ : ℤ) - (j₂ : ℤ)) * ((m + 1 : ℕ) : ℤ)| := by
      rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < ((m + 1 : ℕ) : ℤ))]
      have habs1 : (1 : ℤ) ≤ |(j₁ : ℤ) - (j₂ : ℤ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j₁ : ℤ) < (j₂ : ℤ) := by exact_mod_cast hlt
          rw [abs_of_neg (by omega)]; omega
        · have : (j₂ : ℤ) < (j₁ : ℤ) := by exact_mod_cast hgt
          rw [abs_of_pos (by omega)]; omega
      nlinarith
    omega
  unfold fejerHighModes
  rw [Finset.sum_biUnion hdisj]
  unfold fejerFastestPoly fejerCosSum
  have h2sin : 2 * Real.sin (Real.pi * y) ^ 2 = 1 - Real.cos (2 * Real.pi * y) := by
    rw [sin_sq_pi_eq_half_sub_cos y]
    ring
  rw [h2sin, mul_add, mul_one]
  have hlhs_split :
      1 - Real.cos (2 * Real.pi * y) +
        (1 - Real.cos (2 * Real.pi * y)) *
          (2 * ∑ j ∈ Finset.Ico 1 N,
            (1 - (j : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * (((m + 1 : ℕ) : ℝ) * y))) =
      1 + (-1 : ℝ) * Real.cos (2 * Real.pi * y) +
        ∑ j ∈ Finset.Ico 1 N,
          (1 - (j : ℝ) / (N : ℝ)) *
            (2 * (1 - Real.cos (2 * Real.pi * y)) *
              Real.cos (2 * Real.pi * (j : ℝ) * (((m + 1 : ℕ) : ℝ) * y))) := by
    have hmul :
        (1 - Real.cos (2 * Real.pi * y)) *
          (2 * ∑ j ∈ Finset.Ico 1 N,
            (1 - (j : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * (((m + 1 : ℕ) : ℝ) * y))) =
        ∑ j ∈ Finset.Ico 1 N,
          (1 - (j : ℝ) / (N : ℝ)) *
            (2 * (1 - Real.cos (2 * Real.pi * y)) *
              Real.cos (2 * Real.pi * (j : ℝ) * (((m + 1 : ℕ) : ℝ) * y))) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  rw [hlhs_split]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold fejerTriple
  let kZ : ℤ := ((m + 1 : ℕ) : ℤ)
  let r₀ : ℤ := (j : ℤ) * kZ - 1
  let r₁ : ℤ := (j : ℤ) * kZ
  let r₂ : ℤ := (j : ℤ) * kZ + 1
  have hne01 : r₀ ≠ r₁ := by dsimp [r₀, r₁]; omega
  have hne02 : r₀ ≠ r₂ := by dsimp [r₀, r₂]; omega
  have hne12 : r₁ ≠ r₂ := by dsimp [r₁, r₂]; omega
  change (1 - (j : ℝ) / (N : ℝ)) *
      (2 * (1 - Real.cos (2 * Real.pi * y)) *
        Real.cos (2 * Real.pi * (j : ℝ) * (((m + 1 : ℕ) : ℝ) * y))) =
    ∑ r ∈ ({r₀, r₁, r₂} : Finset ℤ), fejerHighCoeff m N r * Real.cos (2 * Real.pi * (r : ℝ) * y)
  have hnot0 : r₀ ∉ ({r₁, r₂} : Finset ℤ) := by simp [hne01, hne02]
  have hnot1 : r₁ ∉ ({r₂} : Finset ℤ) := by simp [hne12]
  rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_singleton]
  have hkZ_ge3 : (3 : ℤ) ≤ kZ := by dsimp [kZ]; omega
  have hc0 : fejerHighCoeff m N r₀ = -(1 - (j : ℝ) / (N : ℝ)) := by
    unfold fejerHighCoeff
    change (let jZ := (r₀ + 1) / kZ; let rem := (r₀ + 1) % kZ;
      if rem = 0 then -(1 - (jZ : ℝ) / (N : ℝ))
      else if rem = 1 then 2 * (1 - (jZ : ℝ) / (N : ℝ))
      else if rem = 2 then -(1 - (jZ : ℝ) / (N : ℝ)) else 0) = _
    have hrem : (r₀ + 1) % kZ = 0 := by
      dsimp [r₀]; simp [Int.mul_emod_left]
    have hdiv : (r₀ + 1) / kZ = (j : ℤ) := by
      dsimp [r₀]; simp [Int.mul_ediv_cancel _ (by omega : kZ ≠ 0)]
    simp [hrem, hdiv]
  have hc1 : fejerHighCoeff m N r₁ = 2 * (1 - (j : ℝ) / (N : ℝ)) := by
    unfold fejerHighCoeff
    change (let jZ := (r₁ + 1) / kZ; let rem := (r₁ + 1) % kZ;
      if rem = 0 then -(1 - (jZ : ℝ) / (N : ℝ))
      else if rem = 1 then 2 * (1 - (jZ : ℝ) / (N : ℝ))
      else if rem = 2 then -(1 - (jZ : ℝ) / (N : ℝ)) else 0) = _
    have hrem : (r₁ + 1) % kZ = 1 := by
      dsimp [r₁]
      rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod,
        Int.emod_eq_of_lt (by omega) (by omega)]
    have hdiv : (r₁ + 1) / kZ = (j : ℤ) := by
      dsimp [r₁]
      rw [mul_comm (j : ℤ) kZ, Int.mul_add_ediv_left _ _ (by omega : kZ ≠ 0),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    simp [hrem, hdiv]
  have hc2 : fejerHighCoeff m N r₂ = -(1 - (j : ℝ) / (N : ℝ)) := by
    unfold fejerHighCoeff
    change (let jZ := (r₂ + 1) / kZ; let rem := (r₂ + 1) % kZ;
      if rem = 0 then -(1 - (jZ : ℝ) / (N : ℝ))
      else if rem = 1 then 2 * (1 - (jZ : ℝ) / (N : ℝ))
      else if rem = 2 then -(1 - (jZ : ℝ) / (N : ℝ)) else 0) = _
    have hr2_add : r₂ + 1 = (j : ℤ) * kZ + 2 := by dsimp [r₂]; omega
    have hrem : (r₂ + 1) % kZ = 2 := by
      rw [hr2_add, Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod,
        Int.emod_eq_of_lt (by omega) (by omega)]
    have hdiv : (r₂ + 1) / kZ = (j : ℤ) := by
      rw [hr2_add, mul_comm (j : ℤ) kZ, Int.mul_add_ediv_left _ _ (by omega : kZ ≠ 0),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    simp [hrem, hdiv]
  rw [hc0, hc1, hc2]
  let A : ℝ := 2 * Real.pi * (j : ℝ) * (((m + 1 : ℕ) : ℝ) * y)
  let B : ℝ := 2 * Real.pi * y
  have harg0 : 2 * Real.pi * (r₀ : ℝ) * y = A - B := by dsimp [r₀, kZ, A, B]; push_cast; ring
  have harg1 : 2 * Real.pi * (r₁ : ℝ) * y = A := by dsimp [r₁, kZ, A]; push_cast; ring
  have harg2 : 2 * Real.pi * (r₂ : ℝ) * y = A + B := by dsimp [r₂, kZ, A, B]; push_cast; ring
  rw [harg0, harg1, harg2]
  change (1 - (j : ℝ) / (N : ℝ)) * (2 * (1 - Real.cos B) * Real.cos A) = _
  rw [Real.cos_sub, Real.cos_add]
  ring

/-! ### Main Fastest-Runner Fejér Measure and Weight-Elimination Theorems -/

/-- **Explicit Finite-`N` Fejér Asymmetric Good-Times Measure Bound**:
for `k = m + 1 ≥ 3`, ordered positive speeds `0 < v₀ < ⋯ < v_m` without odd signed relations,
`δ_j < 1 / 2` for `j < m`, `δ_m ≤ 1 / (m + 2)`, and any `N ≥ 2` with
`∑_{j < m} tan²(π δ_j) ≤ 1 - 2 / N`:
`|goodTimesOpen v δ| ≥ (2^{-(m + 1)} / N) (1 - 2 / N - ∑_{j < m} tan²(π δ_j))`. -/
theorem fejer_asymmetric_good_times_measure {m N : ℕ} (hm : 2 ≤ m) (hN : 2 ≤ N)
    {v : Fin (m + 1) → ℤ} (hv : IsPositiveStrictMono v) (hno : NoOddSignedRelation v)
    {δ : Fin (m + 1) → ℝ} (hδ_lt : ∀ j : Fin m, δ (Fin.castSucc j) < 1 / 2)
    (hδ_last : δ (Fin.last m) ≤ 1 / ((m + 2 : ℕ) : ℝ))
    (hW : (∑ j : Fin m, Real.tan (Real.pi * δ (Fin.castSucc j)) ^ 2) ≤ 1 - 2 / (N : ℝ)) :
    ((2 : ℝ)⁻¹ ^ (m + 1) / (N : ℝ)) *
        (1 - 2 / (N : ℝ) - ∑ j : Fin m, Real.tan (Real.pi * δ (Fin.castSucc j)) ^ 2) ≤
      (volume (goodTimesOpen v δ)).toReal := by
  have hm1 : 1 ≤ m := by omega
  have hN1 : 1 ≤ N := by omega
  let w : Fin m → ℝ := fun j ↦ Real.tan (Real.pi * δ (Fin.castSucc j)) ^ 2
  let h : ℝ → ℝ := fejerFastestPoly (m + 1) N
  let ε₀ : ℝ := 2 / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hε_le_2N : ε₀ ≤ 2 * (N : ℝ) := by
    dsimp [ε₀]
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have h1 : 2 / (N : ℝ) ≤ 2 := div_le_self zero_le_two hN_ge1
    nlinarith
  have hbridge := le_volume_goodTimesOpen_of_minorant
    (Ψ := fun t ↦ asymmetricMinorant w h ε₀ (fun i ↦ t * (v i : ℝ)))
    (M := 2 * (N : ℝ))
    (continuous_asymmetricMinorant w (continuous_fejerFastestPoly (m + 1) N) ε₀ v)
    (fun t _ ↦ asymmetricMinorant_le_upper (fun _ ↦ sq_nonneg _)
      (fejerFastestPoly_nonneg hN1) (fejerFastestPoly_le_two_mul_nat hN1)
      (by positivity) hε_le_2N _)
    (fun t _ hbad ↦ asymmetricMinorant_nonpos_of_exists_distInt_le hδ_lt
      (fejerFastestPoly_nonneg hN1) (by positivity)
      (fun y hy ↦ fejerFastestPoly_le_two_div_of_distInt_le_inv_succ (by omega : 1 ≤ m + 1) hN1
        (le_trans hy hδ_last))
      _ hbad)
  have hint := integral_asymmetricMinorant_ge hm1 hv hno
    (w := w) (fun _ ↦ sq_nonneg _)
    (ε₀ := ε₀) (h₁ := -1) (by positivity) hW (by norm_num)
    (R := fejerHighModes m N) (fun r hr ↦ fejerHighModes_ge_m hm hr) (fejerHighCoeff m N)
    (h := h) (fejerFastestPoly_eq_high_sum hm)
  have hscale :
      ((2 : ℝ)⁻¹ ^ (m + 1) / (N : ℝ)) * (1 - ε₀ - ∑ j : Fin m, w j) =
        ((2 : ℝ)⁻¹ ^ m * (1 - ε₀ - ∑ j : Fin m, w j)) / (2 * (N : ℝ)) := by
    rw [pow_succ]; ring
  rw [hscale]
  exact (div_le_iff₀' h2N_pos).mpr (le_trans hint hbridge)

/-- **Fastest-Runner Fejér Weight-Elimination Theorem (`∀ k = m + 1 ≥ 3`, `δ_m < 1 / k`)**:
eliminates `tan²(π δ_m)` completely from Yi–Gill–Kim–Bu Theorem 1.15 whenever `δ_m < 1 / (m + 1)`
and `∑_{j < m} tan²(π δ_j) < 1`, guaranteeing both positive Lebesgue measure of `goodTimesOpen v δ`
and existence of strict simultaneous lonely times. -/
theorem fejer_fastest_runner_weight_elimination {m : ℕ} (hm : 2 ≤ m)
    {v : Fin (m + 1) → ℤ} (hv : IsPositiveStrictMono v) (hno : NoOddSignedRelation v)
    {δ : Fin (m + 1) → ℝ} (hδ_lt : ∀ j : Fin m, δ (Fin.castSucc j) < 1 / 2)
    (hδ_last : δ (Fin.last m) < 1 / ((m + 1 : ℕ) : ℝ))
    (hW : (∑ j : Fin m, Real.tan (Real.pi * δ (Fin.castSucc j)) ^ 2) < 1) :
    0 < (volume (goodTimesOpen v δ)).toReal ∧ HasStrictLonelyTime v δ := by
  suffices hpos : 0 < (volume (goodTimesOpen v δ)).toReal from
    ⟨hpos, hasStrictLonelyTime_of_volume_pos hpos⟩
  have hm1 : 1 ≤ m := by omega
  let W_slow : ℝ := ∑ j : Fin m, Real.tan (Real.pi * δ (Fin.castSucc j)) ^ 2
  let gap : ℝ := 1 - W_slow
  have hgap_pos : 0 < gap := sub_pos.mpr hW
  let δ_eff : ℝ := max (1 / ((m + 2 : ℕ) : ℝ)) (δ (Fin.last m))
  have hδ_eff_pos : 0 < δ_eff := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hδ_eff_lt : δ_eff < 1 / ((m + 1 : ℕ) : ℝ) := by
    refine max_lt ?_ hδ_last
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast; linarith
  have hsin_eff_pos : 0 < Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * δ_eff) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    have hmul : δ_eff * ((m + 1 : ℕ) : ℝ) < 1 :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mp hδ_eff_lt
    nlinarith [Real.pi_pos]
  let C : ℝ := max 2 (2 / Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * δ_eff) ^ 2)
  have hC_ge2 : 2 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_two hC_ge2
  rcases exists_nat_gt (max 2 (2 * C / gap)) with ⟨N, hN_gt⟩
  have hN2 : 2 < N := by
    have hlt : (2 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast hlt
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hCN_lt : C / (N : ℝ) < gap / 2 := by
    have hgt : 2 * C / gap < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    rw [div_lt_iff₀ hgap_pos] at hgt
    rw [div_lt_div_iff₀ hN_pos zero_lt_two]
    linarith
  let ε₀ : ℝ := C / (N : ℝ)
  have hε_pos : 0 < ε₀ := div_pos hC_pos hN_pos
  have hW_le : W_slow ≤ 1 - ε₀ := by
    dsimp [gap] at hCN_lt
    linarith
  have hε_le_2N : ε₀ ≤ 2 * (N : ℝ) := by
    have hW_nn : 0 ≤ W_slow := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hε_le1 : ε₀ ≤ 1 := by linarith
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hh_small : ∀ y : ℝ, distInt y ≤ δ (Fin.last m) → fejerFastestPoly (m + 1) N y ≤ ε₀ := by
    intro y hy
    have hy_eff : distInt y ≤ δ_eff := le_trans hy (le_max_right _ _)
    have hfejer := fejerFastestPoly_le_of_distInt_le_lt_inv
      (by omega : 1 ≤ m + 1) hN1 hδ_eff_lt hy_eff
    have heq_max :
        max (2 / (N : ℝ))
          (2 / ((N : ℝ) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * δ_eff) ^ 2)) = ε₀ := by
      dsimp [ε₀, C]
      have hdiv2 :
          2 / ((N : ℝ) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * δ_eff) ^ 2) =
            (2 / Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * δ_eff) ^ 2) / (N : ℝ) := by
        ring
      rw [hdiv2, max_div_div_right (le_of_lt hN_pos)]
    rwa [heq_max] at hfejer
  let w : Fin m → ℝ := fun j ↦ Real.tan (Real.pi * δ (Fin.castSucc j)) ^ 2
  have hbridge := le_volume_goodTimesOpen_of_minorant
    (Ψ := fun t ↦ asymmetricMinorant w (fejerFastestPoly (m + 1) N) ε₀ (fun i ↦ t * (v i : ℝ)))
    (M := 2 * (N : ℝ))
    (continuous_asymmetricMinorant w (continuous_fejerFastestPoly (m + 1) N) ε₀ v)
    (fun t _ ↦ asymmetricMinorant_le_upper (fun _ ↦ sq_nonneg _)
      (fejerFastestPoly_nonneg hN1) (fejerFastestPoly_le_two_mul_nat hN1)
      (le_of_lt hε_pos) hε_le_2N _)
    (fun t _ hbad ↦ asymmetricMinorant_nonpos_of_exists_distInt_le hδ_lt
      (fejerFastestPoly_nonneg hN1) (le_of_lt hε_pos) hh_small _ hbad)
  have hint := integral_asymmetricMinorant_ge hm1 hv hno
    (w := w) (fun _ ↦ sq_nonneg _)
    (ε₀ := ε₀) (h₁ := -1) (le_of_lt hε_pos) hW_le (by norm_num)
    (R := fejerHighModes m N) (fun r hr ↦ fejerHighModes_ge_m hm hr) (fejerHighCoeff m N)
    (h := fejerFastestPoly (m + 1) N) (fejerFastestPoly_eq_high_sum hm)
  have hint_pos : 0 < (2 : ℝ)⁻¹ ^ m * (1 - ε₀ - ∑ j : Fin m, w j) := by
    refine mul_pos (by positivity) ?_
    change 0 < 1 - ε₀ - W_slow
    dsimp [gap] at hCN_lt
    linarith
  have hprod_pos : 0 < (2 * (N : ℝ)) * (volume (goodTimesOpen v δ)).toReal :=
    lt_of_lt_of_le hint_pos (le_trans hint hbridge)
  exact pos_of_mul_pos_right hprod_pos (by positivity)

/-! ### Unconditional `k ≥ 8` LRC-Threshold Odd Signed Relations and `k = 8` Short Relation -/

/-- **Unconditional `k ≥ 8` LRC-Threshold Odd Signed-Relation Theorem**:
every `k = m + 1 ≥ 8` (`7 ≤ m`) ordered positive integer speeds `0 < v₀ < ⋯ < v_m` with
`MaxLonelinessAtMost v (1 / (k + 1))` satisfy an odd signed relation `m ∈ {-1, 0, 1}^k`.
This extends Yi–Gill–Kim–Bu Theorem 1.14 from `k ≥ 9` to `k ≥ 8` and unconditionally settles
the `k = 8` case of Corollary 18.4 without assuming a support-`4` relation. -/
theorem lrc_threshold_odd_signed_relation {m : ℕ} (hm : 7 ≤ m)
    {v : Fin (m + 1) → ℤ} (hv : IsPositiveStrictMono v)
    (hml : MaxLonelinessAtMost v (1 / ((m + 2 : ℕ) : ℝ))) :
    ∃ c : Fin (m + 1) → ℤ, IsOddSignedRelation v c := by
  by_contra hno_ex
  have hno : NoOddSignedRelation v := fun c hc ↦ hno_ex ⟨c, hc⟩
  let δ₀ : ℝ := 1 / ((m + 2 : ℕ) : ℝ)
  have hδ_lt_half : δ₀ < 1 / 2 := by
    dsimp [δ₀]
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    push_cast; linarith [show (7 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
  have hδ_lt_inv : δ₀ < 1 / ((m + 1 : ℕ) : ℝ) := by
    dsimp [δ₀]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast; linarith
  have hW : (∑ _j : Fin m, Real.tan (Real.pi * δ₀) ^ 2) < 1 := by
    have htan := mul_tan_sq_pi_div_succ_succ_lt_one hm
    have harg : Real.pi * δ₀ = Real.pi / ((m + 2 : ℕ) : ℝ) := by dsimp [δ₀]; ring
    simpa [harg] using htan
  have hstrict := (fejer_fastest_runner_weight_elimination
    (by omega : 2 ≤ m) hv hno (δ := fun _ ↦ δ₀)
    (fun _ ↦ hδ_lt_half) hδ_lt_inv hW).2
  exact not_maxLonelinessAtMost_of_hasStrictLonelyTime hstrict hml

/-- **Unconditional `k = 8` Short Odd Signed-Relation Theorem**:
every `8` ordered positive integer speeds `0 < v₀ < ⋯ < v₇` with `MaxLonelinessAtMost v (1 / 9)`
satisfy an odd signed relation of odd support cardinality at most `7` (improving Table 3 of
Yi–Gill–Kim–Bu at `k = 8` from `|m|₁ ≤ 13` general integer coefficients to `|m|₁ ≤ 7` with
coefficients in `{-1, 0, 1}`). -/
theorem eight_runners_short_odd_signed_relation
    {v : Fin 8 → ℤ} (hv : IsPositiveStrictMono v)
    (hml : MaxLonelinessAtMost v (1 / 9 : ℝ)) :
    ∃ c : Fin 8 → ℤ, IsOddSignedRelation v c ∧ (signedSupport c).card ≤ 7 := by
  have hml' : MaxLonelinessAtMost v (1 / ((7 + 2 : ℕ) : ℝ)) := by
    simpa using hml
  rcases lrc_threshold_odd_signed_relation (m := 7) (by decide) hv hml' with ⟨c, hc⟩
  refine ⟨c, hc, ?_⟩
  have hle8 : (signedSupport c).card ≤ 8 :=
    le_trans (Finset.card_le_univ _) (by simp)
  rcases hc.2 with ⟨t, ht⟩
  omega

/-! ### Strengthened Odd-Relation Counting Bound Across All `k` (Including `k ≥ 15`) -/

/-- Set of odd signed-relation cube vectors `ε : Fin (m + 1) → Fin 3` for `v`. -/
def oddRelationCubeSet {m : ℕ} (v : Fin (m + 1) → ℤ) : Finset (Fin (m + 1) → Fin 3) :=
  Finset.univ.filter fun ε ↦
    Odd (signedSupport (signVec ε)).card ∧ (∑ i : Fin (m + 1), signVec ε i * v i) = 0

/-- **Strengthened Odd Signed-Relation Counting Bound (`∀ k = m + 1 ≥ 3`, `δ < 1 / k`)**:
if `0 < v₀ < ⋯ < v_m` satisfies `MaxLonelinessAtMost v δ` with `δ < 1 / (m + 1)` and
`m tan²(π δ) < 1` (in particular `δ = 1 / (k + 1)` for every `k ≥ 8`, including the arXiv-open
regime `k ≥ 15`),
and every odd signed relation of `v` has support size at least `s`, then
`2^s * (1 - m tan²(π δ)) ≤ (1 + m tan²(π δ)) * (oddRelationCubeSet v).card`,
replacing `k tan²(π δ)` by `(k - 1) tan²(π δ)`. -/
theorem fastest_runner_odd_relation_count_ge {m s : ℕ} (hm : 2 ≤ m)
    {v : Fin (m + 1) → ℤ} (hv : IsPositiveStrictMono v)
    {δ : ℝ} (hδ_lt : δ < 1 / ((m + 1 : ℕ) : ℝ))
    (hW : (m : ℝ) * Real.tan (Real.pi * δ) ^ 2 < 1)
    (hml : MaxLonelinessAtMost v δ)
    (hmin_supp : ∀ c : Fin (m + 1) → ℤ, IsOddSignedRelation v c → s ≤ (signedSupport c).card) :
    (2 : ℝ) ^ s * (1 - (m : ℝ) * Real.tan (Real.pi * δ) ^ 2) ≤
      (1 + (m : ℝ) * Real.tan (Real.pi * δ) ^ 2) * ((oddRelationCubeSet v).card : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hδ_half : δ < 1 / 2 := by
    have hinv : 1 / ((m + 1 : ℕ) : ℝ) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      push_cast; linarith [show (2 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
    exact lt_trans hδ_lt hinv
  let w₀ : ℝ := Real.tan (Real.pi * δ) ^ 2
  let w : Fin m → ℝ := fun _ ↦ w₀
  suffices hforall_η : ∀ η : ℝ, 0 < η →
      1 - η - (m : ℝ) * w₀ ≤
        (2 : ℝ)⁻¹ ^ s * (1 + (m : ℝ) * w₀) * ((oddRelationCubeSet v).card : ℝ) by
    by_contra hnot
    have hlt := not_le.mp hnot
    let RHS : ℝ := (1 + (m : ℝ) * w₀) * ((oddRelationCubeSet v).card : ℝ)
    have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have hgap : (2 : ℝ)⁻¹ ^ s * RHS < 1 - (m : ℝ) * w₀ := by
      have hmul : (2 : ℝ) ^ s * ((2 : ℝ)⁻¹ ^ s * RHS) = RHS := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
      nlinarith
    let η : ℝ := (1 - (m : ℝ) * w₀ - (2 : ℝ)⁻¹ ^ s * RHS) / 2
    have hη_pos : 0 < η := by dsimp [η]; linarith
    have hinst := hforall_η η hη_pos
    dsimp [η, RHS] at hinst
    linarith
  intro η hη
  let η' : ℝ := min η (1 - (m : ℝ) * w₀)
  have hη'_pos : 0 < η' := lt_min hη (sub_pos.mpr hW)
  let δ_eff : ℝ := max (1 / ((m + 2 : ℕ) : ℝ)) δ
  have hδ_eff_lt : δ_eff < 1 / ((m + 1 : ℕ) : ℝ) := by
    refine max_lt ?_ hδ_lt
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast; linarith
  have hsin_eff_pos : 0 < Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * δ_eff) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    have hmul : δ_eff * ((m + 1 : ℕ) : ℝ) < 1 :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mp hδ_eff_lt
    nlinarith [Real.pi_pos]
  let C : ℝ := max 2 (2 / Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * δ_eff) ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  rcases exists_nat_gt (max 1 (C / η')) with ⟨N, hN_gt⟩
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact le_of_lt (by exact_mod_cast h1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hε_le_η' : C / (N : ℝ) ≤ η' := by
    have hgt : C / η' < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    rw [div_lt_iff₀ hη'_pos] at hgt
    exact (div_le_iff₀ hN_pos).mpr (le_of_lt (by linarith))
  let ε₀ : ℝ := C / (N : ℝ)
  have hε_pos : 0 < ε₀ := div_pos hC_pos hN_pos
  have hε_le_η : ε₀ ≤ η := le_trans hε_le_η' (min_le_left _ _)
  have hε_le_gap : ε₀ ≤ 1 - (m : ℝ) * w₀ := le_trans hε_le_η' (min_le_right _ _)
  have hh_small : ∀ y : ℝ, distInt y ≤ δ → fejerFastestPoly (m + 1) N y ≤ ε₀ := by
    intro y hy
    have hy_eff : distInt y ≤ δ_eff := le_trans hy (le_max_right _ _)
    have hfejer := fejerFastestPoly_le_of_distInt_le_lt_inv
      (by omega : 1 ≤ m + 1) hN1 hδ_eff_lt hy_eff
    have heq_max :
        max (2 / (N : ℝ))
          (2 / ((N : ℝ) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * δ_eff) ^ 2)) = ε₀ := by
      dsimp [ε₀, C]
      have hdiv2 :
          2 / ((N : ℝ) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * δ_eff) ^ 2) =
            (2 / Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * δ_eff) ^ 2) / (N : ℝ) := by ring
      rw [hdiv2, max_div_div_right (le_of_lt hN_pos)]
    rwa [heq_max] at hfejer
  let Ψ : ℝ → ℝ := fun t ↦
    asymmetricMinorant w (fejerFastestPoly (m + 1) N) ε₀ (fun i ↦ t * (v i : ℝ))
  have hΨ_cont : Continuous Ψ :=
    continuous_asymmetricMinorant w (continuous_fejerFastestPoly (m + 1) N) ε₀ v
  have hΨ_nonpos : ∀ t : ℝ, Ψ t ≤ 0 := fun t ↦
    asymmetricMinorant_nonpos_of_exists_distInt_le (δ := fun _ ↦ δ) (fun _ ↦ hδ_half)
      (fejerFastestPoly_nonneg hN1) (le_of_lt hε_pos) hh_small _ (hml t)
  have hint_nonpos : (∫ t in (0 : ℝ)..1, Ψ t) ≤ 0 := by
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hΨ_cont.intervalIntegrable 0 1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 1)
      (fun t _ ↦ hΨ_nonpos t)
    simpa using hmono
  let h_low : ℝ → ℝ := fun y ↦ 1 + (-1 : ℝ) * Real.cos (2 * Real.pi * y)
  let P_riez : ℝ → ℝ := fun t ↦ rieszPoly w (fun j ↦ t * (v (Fin.castSucc j) : ℝ))
  have hcont_low : Continuous (fun t : ℝ ↦ asymmetricMinorant w h_low ε₀ (fun i ↦ t * (v i : ℝ))) :=
    continuous_asymmetricMinorant w
      (continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
      ε₀ v
  have hcont_Priez : Continuous P_riez := by
    have heq : P_riez = fun t ↦ asymmetricMinorant w (fun _ ↦ 1) 0 (fun i ↦ t * (v i : ℝ)) := by
      ext t; unfold P_riez rieszPoly asymmetricMinorant; ring
    rw [heq]; exact continuous_asymmetricMinorant w continuous_const 0 v
  have hdecomp : Ψ = fun t ↦
      asymmetricMinorant w h_low ε₀ (fun i ↦ t * (v i : ℝ)) +
        ∑ r ∈ fejerHighModes m N,
          fejerHighCoeff m N r *
            (P_riez t * Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ)))) := by
    ext t
    unfold Ψ asymmetricMinorant P_riez rieszPoly
    rw [fejerFastestPoly_eq_high_sum hm (t * (v (Fin.last m) : ℝ))]
    dsimp [h_low]
    have hdist :
        ((∏ j : Fin m, Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2) -
          ∑ i : Fin m, w i *
            (Real.cos (Real.pi * (t * (v (Fin.castSucc i) : ℝ))) ^ 2 *
              ∏ j ∈ Finset.univ.erase i,
                Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2)) *
          (∑ r ∈ fejerHighModes m N,
            fejerHighCoeff m N r *
              Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ)))) =
        ∑ r ∈ fejerHighModes m N,
          fejerHighCoeff m N r *
            (((∏ j : Fin m, Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2) -
              ∑ i : Fin m, w i *
                (Real.cos (Real.pi * (t * (v (Fin.castSucc i) : ℝ))) ^ 2 *
                  ∏ j ∈ Finset.univ.erase i,
                    Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2)) *
              Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    linarith
  have hhigh_zero :
      (∫ t in (0 : ℝ)..1,
        ∑ r ∈ fejerHighModes m N,
          fejerHighCoeff m N r *
            (P_riez t * Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ))))) = 0 := by
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro r hr_mem
      rw [intervalIntegral.integral_const_mul]
      have hr_int :
          (∫ t in (0 : ℝ)..1,
            P_riez t * Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ)))) = 0 := by
        have hP_exp :
            (fun t : ℝ ↦ P_riez t * Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ)))) =
            fun t : ℝ ↦
              (∑ ε : Fin m → Fin 3,
                ((2 : ℝ)⁻¹ ^ m * (-1 / 2 : ℝ) ^ (signedSupport (signVec ε)).card *
                  (1 - ∑ i : Fin m,
                    if i ∈ signedSupport (signVec ε) then -(w i) else w i)) *
                  Real.cos (2 * Real.pi *
                    ∑ j : Fin m, (signVec ε j : ℝ) * (t * (v (Fin.castSucc j) : ℝ)))) *
                Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ))) := by
          ext t; dsimp [P_riez]; rw [rieszPoly_eq_sum_cos, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun ε _ ↦ by ring
        rw [hP_exp]
        exact integral_signedCosSum_mul_high_mode_eq_zero hm1 hv _ (fejerHighModes_ge_m hm hr_mem)
      rw [hr_int, mul_zero]
    · intro r _
      exact (continuous_const.mul (hcont_Priez.mul
        (Real.continuous_cos.comp
          (continuous_const.mul (continuous_id.mul continuous_const))))).intervalIntegrable 0 1
  have hlow_int_nonpos :
      (∫ t in (0 : ℝ)..1, asymmetricMinorant w h_low ε₀ (fun i ↦ t * (v i : ℝ))) ≤ 0 := by
    rw [hdecomp, intervalIntegral.integral_add (hcont_low.intervalIntegrable 0 1)] at hint_nonpos
    · rwa [hhigh_zero, add_zero] at hint_nonpos
    · exact (continuous_finsetSum (fejerHighModes m N) fun r _ ↦ continuous_const.mul (hcont_Priez.mul
        (Real.continuous_cos.comp
          (continuous_const.mul (continuous_id.mul continuous_const))))).intervalIntegrable 0 1
  have hlow_eq :
      (∫ t in (0 : ℝ)..1, asymmetricMinorant w h_low ε₀ (fun i ↦ t * (v i : ℝ))) =
        ∑ ε : Fin (m + 1) → Fin 3,
          if (∑ i : Fin (m + 1), signVec ε i * v i) = 0 then
            asymmetricLowCoeff w ε₀ (-1) ε
          else 0 := by
    have hlow_exp :
        (fun t : ℝ ↦ asymmetricMinorant w h_low ε₀ (fun i ↦ t * (v i : ℝ))) =
        fun t : ℝ ↦ ∑ ε : Fin (m + 1) → Fin 3,
          asymmetricLowCoeff w ε₀ (-1) ε * Real.cos (2 * Real.pi *
            ((∑ i : Fin (m + 1), signVec ε i * v i : ℤ) : ℝ) * t) := by
      ext t
      have hlhs :
          asymmetricMinorant w h_low ε₀ (fun i ↦ t * (v i : ℝ)) =
            ∑ ε' : Fin m → Fin 3,
              ((2 : ℝ)⁻¹ ^ m * ((-1 / 2 : ℝ) ^ (signedSupport (signVec ε')).card *
                (1 - ∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) *
                Real.cos (2 * Real.pi *
                  ∑ j : Fin m, (signVec ε' j : ℝ) * (t * (v (Fin.castSucc j) : ℝ)))) *
                (1 + (-1 : ℝ) * Real.cos (2 * Real.pi * (t * (v (Fin.last m) : ℝ)))) -
              ε₀ * ((2 : ℝ)⁻¹ ^ m * ((-1 / 2 : ℝ) ^ (signedSupport (signVec ε')).card *
                Real.cos (2 * Real.pi *
                  ∑ j : Fin m, (signVec ε' j : ℝ) * (t * (v (Fin.castSucc j) : ℝ)))))) := by
        have h1 :
            asymmetricMinorant w h_low ε₀ (fun i ↦ t * (v i : ℝ)) =
              rieszPoly w (fun j ↦ t * (v (Fin.castSucc j) : ℝ)) *
                (1 + (-1 : ℝ) * Real.cos (2 * Real.pi * (t * (v (Fin.last m) : ℝ)))) -
              ε₀ * (∏ j : Fin m, Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2) := by
          unfold asymmetricMinorant rieszPoly h_low; ring
        rw [h1, rieszPoly_eq_sum_cos, prod_sin_sq_pi, Finset.mul_sum, Finset.sum_mul,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [hlhs, sum_fin_three_snoc]
      refine Finset.sum_congr rfl fun ε' _ ↦ ?_
      let A : ℝ := 2 * Real.pi * ∑ j : Fin m, (signVec ε' j : ℝ) * (t * (v (Fin.castSucc j) : ℝ))
      let B : ℝ := 2 * Real.pi * (t * (v (Fin.last m) : ℝ))
      have harg0 :
          2 * Real.pi * ((∑ i : Fin (m + 1), signVec (Fin.snoc ε' 0) i * v i : ℤ) : ℝ) * t = A := by
        rw [Fin.sum_univ_castSucc]
        simp only [signVec, Fin.snoc_castSucc, Fin.snoc_last, signVal_zero, zero_mul, add_zero]
        dsimp [A, signVec]; push_cast
        rw [mul_assoc (2 * Real.pi), Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have harg1 :
          2 * Real.pi * ((∑ i : Fin (m + 1), signVec (Fin.snoc ε' 1) i * v i : ℤ) : ℝ) * t = A + B := by
        rw [Fin.sum_univ_castSucc]
        simp only [signVec, Fin.snoc_castSucc, Fin.snoc_last, signVal_one, one_mul]
        dsimp [A, B, signVec]; push_cast
        rw [mul_add, add_mul, mul_assoc (2 * Real.pi), Finset.sum_mul]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
        · ring
      have harg2 :
          2 * Real.pi * ((∑ i : Fin (m + 1), signVec (Fin.snoc ε' 2) i * v i : ℤ) : ℝ) * t = A - B := by
        rw [Fin.sum_univ_castSucc]
        simp only [signVec, Fin.snoc_castSucc, Fin.snoc_last, signVal_two]
        dsimp [A, B, signVec]; push_cast
        have hsum_eq :
            2 * Real.pi * (∑ x : Fin m, (signVal (ε' x) : ℝ) * (v (Fin.castSucc x) : ℝ) +
              (-1 : ℝ) * (v (Fin.last m) : ℝ)) * t =
            2 * Real.pi * ((∑ x : Fin m, (signVal (ε' x) : ℝ) * (v (Fin.castSucc x) : ℝ)) * t) -
              2 * Real.pi * (t * (v (Fin.last m) : ℝ)) := by ring
        rw [hsum_eq]; congr 1
        rw [Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hc0 : asymmetricLowCoeff w ε₀ (-1) (Fin.snoc ε' 0) =
          (2 : ℝ)⁻¹ ^ m * (-1 / 2 : ℝ) ^ (signedSupport (signVec ε')).card *
            (1 - ε₀ - ∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) := by
        unfold asymmetricLowCoeff; simp
      have hc1 : asymmetricLowCoeff w ε₀ (-1) (Fin.snoc ε' 1) =
          -- `-(-1) = 1`
          (-(-1 : ℝ)) * (2 : ℝ)⁻¹ ^ m * (-1 / 2 : ℝ) ^ ((signedSupport (signVec ε')).card + 1) *
            (1 - ∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) := by
        dsimp only [asymmetricLowCoeff]
        have h1ne : (1 : Fin 3) ≠ 0 := by decide
        simp [h1ne]
      have hc2 : asymmetricLowCoeff w ε₀ (-1) (Fin.snoc ε' 2) =
          (-(-1 : ℝ)) * (2 : ℝ)⁻¹ ^ m * (-1 / 2 : ℝ) ^ ((signedSupport (signVec ε')).card + 1) *
            (1 - ∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) := by
        dsimp only [asymmetricLowCoeff]
        have h2ne : (2 : Fin 3) ≠ 0 := by decide
        simp [h2ne]
      rw [harg0, harg1, harg2, hc0, hc1, hc2]
      change (2 : ℝ)⁻¹ ^ m * ((-1 / 2 : ℝ) ^ (signedSupport (signVec ε')).card *
          (1 - ∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) * Real.cos A) *
          (1 + (-1 : ℝ) * Real.cos B) -
        ε₀ * ((2 : ℝ)⁻¹ ^ m * ((-1 / 2 : ℝ) ^ (signedSupport (signVec ε')).card * Real.cos A)) = _
      rw [pow_succ, Real.cos_add, Real.cos_sub]
      ring
    rw [hlow_exp, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_int_mul]
      by_cases h0 : (∑ i : Fin (m + 1), signVec ε i * v i) = 0 <;> simp [h0]
    · intro ε _
      exact (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [hlow_eq] at hlow_int_nonpos
  let B_odd : ℝ := (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ s * (1 + (m : ℝ) * w₀)
  have hterm_bound : ∀ ε : Fin (m + 1) → Fin 3,
      (if ε = 0 then (2 : ℝ)⁻¹ ^ m * (1 - η - (m : ℝ) * w₀)
       else if ε ∈ oddRelationCubeSet v then -B_odd
       else 0) ≤
      (if (∑ i : Fin (m + 1), signVec ε i * v i) = 0 then
        asymmetricLowCoeff w ε₀ (-1) ε
       else 0) := by
    intro ε
    by_cases hε0 : ε = 0
    · subst hε0
      simp only [↓reduceIte, signVec_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      dsimp only [asymmetricLowCoeff, w]
      have hlast0 : (0 : Fin (m + 1) → Fin 3) (Fin.last m) = 0 := rfl
      have hempty : signedSupport (signVec (fun _ : Fin m ↦ (0 : Fin 3))) = ∅ :=
        signedSupport_signVec_zero m
      simp only [hlast0, ↓reduceIte, Pi.zero_apply, hempty, Finset.card_empty, pow_zero, mul_one,
        Finset.notMem_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · simp only [hε0, ↓reduceIte]
      by_cases hsum0 : (∑ i : Fin (m + 1), signVec ε i * v i) = 0
      · simp only [hsum0, ↓reduceIte]
        let ε' : Fin m → Fin 3 := fun j ↦ ε (Fin.castSucc j)
        have hsnoc : ε = Fin.snoc ε' (ε (Fin.last m)) := by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [ε']
        have hWS_eq :
            (∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) =
              (m : ℝ) * w₀ - 2 * ((signedSupport (signVec ε')).card : ℝ) * w₀ := by
          have hsw := sum_signed_weights_eq w (signedSupport (signVec ε'))
          simpa [w, mul_assoc] using hsw
        have hWS_le :
            (∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) ≤ (m : ℝ) * w₀ := by
          rw [hWS_eq]
          have hw₀_nn : 0 ≤ w₀ := sq_nonneg _
          have hc_nn : (0 : ℝ) ≤ ((signedSupport (signVec ε')).card : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hWS_ge :
            -((m : ℝ) * w₀) ≤
              (∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) := by
          rw [hWS_eq]
          have hw₀_nn : 0 ≤ w₀ := sq_nonneg _
          have hc_le : ((signedSupport (signVec ε')).card : ℝ) ≤ (m : ℝ) := by
            have hnat : (signedSupport (signVec ε')).card ≤ m :=
              le_trans (Finset.card_le_univ _) (by simp)
            exact_mod_cast hnat
          nlinarith
        rcases Nat.even_or_odd (signedSupport (signVec ε)).card with heven | hodd
        · have hnot_odd : ε ∉ oddRelationCubeSet v := by
            unfold oddRelationCubeSet
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
            intro hod _
            rcases heven with ⟨k₁, hk₁⟩
            rcases hod with ⟨k₂, hk₂⟩
            omega
          simp only [hnot_odd, ↓reduceIte]
          unfold asymmetricLowCoeff
          by_cases hlast : ε (Fin.last m) = 0
          · simp only [hlast, ↓reduceIte]
            have hcard : (signedSupport (signVec ε')).card = (signedSupport (signVec ε)).card := by
              conv_rhs => rw [hsnoc, hlast, signedSupport_snoc_zero, Finset.card_map]
            have hpow_nn : 0 ≤ (-1 / 2 : ℝ) ^ (signedSupport (signVec ε')).card := by
              rw [hcard]; exact Even.pow_nonneg heven _
            exact mul_nonneg (mul_nonneg (by positivity) hpow_nn) (by linarith)
          · simp only [hlast, ↓reduceIte]
            have hcard :
                (signedSupport (signVec ε')).card + 1 = (signedSupport (signVec ε)).card := by
              conv_rhs =>
                rw [hsnoc, signedSupport_snoc_ne_zero ε' hlast,
                  Finset.card_insert_of_notMem (last_notMem_map_castSucc _), Finset.card_map]
            have hpow_nn : 0 ≤ (-1 / 2 : ℝ) ^ ((signedSupport (signVec ε')).card + 1) := by
              rw [hcard]; exact Even.pow_nonneg heven _
            exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hpow_nn)
              (by linarith)
        · have hmem_odd : ε ∈ oddRelationCubeSet v := by
            unfold oddRelationCubeSet
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ ε, hodd, hsum0⟩
          simp only [hmem_odd, ↓reduceIte]
          have hodd_rel : IsOddSignedRelation v (signVec ε) :=
            ⟨⟨isSignedVec_signVec ε, (signVec_ne_zero_iff ε).mpr hε0, hsum0⟩, hodd⟩
          have hs_le : s ≤ (signedSupport (signVec ε)).card := hmin_supp (signVec ε) hodd_rel
          have hpow_odd :
              (-1 / 2 : ℝ) ^ (signedSupport (signVec ε)).card =
                -((2 : ℝ)⁻¹ ^ (signedSupport (signVec ε)).card) := by
            have hneg : (-1 / 2 : ℝ) = -((2 : ℝ)⁻¹) := by ring
            rw [hneg, Odd.neg_pow hodd]
          have hpow_le :
              (2 : ℝ)⁻¹ ^ (signedSupport (signVec ε)).card ≤ (2 : ℝ)⁻¹ ^ s :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hs_le
          unfold asymmetricLowCoeff
          by_cases hlast : ε (Fin.last m) = 0
          · simp only [hlast, ↓reduceIte]
            have hcard : (signedSupport (signVec ε')).card = (signedSupport (signVec ε)).card := by
              conv_rhs => rw [hsnoc, hlast, signedSupport_snoc_zero, Finset.card_map]
            rw [hcard, hpow_odd]
            dsimp [B_odd]
            have hfac_le :
                1 - ε₀ - (∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) ≤
                  1 + (m : ℝ) * w₀ := by linarith
            have h1p_nn : 0 ≤ 1 + (m : ℝ) * w₀ := by positivity
            have hmul1 :
                ((2 : ℝ)⁻¹ ^ (signedSupport (signVec ε)).card) *
                  (1 - ε₀ - ∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) ≤
                ((2 : ℝ)⁻¹ ^ s) * (1 + (m : ℝ) * w₀) := by
              calc
                ((2 : ℝ)⁻¹ ^ (signedSupport (signVec ε)).card) *
                    (1 - ε₀ - ∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i)
                  ≤ ((2 : ℝ)⁻¹ ^ (signedSupport (signVec ε)).card) * (1 + (m : ℝ) * w₀) :=
                    mul_le_mul_of_nonneg_left hfac_le (by positivity)
                _ ≤ ((2 : ℝ)⁻¹ ^ s) * (1 + (m : ℝ) * w₀) :=
                    mul_le_mul_of_nonneg_right hpow_le h1p_nn
            have hmul2 := mul_le_mul_of_nonneg_left hmul1 (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ m)
            linarith
          · simp only [hlast, ↓reduceIte]
            have hcard :
                (signedSupport (signVec ε')).card + 1 = (signedSupport (signVec ε)).card := by
              conv_rhs =>
                rw [hsnoc, signedSupport_snoc_ne_zero ε' hlast,
                  Finset.card_insert_of_notMem (last_notMem_map_castSucc _), Finset.card_map]
            rw [hcard, hpow_odd]
            dsimp [B_odd]
            have hfac_le :
                1 - (∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) ≤
                  1 + (m : ℝ) * w₀ := by linarith
            have h1p_nn : 0 ≤ 1 + (m : ℝ) * w₀ := by positivity
            have hmul1 :
                ((2 : ℝ)⁻¹ ^ (signedSupport (signVec ε)).card) *
                  (1 - ∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) ≤
                ((2 : ℝ)⁻¹ ^ s) * (1 + (m : ℝ) * w₀) := by
              calc
                ((2 : ℝ)⁻¹ ^ (signedSupport (signVec ε)).card) *
                    (1 - ∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i)
                  ≤ ((2 : ℝ)⁻¹ ^ (signedSupport (signVec ε)).card) * (1 + (m : ℝ) * w₀) :=
                    mul_le_mul_of_nonneg_left hfac_le (by positivity)
                _ ≤ ((2 : ℝ)⁻¹ ^ s) * (1 + (m : ℝ) * w₀) :=
                    mul_le_mul_of_nonneg_right hpow_le h1p_nn
            have hmul2 := mul_le_mul_of_nonneg_left hmul1 (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ m)
            linarith
      · have hnot_mem : ε ∉ oddRelationCubeSet v := by
          unfold oddRelationCubeSet; simp [hsum0]
        simp [hnot_mem, hsum0]
  have hsum_le :
      (∑ ε : Fin (m + 1) → Fin 3,
        if ε = 0 then (2 : ℝ)⁻¹ ^ m * (1 - η - (m : ℝ) * w₀)
        else if ε ∈ oddRelationCubeSet v then -B_odd
        else 0) ≤ 0 :=
    le_trans (Finset.sum_le_sum fun ε _ ↦ hterm_bound ε) hlow_int_nonpos
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1) → Fin 3))] at hsum_le
  simp only [↓reduceIte] at hsum_le
  have h0_not_odd : (0 : Fin (m + 1) → Fin 3) ∉ oddRelationCubeSet v := by
    unfold oddRelationCubeSet
    have hsupp0 : signedSupport (0 : Fin (m + 1) → ℤ) = ∅ := by ext i; simp [signedSupport]
    simp [hsupp0]
  have herase_sum :
      (∑ ε ∈ Finset.univ.erase (0 : Fin (m + 1) → Fin 3),
        if ε = 0 then (2 : ℝ)⁻¹ ^ m * (1 - η - (m : ℝ) * w₀)
        else if ε ∈ oddRelationCubeSet v then -B_odd
        else 0) =
      -((oddRelationCubeSet v).card : ℝ) * B_odd := by
    have hcongr :
        (∑ ε ∈ Finset.univ.erase (0 : Fin (m + 1) → Fin 3),
          if ε = 0 then (2 : ℝ)⁻¹ ^ m * (1 - η - (m : ℝ) * w₀)
          else if ε ∈ oddRelationCubeSet v then -B_odd
          else 0) =
        ∑ ε : Fin (m + 1) → Fin 3, if ε ∈ oddRelationCubeSet v then -B_odd else 0 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun ε ↦ if ε ∈ oddRelationCubeSet v then -B_odd else 0)
        (Finset.mem_univ (0 : Fin (m + 1) → Fin 3))]
      simp only [h0_not_odd, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun ε hε ↦ ?_
      have hne : ε ≠ 0 := (Finset.mem_erase.mp hε).1
      simp [hne]
    rw [hcongr, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun ε ↦ ε ∈ oddRelationCubeSet v) = oddRelationCubeSet v := by
      ext ε; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [herase_sum] at hsum_le
  have h2m_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  have hdiv :
      (2 : ℝ)⁻¹ ^ m * (1 - η - (m : ℝ) * w₀) ≤
        (2 : ℝ)⁻¹ ^ m * ((2 : ℝ)⁻¹ ^ s * (1 + (m : ℝ) * w₀) * ((oddRelationCubeSet v).card : ℝ)) := by
    dsimp [B_odd] at hsum_le
    linarith
  exact le_of_mul_le_mul_left hdiv h2m_pos

/-! ### Borderline `k = 10` (`δ = 1 / 10`) Degree-11 Rational SOS Chebyshev Certificate -/

/-- Exact rational Pell bounds on `cos(π / 5)` and `9 tan²(π / 10)` via `cos(3π/5) = -cos(2π/5)`
and `38² = 1444 < 1445 = 5 · 17²`:
`4 / 5 < 55 / 68 < cos(π / 5)` and `9 tan²(π / 10) < 39 / 41 ≤ 24 / 25 = 1 - 1 / 25`. -/
lemma cos_pi_div_five_and_tan_pi_div_ten_bounds :
    (4 / 5 : ℝ) < Real.cos (Real.pi / 5) ∧
      9 * Real.tan (Real.pi / 10) ^ 2 < 24 / 25 := by
  let θ : ℝ := Real.pi / 5
  let c : ℝ := Real.cos θ
  have hsym : Real.cos (3 * θ) = -Real.cos (2 * θ) := by
    have harg : 3 * θ = Real.pi - 2 * θ := by dsimp [θ]; ring
    rw [harg, Real.cos_pi_sub]
  have hpoly : (c + 1) * (4 * c ^ 2 - 2 * c - 1) = 0 := by
    dsimp [c] at hsym ⊢
    rw [Real.cos_three_mul, Real.cos_two_mul] at hsym
    linear_combination hsym
  have hc_pos : 0 < c := by
    dsimp [c, θ]
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  have hquad : 4 * c ^ 2 - 2 * c - 1 = 0 := by
    rcases mul_eq_zero.mp hpoly with h1 | h2
    · linarith
    · exact h2
  have hsq5 : (4 * c - 1) ^ 2 = 5 := by linear_combination 4 * hquad
  have hc_ge_half : (1 / 2 : ℝ) ≤ c := by
    dsimp [c, θ]
    rw [← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have h4c_nn : 0 ≤ 4 * c - 1 := by linarith
  have hpell : (38 / 17 : ℝ) < 4 * c - 1 := by
    by_contra hle
    have hle' : 4 * c - 1 ≤ 38 / 17 := not_lt.mp hle
    have hsq_le : (4 * c - 1) ^ 2 ≤ (38 / 17 : ℝ) ^ 2 := pow_le_pow_left₀ h4c_nn hle' 2
    rw [hsq5] at hsq_le
    norm_num at hsq_le
  have hc_gt : (55 / 68 : ℝ) < c := by linarith
  refine ⟨by linarith, ?_⟩
  have harg2 : Real.pi / 5 = 2 * (Real.pi / 10) := by ring
  have hsin10 : 2 * Real.sin (Real.pi / 10) ^ 2 = 1 - c := by
    dsimp [c, θ]
    rw [harg2, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (Real.pi / 10)
  have hcos10 : 2 * Real.cos (Real.pi / 10) ^ 2 = 1 + c := by
    dsimp [c, θ]
    rw [harg2, Real.cos_two_mul]
    ring
  have hcos10_pos : 0 < Real.cos (Real.pi / 10) ^ 2 := by linarith
  rw [Real.tan_eq_sin_div_cos, div_pow, mul_div_assoc', div_lt_iff₀ hcos10_pos]
  nlinarith

/-- Chebyshev polynomial of the first kind `T_n(u)` on `ℝ`. -/
noncomputable def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, u => u
  | n + 2, u => 2 * u * chebT (n + 1) u - chebT n u

private lemma chebT_cos_pair (n : ℕ) (θ : ℝ) :
    chebT n (Real.cos θ) = Real.cos ((n : ℝ) * θ) ∧
      chebT (n + 1) (Real.cos θ) = Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
  induction n with
  | zero => simp [chebT]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    simp only [chebT]
    rw [ih.1, ih.2]
    have hp : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have hm : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [hp, hm, Real.cos_add, Real.cos_sub]
    ring

lemma chebT_cos (n : ℕ) (θ : ℝ) : chebT n (Real.cos θ) = Real.cos ((n : ℝ) * θ) :=
  (chebT_cos_pair n θ).1

/-- Degree-11 Chebyshev polynomial `P₁₀(u)` supported on modes `{0, 1, 9, 10, 11}` for `k = 10`. -/
noncomputable def k10ChebPoly (u : ℝ) : ℝ :=
  1 + (-1027 / 1000 : ℝ) * u + (583 / 1000 : ℝ) * chebT 9 u +
    (-493 / 500 : ℝ) * chebT 10 u + (91 / 200 : ℝ) * chebT 11 u

/-- Exact Markov–Lukács sum-of-squares certificate proving `0 ≤ k10ChebPoly u` on `[-1, 1]`. -/
lemma k10ChebPoly_nonneg_of_mem_Icc {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    0 ≤ k10ChebPoly u := by
  let A0 : ℝ := ((101161 / 100737 : ℝ) + (-331013 / 471744 : ℝ) * u + (-19404985 / 1611792 : ℝ) * u ^ 2 + (27071 / 2457 : ℝ) * u ^ 3 + (19391417 / 1208844 : ℝ) * u ^ 4 + (-37822 / 2457 : ℝ) * u ^ 5)
  let A1 : ℝ := ((2025540096 / 14952492991 : ℝ) + (279451079 / 364694951 : ℝ) * u + (64676520228 / 14952492991 : ℝ) * u ^ 2 + (-1685367744 / 364694951 : ℝ) * u ^ 3 + (-91636800560 / 14952492991 : ℝ) * u ^ 4 + (2158831488 / 364694951 : ℝ) * u ^ 5)
  let A2 : ℝ := ((-9044503219247 / 13403787577488 : ℝ) + (46731415789 / 106379266488 : ℝ) * u + (-1008337463869 / 1675473447186 : ℝ) * u ^ 2 + (133797974963 / 62054572118 : ℝ) * u ^ 3 + (4359284358241 / 1675473447186 : ℝ) * u ^ 4 + (-306260337038 / 93081858177 : ℝ) * u ^ 5)
  let A3 : ℝ := ((-239744209871 / 688824623484 : ℝ) + (-38444356239961 / 14120904781422 : ℝ) * u + (479488419742 / 172206155871 : ℝ) * u ^ 2 + (20405093354234 / 7060452390711 : ℝ) * u ^ 3 + (-479488419742 / 172206155871 : ℝ) * u ^ 4 + (6269372966888 / 7060452390711 : ℝ) * u ^ 5)
  let A4 : ℝ := ((1 : ℝ) + (-12476883069901900 / 11905326085138753 : ℝ) * u + (-8 : ℝ) * u ^ 2 + (49907532279607600 / 11905326085138753 : ℝ) * u ^ 3 + (8 : ℝ) * u ^ 4 + (-39926025823686080 / 11905326085138753 : ℝ) * u ^ 5)
  let A5 : ℝ := ((5 : ℝ) * u + (-20 : ℝ) * u ^ 3 + (16 : ℝ) * u ^ 5)
  let B0 : ℝ := ((4 / 3 : ℝ) + (2341 / 5904 : ℝ) * u + (-2 / 3 : ℝ) * u ^ 2 + (-479 / 246 : ℝ) * u ^ 3 + (706 / 369 : ℝ) * u ^ 5)
  let B1 : ℝ := ((-912 / 20375 : ℝ) + (246157 / 167075 : ℝ) * u + (1824 / 20375 : ℝ) * u ^ 2 + (-69672 / 167075 : ℝ) * u ^ 3 + (-214624 / 835375 : ℝ) * u ^ 5)
  let B2 : ℝ := ((-149176 / 128801 : ℝ) + (-52395545 / 31685046 : ℝ) * u + (420602 / 128801 : ℝ) * u ^ 2 + (59261410 / 15842523 : ℝ) * u ^ 3 + (-163000 / 128801 : ℝ) * u ^ 4 + (-29197256 / 15842523 : ℝ) * u ^ 5)
  let B3 : ℝ := ((175071 / 761131 : ℝ) + (-426261034 / 93619113 : ℝ) * u + (-1400568 / 761131 : ℝ) * u ^ 2 + (956091232 / 93619113 : ℝ) * u ^ 3 + (1400568 / 761131 : ℝ) * u ^ 4 + (-465291824 / 93619113 : ℝ) * u ^ 5)
  let B4 : ℝ := ((1 : ℝ) + (79639001 / 51763566 : ℝ) * u + (-8 : ℝ) * u ^ 2 + (-159278002 / 25881783 : ℝ) * u ^ 3 + (8 : ℝ) * u ^ 4 + (637112008 / 129408915 : ℝ) * u ^ 5)
  let B5 : ℝ := ((5 : ℝ) * u + (-20 : ℝ) * u ^ 3 + (16 : ℝ) * u ^ 5)
  have hsos : k10ChebPoly u =
      (1 + u) * ((2457 / 1250 : ℝ) * A0 ^ 2 + (364694951 / 113218560000 : ℝ) * A1 ^ 2 + (837736723593 / 766315265788750 : ℝ) * A2 ^ 2 + (57402051957 / 56413247380000 : ℝ) * A3 ^ 2 + (11905326085138753 / 18639594311477040000 : ℝ) * A4 ^ 2 + (14647504429153302979223 / 21613881401047703296440000 : ℝ) * A5 ^ 2) +
      (1 - u) * ((3 / 5000 : ℝ) * B0 ^ 2 + (163 / 276480 : ℝ) * B1 ^ 2 + (128801 / 203750000 : ℝ) * B2 ^ 2 + (761131 / 1288010000 : ℝ) * B3 ^ 2 + (210421 / 380565500 : ℝ) * B4 ^ 2 + (78508332929 / 159172965450000 : ℝ) * B5 ^ 2) := by
    dsimp [A0, A1, A2, A3, A4, A5, B0, B1, B2, B3, B4, B5]
    unfold k10ChebPoly
    simp only [chebT]
    ring
  have hsum1 : 0 ≤ (2457 / 1250 : ℝ) * A0 ^ 2 + (364694951 / 113218560000 : ℝ) * A1 ^ 2 + (837736723593 / 766315265788750 : ℝ) * A2 ^ 2 + (57402051957 / 56413247380000 : ℝ) * A3 ^ 2 + (11905326085138753 / 18639594311477040000 : ℝ) * A4 ^ 2 + (14647504429153302979223 / 21613881401047703296440000 : ℝ) * A5 ^ 2 := by positivity
  have hsum2 : 0 ≤ (3 / 5000 : ℝ) * B0 ^ 2 + (163 / 276480 : ℝ) * B1 ^ 2 + (128801 / 203750000 : ℝ) * B2 ^ 2 + (761131 / 1288010000 : ℝ) * B3 ^ 2 + (210421 / 380565500 : ℝ) * B4 ^ 2 + (78508332929 / 159172965450000 : ℝ) * B5 ^ 2 := by positivity
  have hleft : 0 ≤ 1 + u := by linarith
  have hright : 0 ≤ 1 - u := by linarith
  rw [hsos]
  exact add_nonneg (mul_nonneg hleft hsum1) (mul_nonneg hright hsum2)

/-- Exact Markov–Lukács sum-of-squares certificate proving `k10ChebPoly u ≤ 1 / 25` on `[4/5, 1]`. -/
lemma k10ChebPoly_le_of_ge_four_fifths {u : ℝ} (hu1 : (4 / 5 : ℝ) ≤ u) (hu2 : u ≤ 1) :
    k10ChebPoly u ≤ 1 / 25 := by
  let A0 : ℝ := ((28724824579 / 84050000000 : ℝ) + (-2246404848923 / 1968000000000 : ℝ) * (10 * u - 9) + (-1605022368407 / 3362000000000 : ℝ) * (10 * u - 9) ^ 2 + (332 / 41 : ℝ) * (10 * u - 9) ^ 3 + (6031036402087 / 2521500000000 : ℝ) * (10 * u - 9) ^ 4 + (-368 / 41 : ℝ) * (10 * u - 9) ^ 5)
  let A1 : ℝ := ((2714320944673941195280320 / 294931191666002207375342911 : ℝ) + (-4697965523046990454259929 / 7193443699170785545740071 : ℝ) * (10 * u - 9) + (1358378744855227716403784136 / 294931191666002207375342911 : ℝ) * (10 * u - 9) ^ 2 + (6528691672436928000000000 / 7193443699170785545740071 : ℝ) * (10 * u - 9) ^ 3 + (-1818409848992767465059126368 / 294931191666002207375342911 : ℝ) * (10 * u - 9) ^ 4 + (11191824748624128000000000 / 7193443699170785545740071 : ℝ) * (10 * u - 9) ^ 5)
  let A2 : ℝ := ((-61684872303300121384107563557160781903 / 202893015216643561784967123972250000000 : ℝ) + (1197266357882835784871541343401 / 811572060866574247139868495889 : ℝ) * (10 * u - 9) + (-90484889109182549954617779422026718097 / 25361626902080445223120890496531250000 : ℝ) * (10 * u - 9) ^ 2 + (1984366389082210986310732944292 / 811572060866574247139868495889 : ℝ) * (10 * u - 9) ^ 3 + (141208142913343440400859560415089218097 / 25361626902080445223120890496531250000 : ℝ) * (10 * u - 9) ^ 4 + (-4296865839511190439367345682592 / 811572060866574247139868495889 : ℝ) * (10 * u - 9) ^ 5)
  let A3 : ℝ := ((-1187133521087932803967299127537176774161 / 5326750325201402916142901050847000000000 : ℝ) + (-924895786000244654245221638675186132548207 / 1048304463999636093896922926806689600000000 : ℝ) * (10 * u - 9) + (1187133521087932803967299127537176774161 / 665843790650175364517862631355875000000 : ℝ) * (10 * u - 9) ^ 2 + (-1171713141999027533548624214938193067451793 / 262076115999909023474230731701672400000000 : ℝ) * (10 * u - 9) ^ 3 + (-1187133521087932803967299127537176774161 / 665843790650175364517862631355875000000 : ℝ) * (10 * u - 9) ^ 4 + (2220017605998663627445547141744882667451793 / 327595144999886279342788414627090500000000 : ℝ) * (10 * u - 9) ^ 5)
  let A4 : ℝ := ((1 : ℝ) + (-107985999495835691147566409360735596645016028418524715 / 42313642338365745831350047313450187849743200107494472 : ℝ) * (10 * u - 9) + (-8 : ℝ) * (10 * u - 9) ^ 2 + (107985999495835691147566409360735596645016028418524715 / 10578410584591436457837511828362546962435800026873618 : ℝ) * (10 * u - 9) ^ 3 + (8 : ℝ) * (10 * u - 9) ^ 4 + (-43194399798334276459026563744294238658006411367409886 / 5289205292295718228918755914181273481217900013436809 : ℝ) * (10 * u - 9) ^ 5)
  let A5 : ℝ := ((5 : ℝ) * (10 * u - 9) + (-20 : ℝ) * (10 * u - 9) ^ 3 + (16 : ℝ) * (10 * u - 9) ^ 5)
  let B0 : ℝ := ((13 / 102 : ℝ) + (27003298804459 / 200736000000000 : ℝ) * (10 * u - 9) + (-103 / 51 : ℝ) * (10 * u - 9) ^ 2 + (-23442606084853 / 8364000000000 : ℝ) * (10 * u - 9) ^ 3 + (256 / 51 : ℝ) * (10 * u - 9) ^ 4 + (36171165692279 / 6273000000000 : ℝ) * (10 * u - 9) ^ 5)
  let B1 : ℝ := ((-97493967082819200000000 / 1033141677776505262577951 : ℝ) + (180273777850508497904868037 / 211794043944183578828479955 : ℝ) * (10 * u - 9) + (-3881645322461356800000000 / 1033141677776505262577951 : ℝ) * (10 * u - 9) ^ 2 + (-416655141418201134886338696 / 211794043944183578828479955 : ℝ) * (10 * u - 9) ^ 3 + (5435511008835993600000000 / 1033141677776505262577951 : ℝ) * (10 * u - 9) ^ 4 + (550418595451721491341385504 / 211794043944183578828479955 : ℝ) * (10 * u - 9) ^ 5)
  let B2 : ℝ := ((-2415051933555047251559020 / 4693906713492458965695991 : ℝ) + (1592349057010116050183294171083054243 / 739008672972252739559176823040000000 : ℝ) * (10 * u - 9) + (-8843024812514375781703786 / 4693906713492458965695991 : ℝ) * (10 * u - 9) ^ 2 + (-2447839470322139316114770211787054243 / 184752168243063184889794205760000000 : ℝ) * (10 * u - 9) ^ 3 + (18230838239499293713095768 / 4693906713492458965695991 : ℝ) * (10 * u - 9) ^ 4 + (2875584676978150949080508232139054243 / 230940210303828981112242757200000000 : ℝ) * (10 * u - 9) ^ 5)
  let B3 : ℝ := ((86663295010635361765757811 / 120675115998307392628746433 : ℝ) + (-188518478244238074484240385228492507 / 57924055679187548461798287840000000 : ℝ) * (10 * u - 9) + (-693306360085082894126062488 / 120675115998307392628746433 : ℝ) * (10 * u - 9) ^ 2 + (72670366885862977560643809548492507 / 14481013919796887115449571960000000 : ℝ) * (10 * u - 9) ^ 3 + (693306360085082894126062488 / 120675115998307392628746433 : ℝ) * (10 * u - 9) ^ 4 + (-14746311206675429098845521708492507 / 18101267399746108894311964950000000 : ℝ) * (10 * u - 9) ^ 5)
  let B4 : ℝ := ((1 : ℝ) + (1776414804933449411004551684734104977 / 1190386521425658105191406914546250000 : ℝ) * (10 * u - 9) + (-8 : ℝ) * (10 * u - 9) ^ 2 + (-1776414804933449411004551684734104977 / 297596630356414526297851728636562500 : ℝ) * (10 * u - 9) ^ 3 + (8 : ℝ) * (10 * u - 9) ^ 4 + (1776414804933449411004551684734104977 / 371995787945518157872314660795703125 : ℝ) * (10 * u - 9) ^ 5)
  let B5 : ℝ := ((5 : ℝ) * (10 * u - 9) + (-20 : ℝ) * (10 * u - 9) ^ 3 + (16 : ℝ) * (10 * u - 9) ^ 5)
  have hsos : (1 / 25 : ℝ) - k10ChebPoly u =
      (1 + (10 * u - 9)) * ((41 / 10000 : ℝ) * A0 ^ 2 + (7193443699170785545740071 / 944640000000000000000000000 : ℝ) * A1 ^ 2 + (811572060866574247139868495889 / 120921788583060905023890593510000 : ℝ) * A2 ^ 2 + (5326750325201402916142901050847 / 2028930152166435617849671239722500 : ℝ) * A3 ^ 2 + (1763068430765239409639585304727091160405966671145603 / 545991908333143798904647357711817500000000000000000000 : ℝ) * A4 ^ 2 + (1603168711049415171004230681440690157033111076318413926439270543153357148511 / 1066938491561892281137491443008646486631274790710473111480000000000000000000000 : ℝ) * A5 ^ 2) +
      (1 - (10 * u - 9)) * ((51 / 5000 : ℝ) * B0 ^ 2 + (1033141677776505262577951 / 94003200000000000000000000 : ℝ) * B1 ^ 2 + (4693906713492458965695991 / 1291427097220631578222438750 : ℝ) * B2 ^ 2 + (362025347994922177886239299 / 117347667837311474142399775000 : ℝ) * B3 ^ 2 + (7742351358866068976854679119 / 6033755799915369631437321650000 : ℝ) * B4 ^ 2 + (9731980372890473113453809530427827934436632477286711 / 9995437543106965977671205580061952000000000000000000000 : ℝ) * B5 ^ 2) := by
    dsimp [A0, A1, A2, A3, A4, A5, B0, B1, B2, B3, B4, B5]
    unfold k10ChebPoly
    simp only [chebT]
    ring
  have hsum1 : 0 ≤ (41 / 10000 : ℝ) * A0 ^ 2 + (7193443699170785545740071 / 944640000000000000000000000 : ℝ) * A1 ^ 2 + (811572060866574247139868495889 / 120921788583060905023890593510000 : ℝ) * A2 ^ 2 + (5326750325201402916142901050847 / 2028930152166435617849671239722500 : ℝ) * A3 ^ 2 + (1763068430765239409639585304727091160405966671145603 / 545991908333143798904647357711817500000000000000000000 : ℝ) * A4 ^ 2 + (1603168711049415171004230681440690157033111076318413926439270543153357148511 / 1066938491561892281137491443008646486631274790710473111480000000000000000000000 : ℝ) * A5 ^ 2 := by positivity
  have hsum2 : 0 ≤ (51 / 5000 : ℝ) * B0 ^ 2 + (1033141677776505262577951 / 94003200000000000000000000 : ℝ) * B1 ^ 2 + (4693906713492458965695991 / 1291427097220631578222438750 : ℝ) * B2 ^ 2 + (362025347994922177886239299 / 117347667837311474142399775000 : ℝ) * B3 ^ 2 + (7742351358866068976854679119 / 6033755799915369631437321650000 : ℝ) * B4 ^ 2 + (9731980372890473113453809530427827934436632477286711 / 9995437543106965977671205580061952000000000000000000000 : ℝ) * B5 ^ 2 := by positivity
  have hleft : 0 ≤ 1 + (10 * u - 9) := by linarith
  have hright : 0 ≤ 1 - (10 * u - 9) := by linarith
  have hdiff_nn : 0 ≤ (1 / 25 : ℝ) - k10ChebPoly u := by
    rw [hsos]
    exact add_nonneg (mul_nonneg hleft hsum1) (mul_nonneg hright hsum2)
  linarith

/-- Fastest-runner trigonometric minorant `h₁₀(y) = k10ChebPoly (cos(2π y))` for `k = 10`. -/
noncomputable def k10FastestPoly (y : ℝ) : ℝ :=
  k10ChebPoly (Real.cos (2 * Real.pi * y))

lemma k10FastestPoly_eq_high_sum (y : ℝ) :
    k10FastestPoly y =
      1 + (-1027 / 1000 : ℝ) * Real.cos (2 * Real.pi * y) +
        ∑ r ∈ ({9, 10, 11} : Finset ℤ),
          (if r = 9 then (583 / 1000 : ℝ)
           else if r = 10 then (-493 / 500 : ℝ)
           else (91 / 200 : ℝ)) * Real.cos (2 * Real.pi * (r : ℝ) * y) := by
  unfold k10FastestPoly k10ChebPoly
  rw [chebT_cos 9 (2 * Real.pi * y), chebT_cos 10 (2 * Real.pi * y), chebT_cos 11 (2 * Real.pi * y)]
  have h9 : (9 : ℤ) ∉ ({10, 11} : Finset ℤ) := by decide
  have h10 : (10 : ℤ) ∉ ({11} : Finset ℤ) := by decide
  rw [Finset.sum_insert h9, Finset.sum_insert h10, Finset.sum_singleton]
  simp only [↓reduceIte]
  have hne10_9 : (10 : ℤ) ≠ 9 := by decide
  have hne11_9 : (11 : ℤ) ≠ 9 := by decide
  have hne11_10 : (11 : ℤ) ≠ 10 := by decide
  simp only [hne10_9, hne11_9, hne11_10, ↓reduceIte]
  have ha9 : ((9 : ℕ) : ℝ) * (2 * Real.pi * y) = 2 * Real.pi * ((9 : ℤ) : ℝ) * y := by norm_num; ring
  have ha10 : ((10 : ℕ) : ℝ) * (2 * Real.pi * y) = 2 * Real.pi * ((10 : ℤ) : ℝ) * y := by norm_num; ring
  have ha11 : ((11 : ℕ) : ℝ) * (2 * Real.pi * y) = 2 * Real.pi * ((11 : ℤ) : ℝ) * y := by norm_num; ring
  rw [ha9, ha10, ha11]
  ring

lemma k10FastestPoly_le_five (y : ℝ) : k10FastestPoly y ≤ 5 := by
  unfold k10FastestPoly k10ChebPoly
  rw [chebT_cos 9 (2 * Real.pi * y), chebT_cos 10 (2 * Real.pi * y), chebT_cos 11 (2 * Real.pi * y)]
  have t1 : (-1027 / 1000 : ℝ) * Real.cos (2 * Real.pi * y) ≤ 1027 / 1000 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * y)]
  have t9 : (583 / 1000 : ℝ) * Real.cos (((9 : ℕ) : ℝ) * (2 * Real.pi * y)) ≤ 583 / 1000 :=
    mul_le_of_le_one_right (by norm_num) (Real.cos_le_one _)
  have t10 : (-493 / 500 : ℝ) * Real.cos (((10 : ℕ) : ℝ) * (2 * Real.pi * y)) ≤ 493 / 500 := by
    have hneg : -Real.cos (((10 : ℕ) : ℝ) * (2 * Real.pi * y)) ≤ 1 :=
      neg_le.mp (Real.neg_one_le_cos _)
    calc
      (-493 / 500 : ℝ) * Real.cos (((10 : ℕ) : ℝ) * (2 * Real.pi * y))
        = (493 / 500 : ℝ) * (-Real.cos (((10 : ℕ) : ℝ) * (2 * Real.pi * y))) := by ring
      _ ≤ (493 / 500 : ℝ) * 1 := mul_le_mul_of_nonneg_left hneg (by norm_num)
      _ = 493 / 500 := mul_one _
  have t11 : (91 / 200 : ℝ) * Real.cos (((11 : ℕ) : ℝ) * (2 * Real.pi * y)) ≤ 91 / 200 :=
    mul_le_of_le_one_right (by norm_num) (Real.cos_le_one _)
  linarith

/-- **Unconditional `k = 10` Barely-Lonely Odd Signed-Relation Theorem**:
every `10` ordered positive integer speeds `0 < v₀ < ⋯ < v₉` with `MaxLonelinessAtMost v (1 / 10)`
satisfy an odd signed relation of odd support cardinality at most `9`, closing the `n = 10` gap of
Yi–Gill–Kim–Bu Corollary 1.16(b) and removing the support-`4` hypothesis of Corollary 18.4. -/
theorem ten_runners_barely_lonely_odd_signed_relation
    {v : Fin 10 → ℤ} (hv : IsPositiveStrictMono v)
    (hml : MaxLonelinessAtMost v (1 / 10 : ℝ)) :
    ∃ c : Fin 10 → ℤ, IsOddSignedRelation v c ∧ (signedSupport c).card ≤ 9 := by
  suffices hex : ∃ c : Fin 10 → ℤ, IsOddSignedRelation v c by
    rcases hex with ⟨c, hc⟩
    have hle10 : (signedSupport c).card ≤ 10 :=
      le_trans (Finset.card_le_univ _) (by simp)
    rcases hc.2 with ⟨t, ht⟩
    exact ⟨c, hc, by omega⟩
  by_contra hno_ex
  have hno : NoOddSignedRelation v := fun c hc ↦ hno_ex ⟨c, hc⟩
  rcases cos_pi_div_five_and_tan_pi_div_ten_bounds with ⟨hcos_gt, h9tan_lt⟩
  let δ : Fin 10 → ℝ := fun _ ↦ (1 / 10 : ℝ)
  let w : Fin 9 → ℝ := fun _ ↦ Real.tan (Real.pi * (1 / 10 : ℝ)) ^ 2
  have hcont_k10 : Continuous k10FastestPoly := by
    have heq : k10FastestPoly = fun y ↦
        1 + (-1027 / 1000 : ℝ) * Real.cos (2 * Real.pi * y) +
          ∑ r ∈ ({9, 10, 11} : Finset ℤ),
            (if r = 9 then (583 / 1000 : ℝ)
             else if r = 10 then (-493 / 500 : ℝ)
             else (91 / 200 : ℝ)) * Real.cos (2 * Real.pi * (r : ℝ) * y) :=
      funext k10FastestPoly_eq_high_sum
    rw [heq]
    refine (continuous_const.add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add ?_
    refine continuous_finsetSum ({9, 10, 11} : Finset ℤ) fun r _ ↦ continuous_const.mul ?_
    exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hh_nn : ∀ y : ℝ, 0 ≤ k10FastestPoly y := fun y ↦
    k10ChebPoly_nonneg_of_mem_Icc (Real.neg_one_le_cos _) (Real.cos_le_one _)
  have hh_small : ∀ y : ℝ, distInt y ≤ (1 / 10 : ℝ) → k10FastestPoly y ≤ (1 / 25 : ℝ) := by
    intro y hy
    unfold k10FastestPoly
    have hcos_ge : Real.cos (2 * Real.pi * (1 / 10 : ℝ)) ≤ Real.cos (2 * Real.pi * y) :=
      cos_two_pi_le_of_distInt_le (by norm_num) hy
    have harg : 2 * Real.pi * (1 / 10 : ℝ) = Real.pi / 5 := by ring
    rw [harg] at hcos_ge
    exact k10ChebPoly_le_of_ge_four_fifths (le_of_lt (lt_of_lt_of_le hcos_gt hcos_ge))
      (Real.cos_le_one _)
  have hbridge := le_volume_goodTimesOpen_of_minorant
    (v := v) (δ := δ)
    (Ψ := fun t ↦ asymmetricMinorant w k10FastestPoly (1 / 25 : ℝ) (fun i ↦ t * (v i : ℝ)))
    (M := 5)
    (continuous_asymmetricMinorant w hcont_k10 (1 / 25 : ℝ) v)
    (fun t _ ↦ asymmetricMinorant_le_upper (fun _ ↦ sq_nonneg _)
      hh_nn k10FastestPoly_le_five (by norm_num) (by norm_num) _)
    (fun t _ hbad ↦ asymmetricMinorant_nonpos_of_exists_distInt_le (m := 9) (δ := δ)
      (fun _ ↦ by dsimp [δ]; norm_num) hh_nn (by norm_num) hh_small _ hbad)
  have hW_sum : (∑ _j : Fin 9, Real.tan (Real.pi * (1 / 10 : ℝ)) ^ 2) < 24 / 25 := by
    have harg : Real.pi * (1 / 10 : ℝ) = Real.pi / 10 := by ring
    rw [harg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact h9tan_lt
  have hW_le : (∑ j : Fin 9, w j) ≤ 1 - (1 / 25 : ℝ) := by
    dsimp [w]; linarith
  have hR_ge : ∀ r ∈ ({9, 10, 11} : Finset ℤ), ((9 : ℕ) : ℤ) ≤ |r| := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  have hint := integral_asymmetricMinorant_ge (m := 9) (by decide) hv hno
    (w := w) (fun _ ↦ sq_nonneg _)
    (ε₀ := (1 / 25 : ℝ)) (h₁ := (-1027 / 1000 : ℝ))
    (by norm_num) hW_le (by norm_num)
    (R := ({9, 10, 11} : Finset ℤ)) hR_ge
    (fun r ↦ if r = 9 then (583 / 1000 : ℝ) else if r = 10 then (-493 / 500 : ℝ) else (91 / 200 : ℝ))
    (h := k10FastestPoly) k10FastestPoly_eq_high_sum
  have hint_pos : 0 < (2 : ℝ)⁻¹ ^ 9 * (1 - (1 / 25 : ℝ) - ∑ j : Fin 9, w j) := by
    refine mul_pos (by positivity) ?_
    dsimp [w]; linarith
  have hvol_pos : 0 < (volume (goodTimesOpen v δ)).toReal :=
    pos_of_mul_pos_right (lt_of_lt_of_le hint_pos (le_trans hint hbridge)) (by norm_num)
  exact not_maxLonelinessAtMost_of_hasStrictLonelyTime
    (hasStrictLonelyTime_of_volume_pos hvol_pos) hml

/-- **Unconditional `k ≥ 10` Barely-Lonely Odd Signed-Relation Theorem**:
every `k ≥ 10` ordered positive integer speeds `0 < v₀ < ⋯ < v_{k-1}` with
`MaxLonelinessAtMost v (1 / k)` satisfy an odd signed relation `c ∈ {-1, 0, 1}^k`, extending
Yi–Gill–Kim–Bu Corollary 1.16(b) from `k ≥ 11` to all `k ≥ 10`. -/
theorem barely_lonely_odd_signed_relation {k : ℕ} (hk : 10 ≤ k)
    {v : Fin k → ℤ} (hv : IsPositiveStrictMono v)
    (hml : MaxLonelinessAtMost v (1 / (k : ℝ))) :
    ∃ c : Fin k → ℤ, IsOddSignedRelation v c := by
  by_cases hk10 : k = 10
  · subst hk10
    have hml10 : MaxLonelinessAtMost v (1 / 10 : ℝ) := by norm_num at hml; exact hml
    rcases ten_runners_barely_lonely_odd_signed_relation hv hml10 with ⟨c, hc, _⟩
    exact ⟨c, hc⟩
  · have hk11 : 11 ≤ k := by omega
    by_contra hno_ex
    have hno : NoOddSignedRelation v := fun c hc ↦ hno_ex ⟨c, hc⟩
    let δ₀ : ℝ := 1 / (k : ℝ)
    let w₀ : ℝ := Real.tan (Real.pi * δ₀) ^ 2
    have hkw_lt : (k : ℝ) * w₀ < 1 := by
      dsimp [w₀, δ₀]
      have harg : Real.pi * (1 / (k : ℝ)) = Real.pi / (k : ℝ) := by ring
      rw [harg]
      exact mul_tan_sq_pi_div_self_lt_one hk11
    have hcap : ((k : ℝ) - 8) * w₀ ≤ 1 := by
      have hw_nn : 0 ≤ w₀ := sq_nonneg _
      nlinarith
    have hint := integral_rieszPoly_const_ge hv hno (sq_nonneg _) hcap
    -- Pointwise `rieszPoly (fun _ ↦ w₀) (t v) ≤ 0` everywhere from `MaxLonelinessAtMost v δ₀`
    have hδ_half : δ₀ < 1 / 2 := by
      dsimp [δ₀]
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      have hkR : (11 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk11
      linarith
    have hriesz_nonpos : ∀ t : ℝ,
        rieszPoly (fun _ : Fin k ↦ w₀) (fun i ↦ t * (v i : ℝ)) ≤ 0 := by
      intro t
      rcases hml t with ⟨i₀, hi₀⟩
      unfold rieszPoly
      have hsin_le :
          Real.sin (Real.pi * (t * (v i₀ : ℝ))) ^ 2 ≤
            w₀ * Real.cos (Real.pi * (t * (v i₀ : ℝ))) ^ 2 :=
        sin_sq_le_tan_sq_mul_cos_sq_of_distInt_le hδ_half hi₀
      have hprod_le :
          (∏ j : Fin k, Real.sin (Real.pi * (t * (v j : ℝ))) ^ 2) ≤
            w₀ * (Real.cos (Real.pi * (t * (v i₀ : ℝ))) ^ 2 *
              ∏ j ∈ Finset.univ.erase i₀, Real.sin (Real.pi * (t * (v j : ℝ))) ^ 2) := by
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j : Fin k ↦ Real.sin (Real.pi * (t * (v j : ℝ))) ^ 2) (Finset.mem_univ i₀)]
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right hsin_le (Finset.prod_nonneg fun j _ ↦ sq_nonneg _)
      have hsingle :
          w₀ * (Real.cos (Real.pi * (t * (v i₀ : ℝ))) ^ 2 *
            ∏ j ∈ Finset.univ.erase i₀, Real.sin (Real.pi * (t * (v j : ℝ))) ^ 2) ≤
          ∑ i : Fin k, w₀ * (Real.cos (Real.pi * (t * (v i : ℝ))) ^ 2 *
            ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (t * (v j : ℝ))) ^ 2) :=
        Finset.single_le_sum
          (f := fun i : Fin k ↦ w₀ * (Real.cos (Real.pi * (t * (v i : ℝ))) ^ 2 *
            ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (t * (v j : ℝ))) ^ 2))
          (fun i _ ↦ mul_nonneg (sq_nonneg _)
            (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ ↦ sq_nonneg _)))
          (Finset.mem_univ i₀)
      linarith
    have hcont : Continuous (fun t : ℝ ↦ rieszPoly (fun _ : Fin k ↦ w₀) (fun i ↦ t * (v i : ℝ))) := by
      unfold rieszPoly
      have hsin : ∀ i : Fin k, Continuous (fun t : ℝ ↦ Real.sin (Real.pi * (t * (v i : ℝ))) ^ 2) :=
        fun i ↦ (Real.continuous_sin.comp
          (continuous_const.mul (continuous_id.mul continuous_const))).pow 2
      have hcos : ∀ i : Fin k, Continuous (fun t : ℝ ↦ Real.cos (Real.pi * (t * (v i : ℝ))) ^ 2) :=
        fun i ↦ (Real.continuous_cos.comp
          (continuous_const.mul (continuous_id.mul continuous_const))).pow 2
      refine Continuous.sub (continuous_finsetProd Finset.univ fun i _ ↦ hsin i) ?_
      refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul ?_
      exact (hcos i).mul (continuous_finsetProd (Finset.univ.erase i) fun j _ ↦ hsin j)
    have hint_le0 :
        (∫ t in (0 : ℝ)..1, rieszPoly (fun _ : Fin k ↦ w₀) (fun i ↦ t * (v i : ℝ))) ≤ 0 := by
      have hm := intervalIntegral.integral_mono_on zero_le_one
        (hcont.intervalIntegrable 0 1)
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 1)
        (fun t _ ↦ hriesz_nonpos t)
      simpa using hm
    have hint_pos : 0 < (2 : ℝ)⁻¹ ^ k * (1 - (k : ℝ) * w₀) :=
      mul_pos (by positivity) (by linarith)
    linarith

end TruthMines.LonelyRunnerSpectralGap
