/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.LittlewoodConjecture.NonPeriodicGaussWindowAndBiquadraticFieldOstrowski

/-!
# Two-Sided Ostrowski Natural-Extension Matrix, `Bad(ℝ)`-Free Zero-Run Forcing, and Symmetric Ostrowski Green's-Kernel Convolution

This module unifies the alternating inhomogeneous Ostrowski–Descombes symbolic expansion
(`InhomogeneousOstrowskiZeroRunsAndDualPrefixMixing.lean`) with the non-periodic `SL₂(ℤ)`
Gauss-convergent determinant duality (`NonPeriodicGaussWindowAndBiquadraticFieldOstrowski.lean`)
and advances the 1930 real Littlewood conjecture campaign across four axes:

1. **Exact Two-Sided Ostrowski Natural-Extension Matrix & Single-Convergent Zero-Digit Forcing**:
   for **every** continued-fraction partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero
   `Bad(ℝ)` hypothesis) and every `β ∈ ℝ`, we prove the fundamental identity
   `Q_{N+1} D_N + Q_N D_{N+1} = 1` (`cfDen_cfAbsErr_fundamental_det`), decompose every Gauss
   convergent phase `(Q_N : ℝ) * β - R_N(β) = (-1)^N E_N(β)` into its exact nonnegative past part
   `q_N(β) D_N` plus future tail `Q_N z_N(β)` (`inhomOstrowski_twoSided_convergent_identity`),
   invert the `2 × 2` natural-extension matrix of determinant `-1` to reconstruct both `q_N(β)` and
   `z_N(β)` exactly from `(E_N(β), E_{N+1}(β) - d_N(β))`, prove `E_N(β) ∈ [-Q_N D_N, 1 - D_N]`
   together with zero past/future cancellation whenever `d_N(β) ≥ 1` or `d_{N-1}(β) ≥ 1`, and
   deduce that on bounded partial quotients `b_n ≤ B`, every single-convergent hit
   `‖Q_N β‖ ≤ 1 / (B + 1)³` forces `d_{N-1}(β) = 0 ∨ d_N(β) = 0`
   (`inhomOstrowskiTwoSidedErr_sandwich_and_digit_forcing`).
2. **Universal `Bad(ℝ)`-Free Midpoint Zero-Run Theorem, Rational-Linear Lifting on `(ℝ \ ℚ) × ℝ`,
   and Quadratic-Field Bilinear Lifting on `ℚ(α) + ℚ(α)β`**:
   taking the midpoint `N = m + L` of any consecutive zero run of length `2 L + 2` simultaneously
   screens both the past Ostrowski sum `q_N(β) D_N < 2^{-⌊(L+1)/2⌋}` and the future remainder
   `Q_N |z_N(β)| < 2^{-⌊(L+3)/2⌋}` **without any `Bad(ℝ)` hypothesis on `α`**
   (`universal_midpoint_twoSided_convergent_bound`), proving that arbitrarily long consecutive
   zero runs (`HasArbitrarilyLongInhomOstrowskiZeroRuns α β`, dropping both `α ∈ Bad(ℝ)` and the
   nonzero-predecessor condition `d_{m-1} ≠ 0`) unconditionally force `GaussWindowOriginCluster α β`
   and `LittlewoodPair α β` on all of `(ℝ \ ℚ) × ℝ`
   (`gaussWindow_and_littlewoodPair_of_arbitrarily_long_ostrowski_zero_runs`), lift across every
   rational-linear plane `r₀ + r₁ α + r₂ β` (`r₂ ≠ 0`) on `(ℝ \ ℚ) × ℝ` to give universal digit
   syndeticity for any putative counterexample on `ℝ²`
   (`littlewoodPair_universal_of_rat_linear_ostrowski_zero_runs`,
   `universal_syndetic_ostrowski_digits_of_not_littlewoodPair`), and lift across the full 4D
   bilinear space `ℚ(α) + ℚ(α)β` for every quadratic irrational `α` and arbitrary real `β ∈ ℝ`
   (`littlewoodPair_quadratic_bilinear_of_ostrowski_zero_runs`).
3. **Exact Symmetric Ostrowski Green's-Kernel Identity & Closed-Form Metallic / Base-`(1 + √2)`
   Toeplitz Convolution**:
   for every `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`), `β ∈ ℝ`, `u ≤ U`, and Ostrowski integer
   `q = ∑_{j=u}^U c_j Q_j`, we prove the exact bilinear Green's-kernel expansion
   `q β - R(q, β) = q_u(β)(q θ - P(q)) + (-1)^{U+1} q z_{U+1}(β) + ∑_{j,k ∈ [u,U]} c_j d_k(β) K_b(j, k)`
   with symmetric kernel `K_b(j, k) = (-1)^{max(j,k)} Q_{min(j,k)} D_{max(j,k)}`
   (`ostrowski_greens_kernel_word_identity`, `ostrowski_greens_kernel_exact_identity`), establish
   exponential boundary screening `< 2 / 2^{⌊L/2⌋}` and entire Ostrowski suffix phase-cloud collapse
   on zero windows (`ostrowski_greens_kernel_window_screening`,
   `ostrowski_suffix_cloud_collapse_of_zero_window`), and derive the exact closed-form Toeplitz +
   rank-1 Hankel decomposition
   `K_{const c}(j, k) = ((-1)^{max(j,k)} θ_c^{|j-k|} + (-1)^{j+k} θ_c^{j+k+2}) / √(c² + 4)` for all
   metallic continued fractions `b_n ≡ c` and `(√2, √3)`
   (`metallic_ostrowski_greens_kernel_closed_form`,
   `sqrt2_sqrt3_ostrowski_toeplitz_convolution_approx`).
4. **Two-Sided Scale-`N` Window Converse & Quantitative Multiplicative Pigeonhole (`p · β`)
   Infinite Zero-Run Forcing**:
   conversely, on bounded partial quotients `1 ≤ b_n ≤ B`, every small 2D window
   `max(‖Q_N β‖, ‖Q_{N+1} β‖) ≤ 1 / (4 (B + 1)^{L+1})` forces a symmetric two-sided zero run
   `[N - L, N + L)` centered at `N` in either `+β` or `-β`
   (`twoSided_zero_run_of_small_convergent_window`), and combining 2D torus Dirichlet approximation
   with the infinite pigeonhole principle proves that for **every** `α ∈ Bad(ℝ)` (`b_n ≤ B`),
   **every** `β ∈ ℝ`, and **every** `L ≥ 1`, there exists a single fixed integer multiplier
   `1 ≤ p ≤ 16 (B + 1)^{2 L + 2}` and sign `σ ∈ {±1}` such that `σ p β` exhibits **infinitely many**
   two-sided zero runs of length `2 L` (`bad_multiplicative_pigeonhole_infinite_twoSided_zero_runs`,
   `sqrt2_sqrt3_multiplicative_pigeonhole_infinite_twoSided_zero_runs`).
-/

namespace TruthMines.LittlewoodConjecture

open scoped BigOperators

/-! ## Section 1: Exact Two-Sided Ostrowski Natural-Extension Matrix & Convergent Phase Decomposition -/

/-- Canonical integer shift `R_N(β) = P_N q_N(β) - Q_N K_N(β) ∈ ℤ` isolating the two-sided
Ostrowski natural-extension phase `(Q_N : ℝ) * β - R_N(β) = (-1)^N E_N(β)`. -/
noncomputable def inhomOstrowskiConvRound (b : ℕ → ℕ) (β : ℝ) (N : ℕ) : ℤ :=
  (cfNum b N : ℤ) * (inhomOstrowskiConv b β N : ℤ) -
    (cfDen b N : ℤ) * inhomOstrowskiShift b β N

/-- Exact two-sided Ostrowski natural-extension phase
`E_N(β) = q_N(β) D_N + Q_N z_N(β) ∈ [-Q_N D_N, 1 - D_N] ⊂ (-1, 1)`, decomposing `(Q_N : ℝ) * β`
modulo `ℤ` into its nonnegative past Ostrowski coordinate `q_N(β) D_N` plus its future remainder
coordinate `Q_N z_N(β)`. -/
noncomputable def inhomOstrowskiTwoSidedErr (b : ℕ → ℕ) (β : ℝ) (N : ℕ) : ℝ :=
  (inhomOstrowskiConv b β N : ℝ) * cfAbsErr b N +
    (cfDen b N : ℝ) * inhomOstrowskiRem b β N

private lemma neg_one_pow_sq_ts (N : ℕ) :
    ((-1 : ℝ) ^ N) * ((-1 : ℝ) ^ N) = 1 := by
  rw [← pow_add, show N + N = 2 * N by omega, pow_mul]
  norm_num

private lemma cfDen_le_and_lt_succ_ts {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    (∀ k : ℕ, cfDen b k ≤ cfDen b (k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → cfDen b k < cfDen b (k + 1)) := by
  have hlt : ∀ k : ℕ, 1 ≤ k → cfDen b k < cfDen b (k + 1) := by
    intro k hk
    rcases k with _ | m
    · omega
    · have hrec : cfDen b (m + 1 + 1) = b (m + 1) * cfDen b (m + 1) + cfDen b m := rfl
      have hpos : 1 ≤ cfDen b m := (cfDen_pos hb m).1
      have hmul : cfDen b (m + 1) ≤ b (m + 1) * cfDen b (m + 1) :=
        Nat.le_mul_of_pos_left _ (hb (m + 1))
      rw [hrec]; omega
  refine ⟨fun k => ?_, hlt⟩
  rcases k with _ | m
  · dsimp [cfDen]; exact hb 0
  · exact le_of_lt (hlt (m + 1) (by omega))

private lemma cfDen_mono_ts {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ {a c : ℕ}, a ≤ c → cfDen b a ≤ cfDen b c := by
  intro a c
  induction c with
  | zero =>
      intro hle
      have ha0 : a = 0 := by omega
      subst ha0; exact le_rfl
  | succ j ih =>
      intro hle
      by_cases haj : a = j + 1
      · subst haj; exact le_rfl
      · exact le_trans (ih (by omega)) ((cfDen_le_and_lt_succ_ts hb).1 j)

private lemma cfDen_double_step_two_pow_ts {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ (J N : ℕ), 2 ^ J * cfDen b N ≤ cfDen b (N + 2 * J)
  | 0, N => by simp
  | J + 1, N => by
      have ih := cfDen_double_step_two_pow_ts hb J N
      have hidx : N + 2 * (J + 1) = (N + 2 * J) + 2 := by omega
      rw [hidx]
      have hrec : cfDen b (N + 2 * J + 2) =
          b (N + 2 * J + 1) * cfDen b (N + 2 * J + 1) + cfDen b (N + 2 * J) := rfl
      have hle1 : cfDen b (N + 2 * J) ≤ cfDen b (N + 2 * J + 1) :=
        (cfDen_le_and_lt_succ_ts hb).1 (N + 2 * J)
      have hmul : cfDen b (N + 2 * J) ≤ b (N + 2 * J + 1) * cfDen b (N + 2 * J + 1) :=
        le_trans hle1 (Nat.le_mul_of_pos_left _ (hb (N + 2 * J + 1)))
      have h2 : 2 * cfDen b (N + 2 * J) ≤ cfDen b (N + 2 * J + 2) := by rw [hrec]; omega
      calc 2 ^ (J + 1) * cfDen b N = 2 * (2 ^ J * cfDen b N) := by rw [pow_succ']; ring
        _ ≤ 2 * cfDen b (N + 2 * J) := Nat.mul_le_mul_left 2 ih
        _ ≤ cfDen b (N + 2 * J + 2) := h2

private lemma cfDen_ge_add_one_ts {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ n : ℕ, n ≤ cfDen b n
  | 0 => Nat.zero_le _
  | 1 => by dsimp [cfDen]; exact hb 0
  | n + 2 => by
      have ih := cfDen_ge_add_one_ts hb (n + 1)
      have hpos : 1 ≤ cfDen b n := (cfDen_pos hb n).1
      have hrec : cfDen b (n + 2) = b (n + 1) * cfDen b (n + 1) + cfDen b n := rfl
      have hmul : n + 1 ≤ b (n + 1) * cfDen b (n + 1) :=
        le_trans ih (Nat.le_mul_of_pos_left _ (hb (n + 1)))
      rw [hrec]; omega

private lemma cfDen_bounded_ratio_pow_ts {b : ℕ → ℕ} {B : ℕ}
    (hb : ∀ n, 1 ≤ b n) (hB : ∀ n, b n ≤ B) :
    ∀ (m k : ℕ), cfDen b (k + m) ≤ (B + 1) ^ m * cfDen b k
  | 0, k => by simp
  | m + 1, k => by
      have ih := cfDen_bounded_ratio_pow_ts hb hB m k
      have hstep : cfDen b (k + m + 1) ≤ (B + 1) * cfDen b (k + m) := by
        rcases eq_zero_or_pos (k + m) with hz | hpos
        · rw [hz]
          have h0 : cfDen b 0 = 1 := rfl
          have h1 : cfDen b 1 = b 0 := rfl
          rw [h0, h1, mul_one]; exact le_trans (hB 0) (Nat.le_succ B)
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
          rw [hj]
          have hrec : cfDen b (j + 2) = b (j + 1) * cfDen b (j + 1) + cfDen b j := rfl
          have hle1 : cfDen b j ≤ cfDen b (j + 1) := (cfDen_le_and_lt_succ_ts hb).1 j
          have hle2 : b (j + 1) * cfDen b (j + 1) ≤ B * cfDen b (j + 1) :=
            Nat.mul_le_mul_right _ (hB (j + 1))
          rw [hrec]
          calc b (j + 1) * cfDen b (j + 1) + cfDen b j
              ≤ B * cfDen b (j + 1) + 1 * cfDen b (j + 1) := by omega
            _ = (B + 1) * cfDen b (j + 1) := by ring
      have hidx : k + (m + 1) = k + m + 1 := by omega
      rw [hidx]
      calc cfDen b (k + m + 1) ≤ (B + 1) * cfDen b (k + m) := hstep
        _ ≤ (B + 1) * ((B + 1) ^ m * cfDen b k) := Nat.mul_le_mul_left _ ih
        _ = (B + 1) ^ (m + 1) * cfDen b k := by rw [pow_succ']; ring

private lemma cfAbsErr_rec_and_bounds_ts {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    cfAbsErr b n = (b (n + 1) : ℝ) * cfAbsErr b (n + 1) + cfAbsErr b (n + 2) ∧
      cfSignedErr b n = (-1 : ℝ) ^ n * cfAbsErr b n ∧
      0 < cfAbsErr b n ∧
      1 / (cfDen b (n + 2) : ℝ) < cfAbsErr b n ∧
      cfAbsErr b n < 1 / (cfDen b (n + 1) : ℝ) := by
  have hrec : cfAbsErr b n = (b (n + 1) : ℝ) * cfAbsErr b (n + 1) + cfAbsErr b (n + 2) := by
    have hsrec : cfSignedErr b (n + 2) =
        (b (n + 1) : ℝ) * cfSignedErr b (n + 1) + cfSignedErr b n := by
      dsimp [cfSignedErr, cfDen, cfNum]; push_cast; ring
    dsimp [cfAbsErr]
    rw [hsrec, pow_succ (-1 : ℝ) (n + 1), pow_succ (-1 : ℝ) n]
    ring
  have hsign : cfSignedErr b n = (-1 : ℝ) ^ n * cfAbsErr b n := by
    dsimp [cfAbsErr]
    rw [← mul_assoc, neg_one_pow_sq_ts, one_mul]
  let θ : ℝ := cfReal (cfShift b (n + 1))
  have hθ : 0 < θ ∧ θ < 1 := cfReal_pos_and_lt_one (fun k => hb (n + 1 + k))
  have hQn1_pos : (0 : ℝ) < (cfDen b (n + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (n + 1)).1
  have hQn_pos : (0 : ℝ) < (cfDen b n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb n).1
  let D : ℝ := (cfDen b (n + 1) : ℝ) + θ * (cfDen b n : ℝ)
  have hD_pos : 0 < D := add_pos hQn1_pos (mul_pos hθ.1 hQn_pos)
  have hexact : cfAbsErr b n = 1 / D := by
    dsimp [cfAbsErr, cfSignedErr]
    rw [cfReal_mobius hb n]
    change (-1 : ℝ) ^ n *
        ((cfDen b n : ℝ) * (((cfNum b (n + 1) : ℝ) + θ * (cfNum b n : ℝ)) / D) -
          (cfNum b n : ℝ)) = 1 / D
    have hdet : (cfNum b (n + 1) : ℝ) * (cfDen b n : ℝ) -
        (cfNum b n : ℝ) * (cfDen b (n + 1) : ℝ) = (-1 : ℝ) ^ n := by
      exact_mod_cast cf_det_alternating b n
    rw [eq_div_iff (ne_of_gt hD_pos)]
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hmulD :
        ((cfDen b n : ℝ) * (((cfNum b (n + 1) : ℝ) + θ * (cfNum b n : ℝ)) / D) -
            (cfNum b n : ℝ)) * D = (-1 : ℝ) ^ n := by
      calc ((cfDen b n : ℝ) * (((cfNum b (n + 1) : ℝ) + θ * (cfNum b n : ℝ)) / D) -
              (cfNum b n : ℝ)) * D
          = (cfDen b n : ℝ) * (((cfNum b (n + 1) : ℝ) + θ * (cfNum b n : ℝ)) / D * D) -
              (cfNum b n : ℝ) * ((cfDen b (n + 1) : ℝ) + θ * (cfDen b n : ℝ)) := by
            dsimp [D]; ring
        _ = (cfNum b (n + 1) : ℝ) * (cfDen b n : ℝ) -
              (cfNum b n : ℝ) * (cfDen b (n + 1) : ℝ) := by
            rw [div_mul_cancel₀ _ hD_ne]; ring
        _ = (-1 : ℝ) ^ n := hdet
    calc (-1 : ℝ) ^ n *
            ((cfDen b n : ℝ) * (((cfNum b (n + 1) : ℝ) + θ * (cfNum b n : ℝ)) / D) -
              (cfNum b n : ℝ)) * D
        = (-1 : ℝ) ^ n *
            (((cfDen b n : ℝ) * (((cfNum b (n + 1) : ℝ) + θ * (cfNum b n : ℝ)) / D) -
              (cfNum b n : ℝ)) * D) := by ring
      _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ n := by rw [hmulD]
      _ = 1 := neg_one_pow_sq_ts n
  have hD_gt : (cfDen b (n + 1) : ℝ) < D := by
    dsimp [D]; linarith [mul_pos hθ.1 hQn_pos]
  have hD_lt_Qn2 : D < (cfDen b (n + 2) : ℝ) := by
    have hsum_le : cfDen b (n + 1) + cfDen b n ≤ cfDen b (n + 2) := by
      have hr : cfDen b (n + 2) = b (n + 1) * cfDen b (n + 1) + cfDen b n := rfl
      have hm : cfDen b (n + 1) ≤ b (n + 1) * cfDen b (n + 1) :=
        Nat.le_mul_of_pos_left _ (hb (n + 1))
      omega
    have hsum_real : (cfDen b (n + 1) : ℝ) + (cfDen b n : ℝ) ≤ (cfDen b (n + 2) : ℝ) := by
      exact_mod_cast hsum_le
    have hθQ : θ * (cfDen b n : ℝ) < (cfDen b n : ℝ) := by
      calc θ * (cfDen b n : ℝ) < 1 * (cfDen b n : ℝ) :=
            mul_lt_mul_of_pos_right hθ.2 hQn_pos
        _ = (cfDen b n : ℝ) := one_mul _
    dsimp [D]; linarith
  refine ⟨hrec, hsign, ?_, ?_, ?_⟩
  · rw [hexact]; exact div_pos one_pos hD_pos
  · rw [hexact]; exact one_div_lt_one_div_of_lt hD_pos hD_lt_Qn2
  · rw [hexact]; exact one_div_lt_one_div_of_lt hQn1_pos hD_gt

/-- **Fundamental Continued-Fraction Natural-Extension Determinant Identity**:
for every partial-quotient sequence `b : ℕ → ℕ` and every `N : ℕ`,
`Q_{N+1} · cfAbsErr b N + Q_N · cfAbsErr b (N + 1) = 1`. -/
theorem cfDen_cfAbsErr_fundamental_det (b : ℕ → ℕ) (N : ℕ) :
    (cfDen b (N + 1) : ℝ) * cfAbsErr b N + (cfDen b N : ℝ) * cfAbsErr b (N + 1) = 1 := by
  have hdet : (cfNum b (N + 1) : ℝ) * (cfDen b N : ℝ) -
      (cfNum b N : ℝ) * (cfDen b (N + 1) : ℝ) = (-1 : ℝ) ^ N := by
    exact_mod_cast cf_det_alternating b N
  dsimp [cfAbsErr, cfSignedErr]
  rw [pow_succ (-1 : ℝ) N]
  calc (cfDen b (N + 1) : ℝ) * ((-1 : ℝ) ^ N * ((cfDen b N : ℝ) * cfReal b - (cfNum b N : ℝ))) +
          (cfDen b N : ℝ) *
            (((-1 : ℝ) ^ N * -1) * ((cfDen b (N + 1) : ℝ) * cfReal b - (cfNum b (N + 1) : ℝ)))
      = (-1 : ℝ) ^ N *
          ((cfNum b (N + 1) : ℝ) * (cfDen b N : ℝ) -
            (cfNum b N : ℝ) * (cfDen b (N + 1) : ℝ)) := by ring
    _ = (-1 : ℝ) ^ N * (-1 : ℝ) ^ N := by rw [hdet]
    _ = 1 := neg_one_pow_sq_ts N

/-- **Exact Two-Sided Ostrowski Natural-Extension Matrix & Inverse Identities**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero `Bad(ℝ)` hypothesis),
every `β ∈ ℝ`, and every scale `N : ℕ`:
1. `(Q_N : ℝ) * β - R_N(β) = (-1)^N * E_N(β)` where `E_N(β) = q_N(β) D_N + Q_N z_N(β)`,
2. `E_{N+1}(β) = d_N(β) + q_N(β) D_{N+1} - Q_{N+1} z_N(β)`,
3. **Exact Past Reconstruction**: `(q_N(β) : ℝ) = Q_{N+1} E_N(β) + Q_N (E_{N+1}(β) - d_N(β))`,
4. **Exact Future Reconstruction**: `z_N(β) = D_{N+1} E_N(β) - D_N (E_{N+1}(β) - d_N(β))`,
5. **Exact Integer Determinant**: `(-1)^N (Q_N R_{N+1}(β) - Q_{N+1} R_N(β)) = q_{N+1}(β)`. -/
theorem inhomOstrowski_twoSided_convergent_identity {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) (N : ℕ) :
    ((cfDen b N : ℝ) * β - (inhomOstrowskiConvRound b β N : ℝ) =
        (-1 : ℝ) ^ N * inhomOstrowskiTwoSidedErr b β N) ∧
      (inhomOstrowskiTwoSidedErr b β (N + 1) =
        (inhomOstrowskiDigit b β N : ℝ) +
          (inhomOstrowskiConv b β N : ℝ) * cfAbsErr b (N + 1) -
          (cfDen b (N + 1) : ℝ) * inhomOstrowskiRem b β N) ∧
      ((inhomOstrowskiConv b β N : ℝ) =
        (cfDen b (N + 1) : ℝ) * inhomOstrowskiTwoSidedErr b β N +
          (cfDen b N : ℝ) *
            (inhomOstrowskiTwoSidedErr b β (N + 1) - (inhomOstrowskiDigit b β N : ℝ))) ∧
      (inhomOstrowskiRem b β N =
        cfAbsErr b (N + 1) * inhomOstrowskiTwoSidedErr b β N -
          cfAbsErr b N *
            (inhomOstrowskiTwoSidedErr b β (N + 1) - (inhomOstrowskiDigit b β N : ℝ))) ∧
      ((-1 : ℤ) ^ N *
          ((cfDen b N : ℤ) * inhomOstrowskiConvRound b β (N + 1) -
            (cfDen b (N + 1) : ℤ) * inhomOstrowskiConvRound b β N) =
        (inhomOstrowskiConv b β (N + 1) : ℤ)) := by
  have hfwd := gauss_convergent_forward_inhomogeneous_identity b N
    (inhomOstrowskiConv b β N : ℤ) (inhomOstrowskiShift b β N) β
  have htel := (inhomOstrowskiDigit_spec hb β).2.2.2.1 N
  have hdet := cfDen_cfAbsErr_fundamental_det b N
  have hphase :
      (cfDen b N : ℝ) * β - (inhomOstrowskiConvRound b β N : ℝ) =
        (-1 : ℝ) ^ N * inhomOstrowskiTwoSidedErr b β N := by
    change (cfDen b N : ℝ) * β -
        (((cfNum b N : ℤ) * (inhomOstrowskiConv b β N : ℤ) -
          (cfDen b N : ℤ) * inhomOstrowskiShift b β N : ℤ) : ℝ) = _
    rw [hfwd]
    rw [Int.cast_natCast]
    rw [htel, pow_succ (-1 : ℝ) N]
    dsimp [inhomOstrowskiTwoSidedErr]
    ring
  have hq_succ :
      inhomOstrowskiConv b β (N + 1) =
        inhomOstrowskiConv b β N + inhomOstrowskiDigit b β N * cfDen b N := by
    dsimp [inhomOstrowskiConv]
    rw [Finset.sum_range_succ]
  have hz_succ :
      inhomOstrowskiRem b β (N + 1) =
        (inhomOstrowskiDigit b β N : ℝ) * cfAbsErr b N - inhomOstrowskiRem b β N := rfl
  have hstep :
      inhomOstrowskiTwoSidedErr b β (N + 1) =
        (inhomOstrowskiDigit b β N : ℝ) +
          (inhomOstrowskiConv b β N : ℝ) * cfAbsErr b (N + 1) -
          (cfDen b (N + 1) : ℝ) * inhomOstrowskiRem b β N := by
    dsimp [inhomOstrowskiTwoSidedErr]
    rw [hq_succ, hz_succ]
    push_cast
    calc ((inhomOstrowskiConv b β N : ℝ) + (inhomOstrowskiDigit b β N : ℝ) * (cfDen b N : ℝ)) *
            cfAbsErr b (N + 1) +
          (cfDen b (N + 1) : ℝ) *
            ((inhomOstrowskiDigit b β N : ℝ) * cfAbsErr b N - inhomOstrowskiRem b β N)
        = (inhomOstrowskiDigit b β N : ℝ) *
            ((cfDen b (N + 1) : ℝ) * cfAbsErr b N + (cfDen b N : ℝ) * cfAbsErr b (N + 1)) +
          (inhomOstrowskiConv b β N : ℝ) * cfAbsErr b (N + 1) -
          (cfDen b (N + 1) : ℝ) * inhomOstrowskiRem b β N := by ring
      _ = (inhomOstrowskiDigit b β N : ℝ) +
          (inhomOstrowskiConv b β N : ℝ) * cfAbsErr b (N + 1) -
          (cfDen b (N + 1) : ℝ) * inhomOstrowskiRem b β N := by rw [hdet, mul_one]
  have hinv_q :
      (inhomOstrowskiConv b β N : ℝ) =
        (cfDen b (N + 1) : ℝ) * inhomOstrowskiTwoSidedErr b β N +
          (cfDen b N : ℝ) *
            (inhomOstrowskiTwoSidedErr b β (N + 1) - (inhomOstrowskiDigit b β N : ℝ)) := by
    rw [hstep]
    dsimp [inhomOstrowskiTwoSidedErr]
    calc (inhomOstrowskiConv b β N : ℝ)
        = (inhomOstrowskiConv b β N : ℝ) * 1 := (mul_one _).symm
      _ = (inhomOstrowskiConv b β N : ℝ) *
            ((cfDen b (N + 1) : ℝ) * cfAbsErr b N + (cfDen b N : ℝ) * cfAbsErr b (N + 1)) := by
          rw [hdet]
      _ = (cfDen b (N + 1) : ℝ) *
            ((inhomOstrowskiConv b β N : ℝ) * cfAbsErr b N +
              (cfDen b N : ℝ) * inhomOstrowskiRem b β N) +
          (cfDen b N : ℝ) *
            ((inhomOstrowskiDigit b β N : ℝ) +
              (inhomOstrowskiConv b β N : ℝ) * cfAbsErr b (N + 1) -
              (cfDen b (N + 1) : ℝ) * inhomOstrowskiRem b β N -
              (inhomOstrowskiDigit b β N : ℝ)) := by ring
  have hinv_z :
      inhomOstrowskiRem b β N =
        cfAbsErr b (N + 1) * inhomOstrowskiTwoSidedErr b β N -
          cfAbsErr b N *
            (inhomOstrowskiTwoSidedErr b β (N + 1) - (inhomOstrowskiDigit b β N : ℝ)) := by
    rw [hstep]
    dsimp [inhomOstrowskiTwoSidedErr]
    calc inhomOstrowskiRem b β N
        = 1 * inhomOstrowskiRem b β N := (one_mul _).symm
      _ = ((cfDen b (N + 1) : ℝ) * cfAbsErr b N + (cfDen b N : ℝ) * cfAbsErr b (N + 1)) *
            inhomOstrowskiRem b β N := by rw [hdet]
      _ = cfAbsErr b (N + 1) *
            ((inhomOstrowskiConv b β N : ℝ) * cfAbsErr b N +
              (cfDen b N : ℝ) * inhomOstrowskiRem b β N) -
          cfAbsErr b N *
            ((inhomOstrowskiDigit b β N : ℝ) +
              (inhomOstrowskiConv b β N : ℝ) * cfAbsErr b (N + 1) -
              (cfDen b (N + 1) : ℝ) * inhomOstrowskiRem b β N -
              (inhomOstrowskiDigit b β N : ℝ)) := by ring
  have hint_det :
      (-1 : ℤ) ^ N *
          ((cfDen b N : ℤ) * inhomOstrowskiConvRound b β (N + 1) -
            (cfDen b (N + 1) : ℤ) * inhomOstrowskiConvRound b β N) =
        (inhomOstrowskiConv b β (N + 1) : ℤ) := by
    have hK_succ :
        inhomOstrowskiShift b β (N + 1) =
          inhomOstrowskiShift b β N +
            (inhomOstrowskiDigit b β N : ℤ) * (cfNum b N : ℤ) := by
      dsimp [inhomOstrowskiShift]
      rw [Finset.sum_range_succ]
      ring
    have hcf_det := cf_det_alternating b N
    have heven_z : ((-1 : ℤ) ^ N) * ((-1 : ℤ) ^ N) = 1 := by
      rw [← pow_add, show N + N = 2 * N by omega, pow_mul]; norm_num
    dsimp [inhomOstrowskiConvRound]
    rw [hq_succ, hK_succ]
    push_cast
    calc (-1 : ℤ) ^ N *
            ((cfDen b N : ℤ) *
              ((cfNum b (N + 1) : ℤ) *
                ((inhomOstrowskiConv b β N : ℤ) + (inhomOstrowskiDigit b β N : ℤ) * (cfDen b N : ℤ)) -
                (cfDen b (N + 1) : ℤ) *
                  (inhomOstrowskiShift b β N + (inhomOstrowskiDigit b β N : ℤ) * (cfNum b N : ℤ))) -
              (cfDen b (N + 1) : ℤ) *
                ((cfNum b N : ℤ) * (inhomOstrowskiConv b β N : ℤ) -
                  (cfDen b N : ℤ) * inhomOstrowskiShift b β N))
        = ((-1 : ℤ) ^ N *
            ((cfNum b (N + 1) : ℤ) * (cfDen b N : ℤ) -
              (cfNum b N : ℤ) * (cfDen b (N + 1) : ℤ))) *
            ((inhomOstrowskiConv b β N : ℤ) +
              (inhomOstrowskiDigit b β N : ℤ) * (cfDen b N : ℤ)) := by ring
      _ = ((-1 : ℤ) ^ N * (-1 : ℤ) ^ N) *
            ((inhomOstrowskiConv b β N : ℤ) +
              (inhomOstrowskiDigit b β N : ℤ) * (cfDen b N : ℤ)) := by rw [hcf_det]
      _ = (inhomOstrowskiConv b β N : ℤ) +
            (inhomOstrowskiDigit b β N : ℤ) * (cfDen b N : ℤ) := by rw [heven_z, one_mul]
  exact ⟨hphase, hstep, hinv_q, hinv_z, hint_det⟩

private lemma nearestIntDist_eq_min_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    nearestIntDist x = min |x| (1 - |x|) := by
  have hle_abs : nearestIntDist x ≤ |x| := by
    simpa using nearestIntDist_le_abs_sub_int x 0
  have hle_one_sub : nearestIntDist x ≤ 1 - |x| := by
    rcases le_total 0 x with hnn | hnp
    · have h1 := nearestIntDist_le_abs_sub_int x 1
      have hx1 : x ≤ 1 := (abs_le.mp hx).2
      rw [abs_of_nonneg hnn]
      have : |x - ((1 : ℤ) : ℝ)| = 1 - x := by
        push_cast; rw [abs_of_nonpos (by linarith)]; ring
      linarith
    · have h1 := nearestIntDist_le_abs_sub_int x (-1)
      have hx1 : -1 ≤ x := (abs_le.mp hx).1
      rw [abs_of_nonpos hnp]
      have : |x - ((-1 : ℤ) : ℝ)| = 1 + x := by
        push_cast; rw [abs_of_nonneg (by linarith)]; ring
      linarith
  apply le_antisymm (le_min hle_abs hle_one_sub)
  let k : ℤ := round x
  have hnd : nearestIntDist x = |x - (k : ℝ)| := rfl
  rw [hnd]
  rcases eq_or_ne k 0 with hk0 | hkne0
  · rw [hk0]; simp
  · have hk_abs_ge1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne0
      exact_mod_cast this
    have htri : |(k : ℝ)| - |x| ≤ |x - (k : ℝ)| := by
      have h := abs_add_le (x - (k : ℝ)) (-x)
      have hid : (x - (k : ℝ)) + (-x) = -(k : ℝ) := by ring
      rw [hid, abs_neg, abs_neg] at h
      linarith
    exact le_trans (min_le_right _ _) (by linarith)

/-- **Two-Sided Ostrowski Natural-Extension Sandwich & Single-Convergent Zero-Digit Forcing**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero `Bad(ℝ)` hypothesis),
every `β ∈ ℝ`, and every scale `N : ℕ`:
1. `-(cfDen b N : ℝ) * cfAbsErr b N ≤ E_N(β)` and `E_N(β) ≤ 1 - cfAbsErr b N` (with `|E_N(β)| < 1`
   and `nearestIntDist ((cfDen b N : ℝ) * β) = min |E_N(β)| (1 - |E_N(β)|)`),
2. **Zero Past/Future Cancellation at Nonzero Current Digit**: whenever `1 ≤ d_N(β)`,
   `cfAbsErr b (N + 1) ≤ z_N(β)` and `(cfDen b N : ℝ) * cfAbsErr b (N + 1) ≤ E_N(β)`,
3. **Zero Upper-Boundary Approach at Nonzero Previous Digit**: whenever `1 ≤ N` and
   `1 ≤ d_{N-1}(β)`, `(cfDen b (N - 1) : ℝ) * cfAbsErr b N < 1 - E_N(β)`,
4. **1D Single-Convergent Zero-Digit Forcing on Bounded Partial Quotients**: if `∀ n, b n ≤ B` and
   `1 ≤ N`, then `‖Q_N β‖ ≤ 1 / (B + 1)³` forces `d_{N-1}(β) = 0 ∨ d_N(β) = 0`. -/
theorem inhomOstrowskiTwoSidedErr_sandwich_and_digit_forcing {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) (N : ℕ) :
    (-(cfDen b N : ℝ) * cfAbsErr b N ≤ inhomOstrowskiTwoSidedErr b β N ∧
        inhomOstrowskiTwoSidedErr b β N ≤ 1 - cfAbsErr b N ∧
        |inhomOstrowskiTwoSidedErr b β N| < 1 ∧
        nearestIntDist ((cfDen b N : ℝ) * β) =
          min |inhomOstrowskiTwoSidedErr b β N| (1 - |inhomOstrowskiTwoSidedErr b β N|)) ∧
      (1 ≤ inhomOstrowskiDigit b β N →
        cfAbsErr b (N + 1) ≤ inhomOstrowskiRem b β N ∧
          (cfDen b N : ℝ) * cfAbsErr b (N + 1) ≤ inhomOstrowskiTwoSidedErr b β N) ∧
      (1 ≤ N → 1 ≤ inhomOstrowskiDigit b β (N - 1) →
        (cfDen b (N - 1) : ℝ) * cfAbsErr b N < 1 - inhomOstrowskiTwoSidedErr b β N) ∧
      (∀ B : ℕ, (∀ n, b n ≤ B) → 1 ≤ N →
        nearestIntDist ((cfDen b N : ℝ) * β) ≤ 1 / ((B : ℝ) + 1) ^ 3 →
          inhomOstrowskiDigit b β (N - 1) = 0 ∨ inhomOstrowskiDigit b β N = 0) := by
  have hDN_pos := (cfAbsErr_rec_and_bounds_ts hb N).2.2.1
  have hDN1_pos := (cfAbsErr_rec_and_bounds_ts hb (N + 1)).2.2.1
  have hDN_lt := (cfAbsErr_rec_and_bounds_ts hb N).2.2.2.2
  have hdet := cfDen_cfAbsErr_fundamental_det b N
  have hQN_pos : (0 : ℝ) < (cfDen b N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb N).1
  have hQN1_pos : (0 : ℝ) < (cfDen b (N + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (N + 1)).1
  -- Direct induction establishing `-D_m ≤ z_m`, upper cap bound, and `1 ≤ d_m → D_{m+1} ≤ z_m`
  have hrem_inv :
      ∀ m : ℕ,
        -cfAbsErr b m ≤ inhomOstrowskiRem b β m ∧
          inhomOstrowskiRem b β m ≤
            ((if m = 0 then b 0 - 1
              else if inhomOstrowskiDigit b β (m - 1) = 0 then b m else b m - 1 : ℕ) : ℝ) *
              cfAbsErr b m + cfAbsErr b (m + 1) ∧
          (1 ≤ inhomOstrowskiDigit b β m → cfAbsErr b (m + 1) ≤ inhomOstrowskiRem b β m) := by
    intro m
    induction m with
    | zero =>
        have hdet0 := cfDen_cfAbsErr_fundamental_det b 0
        have hQ0 : cfDen b 0 = 1 := rfl
        have hQ1 : cfDen b 1 = b 0 := rfl
        rw [hQ0, hQ1] at hdet0
        push_cast at hdet0
        have hb0 : 1 ≤ b 0 := hb 0
        have hcap0 :
            ((b 0 - 1 : ℕ) : ℝ) * cfAbsErr b 0 + cfAbsErr b 1 = 1 - cfAbsErr b 0 := by
          rw [Nat.cast_sub hb0, Nat.cast_one]; linarith
        have hf0 : 0 ≤ Int.fract (β + cfAbsErr b 0) := Int.fract_nonneg _
        have hf1 : Int.fract (β + cfAbsErr b 0) < 1 := Int.fract_lt_one _
        have hz0_lo : -cfAbsErr b 0 ≤ inhomOstrowskiRem b β 0 := by
          dsimp [inhomOstrowskiRem]; linarith
        have hz0_hi : inhomOstrowskiRem b β 0 ≤
            ((b 0 - 1 : ℕ) : ℝ) * cfAbsErr b 0 + cfAbsErr b 1 := by
          dsimp [inhomOstrowskiRem]; linarith
        refine ⟨hz0_lo, ?_, ?_⟩
        · simpa using hz0_hi
        · intro hd0
          change 1 ≤ inhomOstrowskiDigitAt b 0 (inhomOstrowskiRem b β 0) at hd0
          dsimp [inhomOstrowskiDigitAt] at hd0
          by_cases hlt : inhomOstrowskiRem b β 0 < cfAbsErr b 1
          · simp [hlt] at hd0
          · linarith
    | succ k ih =>
        obtain ⟨hk_lo, _, _⟩ := ih
        have hDk_pos := (cfAbsErr_rec_and_bounds_ts hb k).2.2.1
        have hrec_k := (cfAbsErr_rec_and_bounds_ts hb k).1
        have hbk1 : 1 ≤ b (k + 1) := hb (k + 1)
        have hsub_k :
            ((b (k + 1) - 1 : ℕ) : ℝ) * cfAbsErr b (k + 1) + cfAbsErr b (k + 2) =
              cfAbsErr b k - cfAbsErr b (k + 1) := by
          rw [Nat.cast_sub hbk1, Nat.cast_one, hrec_k]; ring
        -- Bounds on `z_{k+1}` from `d_k = inhomOstrowskiDigit b β k`
        have hstep_z :
            -cfAbsErr b (k + 1) ≤ inhomOstrowskiRem b β (k + 1) ∧
              inhomOstrowskiRem b β (k + 1) ≤
                ((if inhomOstrowskiDigit b β k = 0 then b (k + 1) else b (k + 1) - 1 : ℕ) : ℝ) *
                  cfAbsErr b (k + 1) + cfAbsErr b (k + 2) := by
          let z := inhomOstrowskiRem b β k
          change -cfAbsErr b (k + 1) ≤ (inhomOstrowskiDigitAt b k z : ℝ) * cfAbsErr b k - z ∧
            (inhomOstrowskiDigitAt b k z : ℝ) * cfAbsErr b k - z ≤
              ((if inhomOstrowskiDigitAt b k z = 0 then b (k + 1) else b (k + 1) - 1 : ℕ) : ℝ) *
                cfAbsErr b (k + 1) + cfAbsErr b (k + 2)
          by_cases hev : k % 2 = 0
          · dsimp [inhomOstrowskiDigitAt]
            simp only [hev, ↓reduceIte]
            by_cases hlt : z < cfAbsErr b (k + 1)
            · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_mul, zero_sub]
              exact ⟨by linarith, by linarith [hk_lo, hrec_k]⟩
            · simp only [hlt, ↓reduceIte]
              push Not at hlt
              let t : ℝ := (z - cfAbsErr b (k + 1)) / cfAbsErr b k
              have ht_nn : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hDk_pos)
              have hfl_le : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht_nn
              have ht_lt : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
              have hz_lo : (Nat.floor t : ℝ) * cfAbsErr b k + cfAbsErr b (k + 1) ≤ z := by
                have := (le_div_iff₀ hDk_pos).mp hfl_le
                linarith
              have hz_hi : z < ((Nat.floor t : ℝ) + 1) * cfAbsErr b k + cfAbsErr b (k + 1) := by
                have := (div_lt_iff₀ hDk_pos).mp ht_lt
                linarith
              have hne : Nat.floor ((z - cfAbsErr b (k + 1)) / cfAbsErr b k) + 1 ≠ 0 := by omega
              dsimp [t] at hz_lo hz_hi
              simp only [hne, ↓reduceIte]
              rw [hsub_k]
              push_cast
              exact ⟨by linarith, by linarith⟩
          · dsimp [inhomOstrowskiDigitAt]
            simp only [hev, ↓reduceIte]
            by_cases hle : z ≤ cfAbsErr b (k + 1)
            · simp only [hle, ↓reduceIte, Nat.cast_zero, zero_mul, zero_sub]
              exact ⟨by linarith, by linarith [hk_lo, hrec_k]⟩
            · simp only [hle, ↓reduceIte]
              push Not at hle
              let t : ℝ := (z - cfAbsErr b (k + 1)) / cfAbsErr b k
              have ht_pos : 0 < t := div_pos (by linarith) hDk_pos
              have ht_le_c : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
              have hc_lt : (Nat.ceil t : ℝ) < t + 1 := Nat.ceil_lt_add_one (le_of_lt ht_pos)
              have hz_hi : z ≤ (Nat.ceil t : ℝ) * cfAbsErr b k + cfAbsErr b (k + 1) := by
                have := (div_le_iff₀ hDk_pos).mp ht_le_c
                linarith
              have hz_lo : ((Nat.ceil t : ℝ) - 1) * cfAbsErr b k + cfAbsErr b (k + 1) < z := by
                have h1 : (Nat.ceil t : ℝ) - 1 < t := by linarith
                have := (lt_div_iff₀ hDk_pos).mp h1
                linarith
              have hne : Nat.ceil ((z - cfAbsErr b (k + 1)) / cfAbsErr b k) ≠ 0 :=
                ne_of_gt (Nat.ceil_pos.mpr ht_pos)
              dsimp [t] at hz_lo hz_hi
              simp only [hne, ↓reduceIte]
              rw [hsub_k]
              exact ⟨by linarith, by linarith⟩
        have hd_pos_imp :
            1 ≤ inhomOstrowskiDigit b β (k + 1) →
              cfAbsErr b (k + 2) ≤ inhomOstrowskiRem b β (k + 1) := by
          intro hd1
          change 1 ≤ inhomOstrowskiDigitAt b (k + 1) (inhomOstrowskiRem b β (k + 1)) at hd1
          dsimp [inhomOstrowskiDigitAt] at hd1
          by_cases hev1 : (k + 1) % 2 = 0
          · simp only [hev1, ↓reduceIte] at hd1
            by_cases hlt : inhomOstrowskiRem b β (k + 1) < cfAbsErr b (k + 2)
            · simp [hlt] at hd1
            · linarith
          · simp only [hev1, ↓reduceIte] at hd1
            by_cases hle : inhomOstrowskiRem b β (k + 1) ≤ cfAbsErr b (k + 2)
            · simp [hle] at hd1
            · linarith
        refine ⟨hstep_z.1, ?_, hd_pos_imp⟩
        simpa using hstep_z.2
  obtain ⟨hz_lo, hz_hi, hz_of_dpos⟩ := hrem_inv N
  have hE_lo : -(cfDen b N : ℝ) * cfAbsErr b N ≤ inhomOstrowskiTwoSidedErr b β N := by
    dsimp [inhomOstrowskiTwoSidedErr]
    have hq_nn : (0 : ℝ) ≤ (inhomOstrowskiConv b β N : ℝ) * cfAbsErr b N :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt hDN_pos)
    have hz_mul : -(cfDen b N : ℝ) * cfAbsErr b N ≤ (cfDen b N : ℝ) * inhomOstrowskiRem b β N := by
      have := mul_le_mul_of_nonneg_left hz_lo (le_of_lt hQN_pos)
      linarith
    linarith
  have hE_hi_and_prev :
      inhomOstrowskiTwoSidedErr b β N ≤ 1 - cfAbsErr b N ∧
        (1 ≤ N → 1 ≤ inhomOstrowskiDigit b β (N - 1) →
          (cfDen b (N - 1) : ℝ) * cfAbsErr b N < 1 - inhomOstrowskiTwoSidedErr b β N) := by
    rcases N with _ | m
    · simp only [ ↓reduceIte] at hz_hi
      have hdet0 := cfDen_cfAbsErr_fundamental_det b 0
      have hQ0 : cfDen b 0 = 1 := rfl
      have hQ1 : cfDen b 1 = b 0 := rfl
      rw [hQ0, hQ1] at hdet0
      push_cast at hdet0
      have hb0 : 1 ≤ b 0 := hb 0
      have hcap0 :
          ((b 0 - 1 : ℕ) : ℝ) * cfAbsErr b 0 + cfAbsErr b 1 = 1 - cfAbsErr b 0 := by
        rw [Nat.cast_sub hb0, Nat.cast_one]; linarith
      have hE0 : inhomOstrowskiTwoSidedErr b β 0 = inhomOstrowskiRem b β 0 := by
        dsimp [inhomOstrowskiTwoSidedErr, inhomOstrowskiConv, cfDen]; ring
      refine ⟨by linarith, fun h1 => by omega⟩
    · have hrec_Q : (cfDen b (m + 2) : ℝ) =
          (b (m + 1) : ℝ) * (cfDen b (m + 1) : ℝ) + (cfDen b m : ℝ) := by
        have : cfDen b (m + 2) = b (m + 1) * cfDen b (m + 1) + cfDen b m := rfl
        exact_mod_cast this
      have hdet1 := cfDen_cfAbsErr_fundamental_det b (m + 1)
      by_cases hdm0 : inhomOstrowskiDigit b β m = 0
      · have hq_eq : inhomOstrowskiConv b β (m + 1) = inhomOstrowskiConv b β m := by
          dsimp [inhomOstrowskiConv]; rw [Finset.sum_range_succ, hdm0, zero_mul, add_zero]
        have hq_le : (inhomOstrowskiConv b β (m + 1) : ℝ) ≤ (cfDen b m : ℝ) - 1 := by
          rw [hq_eq]
          have hlt := (inhomOstrowskiConv_ostrowskiDigit_eq hb β m).1
          have hle_nat : inhomOstrowskiConv b β m + 1 ≤ cfDen b m := hlt
          have hle_r : (inhomOstrowskiConv b β m : ℝ) + 1 ≤ (cfDen b m : ℝ) := by
            exact_mod_cast hle_nat
          linarith
        have hz_le : inhomOstrowskiRem b β (m + 1) ≤
            (b (m + 1) : ℝ) * cfAbsErr b (m + 1) + cfAbsErr b (m + 2) := by
          simpa [hdm0] using hz_hi
        have hE_le : inhomOstrowskiTwoSidedErr b β (m + 1) ≤ 1 - cfAbsErr b (m + 1) := by
          dsimp [inhomOstrowskiTwoSidedErr]
          calc (inhomOstrowskiConv b β (m + 1) : ℝ) * cfAbsErr b (m + 1) +
                  (cfDen b (m + 1) : ℝ) * inhomOstrowskiRem b β (m + 1)
              ≤ ((cfDen b m : ℝ) - 1) * cfAbsErr b (m + 1) +
                  (cfDen b (m + 1) : ℝ) *
                    ((b (m + 1) : ℝ) * cfAbsErr b (m + 1) + cfAbsErr b (m + 2)) :=
                add_le_add (mul_le_mul_of_nonneg_right hq_le (le_of_lt hDN_pos))
                  (mul_le_mul_of_nonneg_left hz_le (le_of_lt hQN_pos))
            _ = ((b (m + 1) : ℝ) * (cfDen b (m + 1) : ℝ) + (cfDen b m : ℝ)) * cfAbsErr b (m + 1) +
                  (cfDen b (m + 1) : ℝ) * cfAbsErr b (m + 2) - cfAbsErr b (m + 1) := by ring
            _ = ((cfDen b (m + 2) : ℝ) * cfAbsErr b (m + 1) +
                  (cfDen b (m + 1) : ℝ) * cfAbsErr b (m + 2)) - cfAbsErr b (m + 1) := by
                rw [hrec_Q]
            _ = 1 - cfAbsErr b (m + 1) := by rw [hdet1]
        refine ⟨hE_le, fun _ hd1 => ?_⟩
        simp only [Nat.add_sub_cancel] at hd1
        omega
      · have hq_le : (inhomOstrowskiConv b β (m + 1) : ℝ) ≤ (cfDen b (m + 1) : ℝ) - 1 := by
          have hlt := (inhomOstrowskiConv_ostrowskiDigit_eq hb β (m + 1)).1
          have hle_nat : inhomOstrowskiConv b β (m + 1) + 1 ≤ cfDen b (m + 1) := hlt
          have hle_r : (inhomOstrowskiConv b β (m + 1) : ℝ) + 1 ≤ (cfDen b (m + 1) : ℝ) := by
            exact_mod_cast hle_nat
          linarith
        have hbm1 : 1 ≤ b (m + 1) := hb (m + 1)
        have hz_le : inhomOstrowskiRem b β (m + 1) ≤
            ((b (m + 1) : ℝ) - 1) * cfAbsErr b (m + 1) + cfAbsErr b (m + 2) := by
          have h1 : inhomOstrowskiRem b β (m + 1) ≤
              ((b (m + 1) - 1 : ℕ) : ℝ) * cfAbsErr b (m + 1) + cfAbsErr b (m + 2) := by
            simpa [hdm0] using hz_hi
          rwa [Nat.cast_sub hbm1, Nat.cast_one] at h1
        have hE_le_strong :
            inhomOstrowskiTwoSidedErr b β (m + 1) ≤
              1 - ((cfDen b m : ℝ) + 1) * cfAbsErr b (m + 1) := by
          dsimp [inhomOstrowskiTwoSidedErr]
          calc (inhomOstrowskiConv b β (m + 1) : ℝ) * cfAbsErr b (m + 1) +
                  (cfDen b (m + 1) : ℝ) * inhomOstrowskiRem b β (m + 1)
              ≤ ((cfDen b (m + 1) : ℝ) - 1) * cfAbsErr b (m + 1) +
                  (cfDen b (m + 1) : ℝ) *
                    (((b (m + 1) : ℝ) - 1) * cfAbsErr b (m + 1) + cfAbsErr b (m + 2)) :=
                add_le_add (mul_le_mul_of_nonneg_right hq_le (le_of_lt hDN_pos))
                  (mul_le_mul_of_nonneg_left hz_le (le_of_lt hQN_pos))
            _ = (((b (m + 1) : ℝ) * (cfDen b (m + 1) : ℝ) + (cfDen b m : ℝ)) * cfAbsErr b (m + 1) +
                  (cfDen b (m + 1) : ℝ) * cfAbsErr b (m + 2)) -
                  ((cfDen b m : ℝ) + 1) * cfAbsErr b (m + 1) := by ring
            _ = ((cfDen b (m + 2) : ℝ) * cfAbsErr b (m + 1) +
                  (cfDen b (m + 1) : ℝ) * cfAbsErr b (m + 2)) -
                  ((cfDen b m : ℝ) + 1) * cfAbsErr b (m + 1) := by rw [hrec_Q]
            _ = 1 - ((cfDen b m : ℝ) + 1) * cfAbsErr b (m + 1) := by rw [hdet1]
        have hQm_nn : (0 : ℝ) ≤ (cfDen b m : ℝ) := Nat.cast_nonneg _
        have hQmD_nn : 0 ≤ (cfDen b m : ℝ) * cfAbsErr b (m + 1) :=
          mul_nonneg hQm_nn (le_of_lt hDN_pos)
        refine ⟨by linarith, fun _ _ => ?_⟩
        simp only [Nat.add_sub_cancel]
        linarith
  have hQD_lt_one : (cfDen b N : ℝ) * cfAbsErr b N < 1 := by
    have hle_Q : (cfDen b N : ℝ) ≤ (cfDen b (N + 1) : ℝ) := by
      exact_mod_cast (cfDen_le_and_lt_succ_ts hb).1 N
    calc (cfDen b N : ℝ) * cfAbsErr b N
        < (cfDen b N : ℝ) * (1 / (cfDen b (N + 1) : ℝ)) :=
          mul_lt_mul_of_pos_left hDN_lt hQN_pos
      _ = (cfDen b N : ℝ) / (cfDen b (N + 1) : ℝ) := mul_one_div _ _
      _ ≤ 1 := (div_le_one hQN1_pos).mpr hle_Q
  have habs_lt_one : |inhomOstrowskiTwoSidedErr b β N| < 1 :=
    abs_lt.mpr ⟨by linarith [hE_lo, hQD_lt_one], by linarith [hE_hi_and_prev.1, hDN_pos]⟩
  have hnd_eq :
      nearestIntDist ((cfDen b N : ℝ) * β) =
        min |inhomOstrowskiTwoSidedErr b β N| (1 - |inhomOstrowskiTwoSidedErr b β N|) := by
    have hphase := (inhomOstrowski_twoSided_convergent_identity hb β N).1
    have hshift :
        (cfDen b N : ℝ) * β =
          (-1 : ℝ) ^ N * inhomOstrowskiTwoSidedErr b β N +
            (inhomOstrowskiConvRound b β N : ℝ) := by linarith
    rw [hshift, nearestIntDist_add_int]
    have habs_sign :
        |(-1 : ℝ) ^ N * inhomOstrowskiTwoSidedErr b β N| =
          |inhomOstrowskiTwoSidedErr b β N| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [nearestIntDist_eq_min_of_abs_le_one (by rw [habs_sign]; exact le_of_lt habs_lt_one),
      habs_sign]
  have hdN_imp :
      1 ≤ inhomOstrowskiDigit b β N →
        cfAbsErr b (N + 1) ≤ inhomOstrowskiRem b β N ∧
          (cfDen b N : ℝ) * cfAbsErr b (N + 1) ≤ inhomOstrowskiTwoSidedErr b β N := by
    intro hd1
    have hz1 := hz_of_dpos hd1
    refine ⟨hz1, ?_⟩
    dsimp [inhomOstrowskiTwoSidedErr]
    have hq_nn : 0 ≤ (inhomOstrowskiConv b β N : ℝ) * cfAbsErr b N :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt hDN_pos)
    have hmul := mul_le_mul_of_nonneg_left hz1 (le_of_lt hQN_pos)
    linarith
  refine ⟨⟨hE_lo, hE_hi_and_prev.1, habs_lt_one, hnd_eq⟩, hdN_imp, hE_hi_and_prev.2, ?_⟩
  intro B hB hN1 hnd_le
  by_contra hboth
  push Not at hboth
  have hd_prev : 1 ≤ inhomOstrowskiDigit b β (N - 1) := Nat.one_le_iff_ne_zero.mpr hboth.1
  have hd_curr : 1 ≤ inhomOstrowskiDigit b β N := Nat.one_le_iff_ne_zero.mpr hboth.2
  have hB1_pos : (0 : ℝ) < ((B : ℝ) + 1) ^ 3 := by positivity
  -- Lower bound on `E_N(β)` from `1 ≤ d_N(β)`
  have hE_gt : 1 / ((B : ℝ) + 1) ^ 3 < inhomOstrowskiTwoSidedErr b β N := by
    have h1 := (hdN_imp hd_curr).2
    have hD1_gt := (cfAbsErr_rec_and_bounds_ts hb (N + 1)).2.2.2.1
    have hQN3_pos : (0 : ℝ) < (cfDen b (N + 1 + 2) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (N + 1 + 2)).1
    have hrat_le : (cfDen b (N + 1 + 2) : ℝ) ≤ ((B : ℝ) + 1) ^ 3 * (cfDen b N : ℝ) := by
      have hidx : N + 1 + 2 = N + 3 := by omega
      rw [hidx]
      exact_mod_cast cfDen_bounded_ratio_pow_ts hb hB 3 N
    have hinv : 1 / ((B : ℝ) + 1) ^ 3 ≤ (cfDen b N : ℝ) / (cfDen b (N + 1 + 2) : ℝ) := by
      rw [div_le_div_iff₀ hB1_pos hQN3_pos]
      linarith
    have hlt_mul : (cfDen b N : ℝ) / (cfDen b (N + 1 + 2) : ℝ) <
        (cfDen b N : ℝ) * cfAbsErr b (N + 1) := by
      rw [show (cfDen b N : ℝ) / (cfDen b (N + 1 + 2) : ℝ) =
        (cfDen b N : ℝ) * (1 / (cfDen b (N + 1 + 2) : ℝ)) by ring]
      exact mul_lt_mul_of_pos_left hD1_gt hQN_pos
    linarith
  -- Lower bound on `1 - E_N(β)` from `1 ≤ d_{N-1}(β)`
  have h1_sub_E_gt : 1 / ((B : ℝ) + 1) ^ 3 < 1 - inhomOstrowskiTwoSidedErr b β N := by
    have h1 := hE_hi_and_prev.2 hN1 hd_prev
    have hD0_gt := (cfAbsErr_rec_and_bounds_ts hb N).2.2.2.1
    have hQprev_pos : (0 : ℝ) < (cfDen b (N - 1) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (N - 1)).1
    have hQN2_le : (cfDen b (N + 2) : ℝ) ≤ ((B : ℝ) + 1) ^ 3 * (cfDen b (N - 1) : ℝ) := by
      have hidx : N + 2 = (N - 1) + 3 := by omega
      rw [hidx]
      exact_mod_cast cfDen_bounded_ratio_pow_ts hb hB 3 (N - 1)
    have hQN2_pos : (0 : ℝ) < (cfDen b (N + 2) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (N + 2)).1
    have hinv : 1 / ((B : ℝ) + 1) ^ 3 ≤ (cfDen b (N - 1) : ℝ) / (cfDen b (N + 2) : ℝ) := by
      rw [div_le_div_iff₀ hB1_pos hQN2_pos]
      linarith
    have hlt_mul : (cfDen b (N - 1) : ℝ) / (cfDen b (N + 2) : ℝ) <
        (cfDen b (N - 1) : ℝ) * cfAbsErr b N := by
      rw [show (cfDen b (N - 1) : ℝ) / (cfDen b (N + 2) : ℝ) =
        (cfDen b (N - 1) : ℝ) * (1 / (cfDen b (N + 2) : ℝ)) by ring]
      exact mul_lt_mul_of_pos_left hD0_gt hQprev_pos
    linarith
  have hE_pos : 0 < inhomOstrowskiTwoSidedErr b β N := lt_trans (div_pos one_pos hB1_pos) hE_gt
  rw [hnd_eq, abs_of_pos hE_pos] at hnd_le
  have hlt_min : 1 / ((B : ℝ) + 1) ^ 3 <
      min (inhomOstrowskiTwoSidedErr b β N) (1 - inhomOstrowskiTwoSidedErr b β N) :=
    lt_min hE_gt h1_sub_E_gt
  linarith

/-! ## Section 2: Universal `Bad(ℝ)`-Free Midpoint Zero-Run Theorem & Rational/Quadratic Bilinear Lifting -/

/-- Arbitrarily long consecutive zero runs in the inhomogeneous Ostrowski–Descombes digit expansion
of `β` with respect to `Int.fract α` (requiring neither `α ∈ Bad(ℝ)` nor a nonzero predecessor digit
`d_{m-1} ≠ 0`). -/
def HasArbitrarilyLongInhomOstrowskiZeroRuns (α β : ℝ) : Prop :=
  ∀ L : ℕ, ∃ m : ℕ, ∀ j < L, inhomOstrowskiDigitReal α β (m + j) = 0

/-- Every `HasUnboundedInhomOstrowskiZeroRuns α β` immediately satisfies
`HasArbitrarilyLongInhomOstrowskiZeroRuns α β`. -/
theorem hasArbitrarilyLongInhomOstrowskiZeroRuns_of_unbounded {α β : ℝ}
    (h : HasUnboundedInhomOstrowskiZeroRuns α β) :
    HasArbitrarilyLongInhomOstrowskiZeroRuns α β := by
  intro L
  obtain ⟨K, _, _, hz⟩ := h (max L 1) (le_max_right L 1) 0
  exact ⟨K + 1, fun j hj => hz (K + 1 + j) (by omega) (by omega)⟩

/-- **Universal `Bad(ℝ)`-Free Midpoint Two-Sided Convergent Bound**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero `Bad(ℝ)` hypothesis),
every `β ∈ ℝ`, every start index `m : ℕ`, and every half-run `L ≥ 1`, if `inhomOstrowskiDigit b β`
vanishes across the `2 L + 2` consecutive positions `[m, m + 2 L + 2)`, then at the midpoint
`N = m + L` (`N ≥ L`):
- `‖(Q_N : ℝ) * β‖ < 2 / 2^{L / 2}`,
- `‖(Q_{N+1} : ℝ) * β‖ < 2 / 2^{L / 2}`, and
- `(Q_N : ℝ) * ‖(Q_N : ℝ) * cfReal b‖ * ‖(Q_N : ℝ) * β‖ < 2 / 2^{L / 2}`. -/
theorem universal_midpoint_twoSided_convergent_bound {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) (m : ℕ) {L : ℕ} (hL : 1 ≤ L)
    (hzero : ∀ j < 2 * L + 2, inhomOstrowskiDigit b β (m + j) = 0) :
    let N : ℕ := m + L
    nearestIntDist ((cfDen b N : ℝ) * β) < 2 / (2 : ℝ) ^ (L / 2) ∧
      nearestIntDist ((cfDen b (N + 1) : ℝ) * β) < 2 / (2 : ℝ) ^ (L / 2) ∧
      (cfDen b N : ℝ) * nearestIntDist ((cfDen b N : ℝ) * cfReal b) *
          nearestIntDist ((cfDen b N : ℝ) * β) <
        2 / (2 : ℝ) ^ (L / 2) := by
  intro N
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (L / 2) := by positivity
  -- Past Ostrowski sum is frozen at `q_m(β) < Q_m` across `[m, m + L + 1]`
  have hq_freeze : ∀ r ≤ L + 1, inhomOstrowskiConv b β (m + r) = inhomOstrowskiConv b β m := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ s ih =>
        intro hs
        have heq := ih (by omega)
        have hd0 : inhomOstrowskiDigit b β (m + s) = 0 := hzero s (by omega)
        have hstep : inhomOstrowskiConv b β (m + s + 1) =
            inhomOstrowskiConv b β (m + s) + inhomOstrowskiDigit b β (m + s) * cfDen b (m + s) := by
          dsimp [inhomOstrowskiConv]; rw [Finset.sum_range_succ]
        rw [show m + (s + 1) = m + s + 1 by omega, hstep, hd0, zero_mul, add_zero, heq]
  -- Bound `|E_{m + s}(β)| < 2 / 2^{L / 2}` for both `s = L` (`N`) and `s = L + 1` (`N + 1`)
  have hbound_at : ∀ s : ℕ, L ≤ s → s ≤ L + 1 →
      nearestIntDist ((cfDen b (m + s) : ℝ) * β) < 2 / (2 : ℝ) ^ (L / 2) := by
    intro s hs_lo hs_hi
    have hphase := (inhomOstrowski_twoSided_convergent_identity hb β (m + s)).1
    have hnd_le :
        nearestIntDist ((cfDen b (m + s) : ℝ) * β) ≤ |inhomOstrowskiTwoSidedErr b β (m + s)| := by
      have h1 := nearestIntDist_le_abs_sub_int ((cfDen b (m + s) : ℝ) * β)
        (inhomOstrowskiConvRound b β (m + s))
      rw [hphase, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1
      exact h1
    -- Past bound: `q_{m+s}(β) D_{m+s} < Q_m / Q_{m+s+1} ≤ 1 / 2^{L/2}`
    have hq_lt_Qm : (inhomOstrowskiConv b β (m + s) : ℝ) < (cfDen b m : ℝ) := by
      rw [hq_freeze s hs_hi]
      exact_mod_cast (inhomOstrowskiConv_ostrowskiDigit_eq hb β m).1
    have hDs_pos := (cfAbsErr_rec_and_bounds_ts hb (m + s)).2.2.1
    have hDs_lt := (cfAbsErr_rec_and_bounds_ts hb (m + s)).2.2.2.2
    have hQm_pos : (0 : ℝ) < (cfDen b m : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb m).1
    have hQms1_pos : (0 : ℝ) < (cfDen b (m + s + 1) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (m + s + 1)).1
    have hpast_lt_rat :
        (inhomOstrowskiConv b β (m + s) : ℝ) * cfAbsErr b (m + s) <
          (cfDen b m : ℝ) / (cfDen b (m + s + 1) : ℝ) := by
      calc (inhomOstrowskiConv b β (m + s) : ℝ) * cfAbsErr b (m + s)
          < (cfDen b m : ℝ) * (1 / (cfDen b (m + s + 1) : ℝ)) :=
            mul_lt_mul'' hq_lt_Qm hDs_lt (Nat.cast_nonneg _) (le_of_lt hDs_pos)
        _ = (cfDen b m : ℝ) / (cfDen b (m + s + 1) : ℝ) := mul_one_div _ _
    have hQms1_ge : (2 : ℝ) ^ (L / 2) * (cfDen b m : ℝ) ≤ (cfDen b (m + s + 1) : ℝ) := by
      have h1 := cfDen_double_step_two_pow_ts hb (L / 2) m
      have h2 : cfDen b (m + 2 * (L / 2)) ≤ cfDen b (m + s + 1) :=
        cfDen_mono_ts hb (by omega)
      exact_mod_cast le_trans h1 h2
    have hpast_lt :
        (inhomOstrowskiConv b β (m + s) : ℝ) * cfAbsErr b (m + s) < 1 / (2 : ℝ) ^ (L / 2) := by
      refine lt_of_lt_of_le hpast_lt_rat ?_
      rw [div_le_div_iff₀ hQms1_pos hpow_pos]
      linarith
    -- Future bound: `Q_{m+s} |z_{m+s}(β)| ≤ Q_{m+s} D_{m+2L+1} < Q_{m+s} / Q_{m+2L+2} ≤ 1 / 2^{L/2}`
    let r_rem : ℕ := 2 * L + 2 - s
    have hr_pos : 1 ≤ (m + s) + r_rem := by omega
    have hz_tail :
        ∀ k, m + s ≤ k → k < (m + s) + r_rem → inhomOstrowskiDigit b β k = 0 := by
      intro k hk1 hk2
      have hsub : k = m + (k - m) := by omega
      rw [hsub]
      exact hzero (k - m) (by omega)
    have hrem_eq := (inhomOstrowski_approx_of_zero_run hb β hr_pos hz_tail).1
    have hidx_end : (m + s) + r_rem = m + 2 * L + 2 := by omega
    rw [hidx_end] at hrem_eq
    have hz_end_bd :=
      (inhomOstrowskiDigit_spec hb β).2.2.2.2 (m + 2 * L + 2) (by omega)
    have hidx_end1 : m + 2 * L + 2 - 1 = m + 2 * L + 1 := by omega
    rw [hidx_end1] at hz_end_bd
    have hz_le : |inhomOstrowskiRem b β (m + s)| ≤ cfAbsErr b (m + 2 * L + 1) := by
      rw [hrem_eq]; exact hz_end_bd.1
    have hQms_pos : (0 : ℝ) < (cfDen b (m + s) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (m + s)).1
    have hQend_pos : (0 : ℝ) < (cfDen b (m + 2 * L + 2) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (m + 2 * L + 2)).1
    have hfut_lt_rat :
        (cfDen b (m + s) : ℝ) * |inhomOstrowskiRem b β (m + s)| <
          (cfDen b (m + s) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ) := by
      calc (cfDen b (m + s) : ℝ) * |inhomOstrowskiRem b β (m + s)|
          ≤ (cfDen b (m + s) : ℝ) * cfAbsErr b (m + 2 * L + 1) :=
            mul_le_mul_of_nonneg_left hz_le (le_of_lt hQms_pos)
        _ < (cfDen b (m + s) : ℝ) * (1 / (cfDen b (m + 2 * L + 2) : ℝ)) :=
            mul_lt_mul_of_pos_left hz_end_bd.2 hQms_pos
        _ = (cfDen b (m + s) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ) := mul_one_div _ _
    have hQend_ge : (2 : ℝ) ^ (L / 2) * (cfDen b (m + s) : ℝ) ≤
        (cfDen b (m + 2 * L + 2) : ℝ) := by
      have h1 := cfDen_double_step_two_pow_ts hb (L / 2) (m + s)
      have h2 : cfDen b ((m + s) + 2 * (L / 2)) ≤ cfDen b (m + 2 * L + 2) :=
        cfDen_mono_ts hb (by omega)
      exact_mod_cast le_trans h1 h2
    have hfut_lt :
        (cfDen b (m + s) : ℝ) * |inhomOstrowskiRem b β (m + s)| < 1 / (2 : ℝ) ^ (L / 2) := by
      refine lt_of_lt_of_le hfut_lt_rat ?_
      rw [div_le_div_iff₀ hQend_pos hpow_pos]
      linarith
    have habs_E :
        |inhomOstrowskiTwoSidedErr b β (m + s)| < 2 / (2 : ℝ) ^ (L / 2) := by
      dsimp [inhomOstrowskiTwoSidedErr]
      have htri := abs_add_le
        ((inhomOstrowskiConv b β (m + s) : ℝ) * cfAbsErr b (m + s))
        ((cfDen b (m + s) : ℝ) * inhomOstrowskiRem b β (m + s))
      have hp_nn : 0 ≤ (inhomOstrowskiConv b β (m + s) : ℝ) * cfAbsErr b (m + s) :=
        mul_nonneg (Nat.cast_nonneg _) (le_of_lt hDs_pos)
      rw [abs_of_nonneg hp_nn, abs_mul, abs_of_pos hQms_pos] at htri
      have hsum : 1 / (2 : ℝ) ^ (L / 2) + 1 / (2 : ℝ) ^ (L / 2) = 2 / (2 : ℝ) ^ (L / 2) := by ring
      linarith
    exact lt_of_le_of_lt hnd_le habs_E
  have hN_bd : nearestIntDist ((cfDen b N : ℝ) * β) < 2 / (2 : ℝ) ^ (L / 2) :=
    hbound_at L le_rfl (by omega)
  have hN1_bd : nearestIntDist ((cfDen b (N + 1) : ℝ) * β) < 2 / (2 : ℝ) ^ (L / 2) := by
    have : N + 1 = m + (L + 1) := by omega
    rw [this]
    exact hbound_at (L + 1) (by omega) le_rfl
  -- Dirichlet convergent bound `(Q_N : ℝ) * ‖(Q_N : ℝ) * cfReal b‖ < 1`
  have hdir : (cfDen b N : ℝ) * nearestIntDist ((cfDen b N : ℝ) * cfReal b) < 1 := by
    have hnd_le : nearestIntDist ((cfDen b N : ℝ) * cfReal b) ≤ cfAbsErr b N := by
      have h1 := nearestIntDist_le_abs_sub_int ((cfDen b N : ℝ) * cfReal b) (cfNum b N)
      have herr := (cfAbsErr_rec_and_bounds_ts hb N).2.1
      have hpos := (cfAbsErr_rec_and_bounds_ts hb N).2.2.1
      have : |(cfDen b N : ℝ) * cfReal b - (cfNum b N : ℝ)| = cfAbsErr b N := by
        change |cfSignedErr b N| = cfAbsErr b N
        rw [herr, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos]
      push_cast at h1
      rwa [this] at h1
    have hQN_pos : (0 : ℝ) < (cfDen b N : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb N).1
    have hQN1_pos : (0 : ℝ) < (cfDen b (N + 1) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (N + 1)).1
    have hDN_lt := (cfAbsErr_rec_and_bounds_ts hb N).2.2.2.2
    have hle_Q : (cfDen b N : ℝ) ≤ (cfDen b (N + 1) : ℝ) := by
      exact_mod_cast (cfDen_le_and_lt_succ_ts hb).1 N
    calc (cfDen b N : ℝ) * nearestIntDist ((cfDen b N : ℝ) * cfReal b)
        ≤ (cfDen b N : ℝ) * cfAbsErr b N := mul_le_mul_of_nonneg_left hnd_le (le_of_lt hQN_pos)
      _ < (cfDen b N : ℝ) * (1 / (cfDen b (N + 1) : ℝ)) :=
          mul_lt_mul_of_pos_left hDN_lt hQN_pos
      _ = (cfDen b N : ℝ) / (cfDen b (N + 1) : ℝ) := mul_one_div _ _
      _ ≤ 1 := (div_le_one hQN1_pos).mpr hle_Q
  have hprod :
      (cfDen b N : ℝ) * nearestIntDist ((cfDen b N : ℝ) * cfReal b) *
          nearestIntDist ((cfDen b N : ℝ) * β) <
        2 / (2 : ℝ) ^ (L / 2) := by
    calc (cfDen b N : ℝ) * nearestIntDist ((cfDen b N : ℝ) * cfReal b) *
            nearestIntDist ((cfDen b N : ℝ) * β)
        ≤ 1 * nearestIntDist ((cfDen b N : ℝ) * β) :=
          mul_le_mul_of_nonneg_right (le_of_lt hdir) (nearestIntDist_nonneg _)
      _ = nearestIntDist ((cfDen b N : ℝ) * β) := one_mul _
      _ < 2 / (2 : ℝ) ^ (L / 2) := hN_bd
  exact ⟨hN_bd, hN1_bd, hprod⟩

private lemma fract_irrational_ts {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) :
    (∀ r : ℚ, (r : ℝ) ≠ Int.fract α) ∧ 0 < Int.fract α ∧ Int.fract α < 1 := by
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr
    apply hirr (r + (⌊α⌋ : ℚ))
    push_cast; rw [hr]; exact Int.fract_add_floor α
  have hf_pos : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  exact ⟨hfirr, hf_pos, Int.fract_lt_one α⟩

private lemma exists_two_pow_gt_ts (C : ℝ) : ∃ J : ℕ, 1 ≤ J ∧ C < (2 : ℝ) ^ J := by
  let M : ℕ := Nat.ceil (max C 1) + 1
  refine ⟨M, by omega, ?_⟩
  have h1 : C ≤ max C 1 := le_max_left _ _
  have h2 : max C 1 < (M : ℝ) := by
    dsimp [M]; push_cast; linarith [Nat.le_ceil (max C 1)]
  have h3 : (M : ℝ) ≤ (2 : ℝ) ^ M := by
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := M))
  linarith

/-- **Universal `Bad(ℝ)`-Free Inhomogeneous Ostrowski Zero-Run Theorem**:
for **every** irrational `α ∈ ℝ \ ℚ` (requiring **zero** `Bad(ℝ)` hypothesis!) and **every**
`β ∈ ℝ`, arbitrarily long consecutive zero runs in the base-`fract(α)` inhomogeneous Ostrowski
expansion of `β` (`HasArbitrarilyLongInhomOstrowskiZeroRuns α β`) unconditionally imply **both**
2D Gauss-window origin clustering `GaussWindowOriginCluster α β` **and** `LittlewoodPair α β`. -/
theorem gaussWindow_and_littlewoodPair_of_arbitrarily_long_ostrowski_zero_runs
    {α β : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α)
    (hruns : HasArbitrarilyLongInhomOstrowskiZeroRuns α β) :
    GaussWindowOriginCluster α β ∧ LittlewoodPair α β := by
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_ts hirr
  let b : ℕ → ℕ := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hcf : cfReal b = Int.fract α := cfReal_gaussPQ_eq hfirr hf0 hf1
  refine ⟨?_, ?_⟩
  · intro δ hδ K₀
    obtain ⟨J, hJ1, hJ_gt⟩ := exists_two_pow_gt_ts (2 / δ)
    let L : ℕ := max (2 * J) (max K₀ 1)
    have hL1 : 1 ≤ L := le_trans (le_max_right K₀ 1) (le_max_right _ _)
    obtain ⟨m, hzero⟩ := hruns (2 * L + 2)
    obtain ⟨hN_bd, hN1_bd, _⟩ :=
      universal_midpoint_twoSided_convergent_bound hb β m hL1 hzero
    let N : ℕ := m + L
    have hN_ge_K0 : K₀ ≤ N :=
      le_trans (le_trans (le_max_left K₀ 1) (le_max_right (2 * J) _)) (Nat.le_add_left L m)
    have hJL : J ≤ L / 2 := by
      have : 2 * J ≤ L := le_max_left _ _
      omega
    have hpow_le : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ (L / 2) :=
      pow_le_pow_right₀ (by norm_num) hJL
    have hpowJ_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    have h2div_lt : 2 / (2 : ℝ) ^ (L / 2) < δ := by
      calc 2 / (2 : ℝ) ^ (L / 2) ≤ 2 / (2 : ℝ) ^ J :=
            div_le_div_of_nonneg_left (by norm_num) hpowJ_pos hpow_le
        _ < δ := by
            rw [div_lt_iff₀ hpowJ_pos]
            have := (div_lt_iff₀ hδ).mp hJ_gt
            linarith
    exact ⟨N, hN_ge_K0, max_lt (lt_trans hN_bd h2div_lt) (lt_trans hN1_bd h2div_lt)⟩
  · intro ε hε N₀
    obtain ⟨J, hJ1, hJ_gt⟩ := exists_two_pow_gt_ts (2 / ε)
    let L : ℕ := max (2 * J) (max N₀ 1)
    have hL1 : 1 ≤ L := le_trans (le_max_right N₀ 1) (le_max_right _ _)
    obtain ⟨m, hzero⟩ := hruns (2 * L + 2)
    obtain ⟨_, _, hprod_bd⟩ :=
      universal_midpoint_twoSided_convergent_bound hb β m hL1 hzero
    let N : ℕ := m + L
    have hQN_ge_N : N ≤ cfDen b N := cfDen_ge_add_one_ts hb N
    have hL_ge_max : max N₀ 1 ≤ N :=
      le_trans (le_max_right (2 * J) _) (Nat.le_add_left L m)
    have hQN_ge_max : max N₀ 1 ≤ cfDen b N := le_trans hL_ge_max hQN_ge_N
    have hJL : J ≤ L / 2 := by
      have : 2 * J ≤ L := le_max_left _ _
      omega
    have hpow_le : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ (L / 2) :=
      pow_le_pow_right₀ (by norm_num) hJL
    have hpowJ_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    have h2div_lt : 2 / (2 : ℝ) ^ (L / 2) < ε := by
      calc 2 / (2 : ℝ) ^ (L / 2) ≤ 2 / (2 : ℝ) ^ J :=
            div_le_div_of_nonneg_left (by norm_num) hpowJ_pos hpow_le
        _ < ε := by
            rw [div_lt_iff₀ hpowJ_pos]
            have := (div_lt_iff₀ hε).mp hJ_gt
            linarith
    have hnd_α :
        nearestIntDist ((cfDen b N : ℝ) * α) =
          nearestIntDist ((cfDen b N : ℝ) * cfReal b) := by
      have hid : (cfDen b N : ℝ) * α =
          (cfDen b N : ℝ) * Int.fract α + (((cfDen b N : ℤ) * ⌊α⌋ : ℤ) : ℝ) := by
        have h1 := Int.fract_add_floor α
        push_cast; linarith [congrArg ((cfDen b N : ℝ) * ·) h1]
      rw [hid, nearestIntDist_add_int, ← hcf]
    refine ⟨cfDen b N, le_trans (le_max_left N₀ 1) hQN_ge_max,
      le_trans (le_max_right N₀ 1) hQN_ge_max, ?_⟩
    rw [hnd_α]
    exact lt_trans hprod_bd h2div_lt

private lemma nearestIntDist_nat_mul_le_ts (n : ℕ) (x : ℝ) :
    nearestIntDist ((n : ℝ) * x) ≤ (n : ℝ) * nearestIntDist x := by
  let k : ℤ := round x
  have hnd : nearestIntDist x = |x - (k : ℝ)| := rfl
  have h1 := nearestIntDist_le_abs_sub_int ((n : ℝ) * x) ((n : ℤ) * k)
  have hid : (n : ℝ) * x - (((n : ℤ) * k : ℤ) : ℝ) = (n : ℝ) * (x - (k : ℝ)) := by
    push_cast; ring
  rw [hid, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), ← hnd] at h1
  exact h1

private lemma nearestIntDist_natAbs_mul_eq_ts (z : ℤ) (x : ℝ) :
    nearestIntDist ((z.natAbs : ℝ) * x) = nearestIntDist ((z : ℝ) * x) := by
  rcases Int.natAbs_eq z with h | h
  · conv_rhs => rw [h]
    rw [Int.cast_natCast]
  · conv_rhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, neg_mul, nearestIntDist_neg]

/-- **Universal `Bad(ℝ)`-Free Rational-Linear Inhomogeneous Ostrowski Zero-Run Criterion**:
for **every** irrational `α ∈ ℝ \ ℚ` (requiring **zero** `Bad(ℝ)` hypothesis!), **every** `β ∈ ℝ`,
and **every** rational linear combination `γ = r₀ + r₁ α + r₂ β` (`r₀ r₁ r₂ : ℚ`, `r₂ ≠ 0`), if `γ`
exhibits arbitrarily long consecutive zero runs in its base-`fract(α)` inhomogeneous Ostrowski
expansion (`HasArbitrarilyLongInhomOstrowskiZeroRuns α γ`), then `LittlewoodPair α β` holds
unconditionally. -/
theorem littlewoodPair_universal_of_rat_linear_ostrowski_zero_runs
    {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (β : ℝ)
    (r₀ r₁ : ℚ) {r₂ : ℚ} (hr₂ : r₂ ≠ 0)
    (hruns : HasArbitrarilyLongInhomOstrowskiZeroRuns α
      ((r₀ : ℝ) + (r₁ : ℝ) * α + (r₂ : ℝ) * β)) :
    LittlewoodPair α β := by
  let γ : ℝ := (r₀ : ℝ) + (r₁ : ℝ) * α + (r₂ : ℝ) * β
  have hcl := (gaussWindow_and_littlewoodPair_of_arbitrarily_long_ostrowski_zero_runs hirr hruns).1
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_ts hirr
  let b : ℕ → ℕ := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hcf : cfReal b = Int.fract α := cfReal_gaussPQ_eq hfirr hf0 hf1
  let n : ℕ := r₀.den * r₁.den * r₂.den
  have hn1 : 1 ≤ n :=
    Nat.mul_pos (Nat.mul_pos r₀.pos r₁.pos) r₂.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hn1
  let a₀ : ℤ := r₀.num * (r₁.den * r₂.den : ℤ)
  let a₁ : ℤ := r₁.num * (r₀.den * r₂.den : ℤ)
  let a₂ : ℤ := r₂.num * (r₀.den * r₁.den : ℤ)
  have ha₂_ne : a₂ ≠ 0 := by
    dsimp [a₂]
    exact mul_ne_zero (Rat.num_ne_zero.mpr hr₂)
      (by exact_mod_cast ne_of_gt (Nat.mul_pos r₀.pos r₁.pos))
  have hclear : (n : ℝ) * γ = (a₀ : ℝ) + (a₁ : ℝ) * α + (a₂ : ℝ) * β := by
    dsimp [γ, n, a₀, a₁, a₂]
    have hd0 : (r₀.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt r₀.pos)
    have hd1 : (r₁.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt r₁.pos)
    have hd2 : (r₂.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt r₂.pos)
    have hr₀ : (r₀ : ℝ) = (r₀.num : ℝ) / (r₀.den : ℝ) := by exact_mod_cast (Rat.num_div_den r₀).symm
    have hr₁ : (r₁ : ℝ) = (r₁.num : ℝ) / (r₁.den : ℝ) := by exact_mod_cast (Rat.num_div_den r₁).symm
    have hr₂' : (r₂ : ℝ) = (r₂.num : ℝ) / (r₂.den : ℝ) := by exact_mod_cast (Rat.num_div_den r₂).symm
    rw [hr₀, hr₁, hr₂']
    push_cast
    field_simp [hd0, hd1, hd2]
  let p : ℕ := a₂.natAbs
  have hp1 : 1 ≤ p := Int.natAbs_pos.mpr ha₂_ne
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hp1
  intro ε hε N₀
  let C_p : ℝ := (p : ℝ) ^ 2
  have hCp_pos : 0 < C_p := pow_pos hp_pos 2
  let C₁ : ℝ := |(a₁ : ℝ)| + 1
  have hC₁_pos : 0 < C₁ := by positivity
  let δ : ℝ := ε / (3 * C_p * (n : ℝ))
  have hδ : 0 < δ := div_pos hε (mul_pos (mul_pos (by norm_num) hCp_pos) hn_pos)
  let K₀ : ℕ := max (max N₀ 1) (Nat.ceil (3 * C_p * C₁ / ε) + 1)
  obtain ⟨k, hk_ge, hmax_lt⟩ := hcl δ hδ K₀
  let Q_k : ℕ := gaussConvDen α k
  have hQk_eq : Q_k = cfDen b k := rfl
  have hQk_ge_k : k ≤ Q_k := cfDen_ge_add_one_ts hb k
  have hQk_ge_K₀ : K₀ ≤ Q_k := le_trans hk_ge hQk_ge_k
  have hQk_pos : (0 : ℝ) < (Q_k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (le_trans (le_max_right N₀ 1)
      (le_trans (le_max_left _ _) hQk_ge_K₀))
  let q : ℕ := p * Q_k
  have hq_ge_Qk : Q_k ≤ q := Nat.le_mul_of_pos_left Q_k hp1
  have hq_ge_max : max N₀ 1 ≤ q := le_trans (le_trans (le_max_left _ _) hQk_ge_K₀) hq_ge_Qk
  -- `Q_k * ‖Q_k α‖ < 1`, hence `q * ‖q α‖ < p²`
  let P_full : ℤ := ⌊α⌋ * (Q_k : ℤ) + (cfNum b k : ℤ)
  have herr_α : |(Q_k : ℝ) * α - (P_full : ℝ)| = cfAbsErr b k := by
    have hid : (Q_k : ℝ) * α - (P_full : ℝ) = (cfDen b k : ℝ) * cfReal b - (cfNum b k : ℝ) := by
      have h1 := Int.fract_add_floor α
      rw [← hcf] at h1
      dsimp [P_full]; rw [hQk_eq]; push_cast
      linarith [congrArg ((cfDen b k : ℝ) * ·) h1]
    rw [hid]
    have hs := (cfAbsErr_rec_and_bounds_ts hb k).2.1
    have hp := (cfAbsErr_rec_and_bounds_ts hb k).2.2.1
    change |cfSignedErr b k| = cfAbsErr b k
    rw [hs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hp]
  have hDk_lt : cfAbsErr b k < 1 / (Q_k : ℝ) := by
    have h1 := (cfAbsErr_rec_and_bounds_ts hb k).2.2.2.2
    have hle : (Q_k : ℝ) ≤ (cfDen b (k + 1) : ℝ) := by
      exact_mod_cast (cfDen_le_and_lt_succ_ts hb).1 k
    have hQk1_pos : (0 : ℝ) < (cfDen b (k + 1) : ℝ) := lt_of_lt_of_le hQk_pos hle
    exact lt_of_lt_of_le h1 (one_div_le_one_div_of_le hQk_pos hle)
  have hq_qa : (q : ℝ) * nearestIntDist ((q : ℝ) * α) < C_p := by
    have hq_mul : (q : ℝ) = (p : ℝ) * (Q_k : ℝ) := by dsimp [q]; push_cast; rfl
    have h1 : nearestIntDist ((q : ℝ) * α) ≤ (p : ℝ) * nearestIntDist ((Q_k : ℝ) * α) := by
      rw [hq_mul, mul_assoc]; exact nearestIntDist_nat_mul_le_ts p ((Q_k : ℝ) * α)
    have h2 : nearestIntDist ((Q_k : ℝ) * α) < 1 / (Q_k : ℝ) := by
      have hle := nearestIntDist_le_abs_sub_int ((Q_k : ℝ) * α) P_full
      rw [herr_α] at hle
      exact lt_of_le_of_lt hle hDk_lt
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * α)
        ≤ (q : ℝ) * ((p : ℝ) * nearestIntDist ((Q_k : ℝ) * α)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)
      _ = ((p : ℝ) * (Q_k : ℝ)) * ((p : ℝ) * nearestIntDist ((Q_k : ℝ) * α)) := by rw [hq_mul]
      _ < ((p : ℝ) * (Q_k : ℝ)) * ((p : ℝ) * (1 / (Q_k : ℝ))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2 hp_pos) (mul_pos hp_pos hQk_pos)
      _ = C_p * ((Q_k : ℝ) / (Q_k : ℝ)) := by dsimp [C_p]; ring
      _ = C_p := by rw [div_self (ne_of_gt hQk_pos), mul_one]
  -- Bound `‖q β‖ = ‖a₂ Q_k β‖ < n δ + C₁ / Q_k`
  have hnd_qb : nearestIntDist ((q : ℝ) * β) < (n : ℝ) * δ + C₁ / (Q_k : ℝ) := by
    have hsign : nearestIntDist ((q : ℝ) * β) = nearestIntDist (((a₂ * (Q_k : ℤ) : ℤ) : ℝ) * β) := by
      have hnat : (a₂ * (Q_k : ℤ)).natAbs = q := by
        dsimp [q, p]; rw [Int.natAbs_mul, Int.natAbs_natCast]
      rw [← hnat]
      exact nearestIntDist_natAbs_mul_eq_ts (a₂ * (Q_k : ℤ)) β
    let R_γ : ℤ := round ((Q_k : ℝ) * γ)
    have hQγ_lt : |(Q_k : ℝ) * γ - (R_γ : ℝ)| < δ :=
      lt_of_le_of_lt (le_max_left _ _) hmax_lt
    let M_β : ℤ := (n : ℤ) * R_γ - a₀ * (Q_k : ℤ) - a₁ * P_full
    have hid_β :
        ((a₂ * (Q_k : ℤ) : ℤ) : ℝ) * β - (M_β : ℝ) =
          (n : ℝ) * ((Q_k : ℝ) * γ - (R_γ : ℝ)) -
            (a₁ : ℝ) * ((Q_k : ℝ) * α - (P_full : ℝ)) := by
      have hnQ : (n : ℝ) * ((Q_k : ℝ) * γ) = (Q_k : ℝ) * ((n : ℝ) * γ) := by ring
      dsimp [M_β]
      push_cast
      calc (a₂ : ℝ) * (Q_k : ℝ) * β -
              ((n : ℝ) * (R_γ : ℝ) - (a₀ : ℝ) * (Q_k : ℝ) - (a₁ : ℝ) * (P_full : ℝ))
          = (Q_k : ℝ) * ((a₀ : ℝ) + (a₁ : ℝ) * α + (a₂ : ℝ) * β) - (n : ℝ) * (R_γ : ℝ) -
              (a₁ : ℝ) * ((Q_k : ℝ) * α - (P_full : ℝ)) := by ring
        _ = (n : ℝ) * ((Q_k : ℝ) * γ - (R_γ : ℝ)) -
              (a₁ : ℝ) * ((Q_k : ℝ) * α - (P_full : ℝ)) := by
            rw [← hclear]; ring
    have hle := nearestIntDist_le_abs_sub_int (((a₂ * (Q_k : ℤ) : ℤ) : ℝ) * β) M_β
    rw [← hsign, hid_β] at hle
    have htri := abs_sub ((n : ℝ) * ((Q_k : ℝ) * γ - (R_γ : ℝ)))
      ((a₁ : ℝ) * ((Q_k : ℝ) * α - (P_full : ℝ)))
    rw [abs_mul, abs_of_pos hn_pos, abs_mul, herr_α] at htri
    have h1 : (n : ℝ) * |(Q_k : ℝ) * γ - (R_γ : ℝ)| < (n : ℝ) * δ :=
      mul_lt_mul_of_pos_left hQγ_lt hn_pos
    have h2 : |(a₁ : ℝ)| * cfAbsErr b k ≤ C₁ / (Q_k : ℝ) := by
      calc |(a₁ : ℝ)| * cfAbsErr b k
          ≤ C₁ * (1 / (Q_k : ℝ)) :=
            mul_le_mul (by dsimp [C₁]; linarith) (le_of_lt hDk_lt)
              (le_of_lt (cfAbsErr_rec_and_bounds_ts hb k).2.2.1) (le_of_lt hC₁_pos)
        _ = C₁ / (Q_k : ℝ) := mul_one_div _ _
    linarith
  have hQ_gt_thr : 3 * C_p * C₁ / ε < (Q_k : ℝ) := by
    have h1 : 3 * C_p * C₁ / ε ≤ (Nat.ceil (3 * C_p * C₁ / ε) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (3 * C_p * C₁ / ε) + 1 ≤ Q_k :=
      le_trans (le_max_right _ _) hQk_ge_K₀
    have h2r : (Nat.ceil (3 * C_p * C₁ / ε) : ℝ) + 1 ≤ (Q_k : ℝ) := by exact_mod_cast h2
    linarith
  have htail_lt : C_p * (C₁ / (Q_k : ℝ)) < ε / 3 := by
    have h1 : 3 * C_p * C₁ < (Q_k : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hQ_gt_thr
      linarith
    rw [show C_p * (C₁ / (Q_k : ℝ)) = (C_p * C₁) / (Q_k : ℝ) by ring, div_lt_iff₀ hQk_pos]
    linarith
  have hhead_eq : C_p * ((n : ℝ) * δ) = ε / 3 := by
    dsimp [δ]
    have hCp_ne : C_p ≠ 0 := ne_of_gt hCp_pos
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hCp_ne, hn_ne]
  refine ⟨q, le_trans (le_max_left N₀ 1) hq_ge_max, le_trans (le_max_right N₀ 1) hq_ge_max, ?_⟩
  calc (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)
      ≤ C_p * ((n : ℝ) * δ + C₁ / (Q_k : ℝ)) :=
        mul_le_mul (le_of_lt hq_qa) (le_of_lt hnd_qb) (nearestIntDist_nonneg _) (le_of_lt hCp_pos)
    _ = C_p * ((n : ℝ) * δ) + C_p * (C₁ / (Q_k : ℝ)) := by ring
    _ < ε / 3 + ε / 3 := by rw [hhead_eq]; linarith
    _ < ε := by linarith

private lemma littlewoodPair_of_rat_left_ts {α : ℝ} (r : ℚ) (hr : (r : ℝ) = α) (β : ℝ) :
    LittlewoodPair α β := by
  apply littlewoodPair_of_not_isBadlyApproxReal_left
  intro hbad
  obtain ⟨c, hc_pos, hbd⟩ := hbad
  let q : ℕ := r.den
  have hq1 : 1 ≤ q := r.pos
  have h0 := hbd q hq1
  have hmul : (q : ℝ) * α = (r.num : ℝ) := by
    rw [← hr]
    have hrat : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
    rw [hrat]
    have hd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt r.pos)
    dsimp [q]; exact mul_div_cancel₀ _ hd
  have hle0 : nearestIntDist ((q : ℝ) * α) ≤ 0 := by
    have h := nearestIntDist_le_abs_sub_int ((q : ℝ) * α) r.num
    have hsub : |(q : ℝ) * α - (r.num : ℝ)| = 0 := by rw [hmul, sub_self, abs_zero]
    rwa [hsub] at h
  have hnd0 : nearestIntDist ((q : ℝ) * α) = 0 :=
    le_antisymm hle0 (nearestIntDist_nonneg _)
  rw [hnd0, mul_zero] at h0
  linarith

/-- **Universal `ℝ²` Dual Rational-Linear Ostrowski Syndeticity under `¬ LittlewoodPair α β`**:
for **every** pair `(α, β) ∈ ℝ²` (with **zero** `Bad(ℝ)` hypothesis!) satisfying
`¬ LittlewoodPair α β` and **every** triple `(r₀, r₁, r₂) ∈ ℚ³` with `r₂ ≠ 0`, both
`r₀ + r₁ α + r₂ β` (in base `fract(α)`) and `r₀ + r₁ β + r₂ α` (in base `fract(β)`) have
**globally bounded consecutive zero-run length** across all of `ℕ`. -/
theorem universal_syndetic_ostrowski_digits_of_not_littlewoodPair
    {α β : ℝ} (hnot : ¬ LittlewoodPair α β)
    (r₀ r₁ : ℚ) {r₂ : ℚ} (hr₂ : r₂ ≠ 0) :
    (∃ L_max : ℕ, ∀ m : ℕ, ∃ j < L_max,
      inhomOstrowskiDigitReal α ((r₀ : ℝ) + (r₁ : ℝ) * α + (r₂ : ℝ) * β) (m + j) ≠ 0) ∧
    (∃ L_max : ℕ, ∀ m : ℕ, ∃ j < L_max,
      inhomOstrowskiDigitReal β ((r₀ : ℝ) + (r₁ : ℝ) * β + (r₂ : ℝ) * α) (m + j) ≠ 0) := by
  have hirr_α : ∀ r : ℚ, (r : ℝ) ≠ α := fun r hr => hnot (littlewoodPair_of_rat_left_ts r hr β)
  have hnot_symm : ¬ LittlewoodPair β α := fun h => hnot (littlewoodPair_comm h)
  have hirr_β : ∀ r : ℚ, (r : ℝ) ≠ β := fun r hr =>
    hnot_symm (littlewoodPair_of_rat_left_ts r hr α)
  refine ⟨?_, ?_⟩
  · have hno : ¬ HasArbitrarilyLongInhomOstrowskiZeroRuns α
        ((r₀ : ℝ) + (r₁ : ℝ) * α + (r₂ : ℝ) * β) :=
      fun h => hnot (littlewoodPair_universal_of_rat_linear_ostrowski_zero_runs hirr_α β r₀ r₁ hr₂ h)
    dsimp [HasArbitrarilyLongInhomOstrowskiZeroRuns] at hno
    push Not at hno
    exact hno
  · have hno : ¬ HasArbitrarilyLongInhomOstrowskiZeroRuns β
        ((r₀ : ℝ) + (r₁ : ℝ) * β + (r₂ : ℝ) * α) :=
      fun h => hnot_symm
        (littlewoodPair_universal_of_rat_linear_ostrowski_zero_runs hirr_β α r₀ r₁ hr₂ h)
    dsimp [HasArbitrarilyLongInhomOstrowskiZeroRuns] at hno
    push Not at hno
    exact hno

/-- **Quadratic-Irrational 4D Bilinear Space `ℚ(α) + ℚ(α)β` Ostrowski Zero-Run Criterion**:
for **every** quadratic irrational `α ∈ ℝ \ ℚ` satisfying `A α² + B α + C = 0` (`A B C : ℤ`,
`A ≠ 0`), **every** real number `β ∈ ℝ`, and **every** bilinear combination
`γ = r₀ + r₁ α + r₂ β + r₃ α β ∈ ℚ(α) + ℚ(α)β` (`r₀ r₁ r₂ r₃ : ℚ`, `r₂ ≠ 0 ∨ r₃ ≠ 0`), if `γ`
exhibits arbitrarily long consecutive zero runs in its base-`fract(α)` inhomogeneous Ostrowski
expansion (`HasArbitrarilyLongInhomOstrowskiZeroRuns α γ`), then `LittlewoodPair α β` holds
unconditionally. -/
theorem littlewoodPair_quadratic_bilinear_of_ostrowski_zero_runs
    {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α)
    {A B C : ℤ} (hA : A ≠ 0)
    (hquad : (A : ℝ) * α ^ 2 + (B : ℝ) * α + (C : ℝ) = 0)
    (β : ℝ) (r₀ r₁ r₂ r₃ : ℚ) (h23 : r₂ ≠ 0 ∨ r₃ ≠ 0)
    (hruns : HasArbitrarilyLongInhomOstrowskiZeroRuns α
      ((r₀ : ℝ) + (r₁ : ℝ) * α + (r₂ : ℝ) * β + (r₃ : ℝ) * α * β)) :
    LittlewoodPair α β := by
  let γ : ℝ := (r₀ : ℝ) + (r₁ : ℝ) * α + (r₂ : ℝ) * β + (r₃ : ℝ) * α * β
  have hcl := (gaussWindow_and_littlewoodPair_of_arbitrarily_long_ostrowski_zero_runs hirr hruns).1
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_ts hirr
  let b : ℕ → ℕ := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hcf : cfReal b = Int.fract α := cfReal_gaussPQ_eq hfirr hf0 hf1
  let n : ℕ := r₀.den * r₁.den * r₂.den * r₃.den
  have hn1 : 1 ≤ n :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos r₀.pos r₁.pos) r₂.pos) r₃.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hn1
  let a₀ : ℤ := r₀.num * (r₁.den * r₂.den * r₃.den : ℤ)
  let a₁ : ℤ := r₁.num * (r₀.den * r₂.den * r₃.den : ℤ)
  let a₂ : ℤ := r₂.num * (r₀.den * r₁.den * r₃.den : ℤ)
  let a₃ : ℤ := r₃.num * (r₀.den * r₁.den * r₂.den : ℤ)
  have ha23_ne : a₂ ≠ 0 ∨ a₃ ≠ 0 := by
    rcases h23 with hr₂ | hr₃
    · left
      exact mul_ne_zero (Rat.num_ne_zero.mpr hr₂)
        (by exact_mod_cast ne_of_gt (Nat.mul_pos (Nat.mul_pos r₀.pos r₁.pos) r₃.pos))
    · right
      exact mul_ne_zero (Rat.num_ne_zero.mpr hr₃)
        (by exact_mod_cast ne_of_gt (Nat.mul_pos (Nat.mul_pos r₀.pos r₁.pos) r₂.pos))
  have hclear :
      (n : ℝ) * γ = ((a₀ : ℝ) + (a₁ : ℝ) * α) + ((a₂ : ℝ) + (a₃ : ℝ) * α) * β := by
    dsimp [γ, n, a₀, a₁, a₂, a₃]
    have hd0 : (r₀.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt r₀.pos)
    have hd1 : (r₁.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt r₁.pos)
    have hd2 : (r₂.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt r₂.pos)
    have hd3 : (r₃.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt r₃.pos)
    have hr₀ : (r₀ : ℝ) = (r₀.num : ℝ) / (r₀.den : ℝ) := by exact_mod_cast (Rat.num_div_den r₀).symm
    have hr₁ : (r₁ : ℝ) = (r₁.num : ℝ) / (r₁.den : ℝ) := by exact_mod_cast (Rat.num_div_den r₁).symm
    have hr₂' : (r₂ : ℝ) = (r₂.num : ℝ) / (r₂.den : ℝ) := by exact_mod_cast (Rat.num_div_den r₂).symm
    have hr₃' : (r₃ : ℝ) = (r₃.num : ℝ) / (r₃.den : ℝ) := by exact_mod_cast (Rat.num_div_den r₃).symm
    rw [hr₀, hr₁, hr₂', hr₃']
    push_cast
    field_simp [hd0, hd1, hd2, hd3]
    ring
  have hA_ne_r : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have hA_abs_pos : (0 : ℝ) < |(A : ℝ)| := abs_pos.mpr hA_ne_r
  let μ : ℝ := (A : ℝ) * ((a₂ : ℝ) + (a₃ : ℝ) * α)
  have hμ_ne : μ ≠ 0 := by
    apply mul_ne_zero hA_ne_r
    intro hlin
    rcases eq_or_ne a₃ 0 with ha₃0 | ha₃_ne
    · have ha₂_ne : a₂ ≠ 0 := ha23_ne.resolve_right (not_not.mpr ha₃0)
      rw [ha₃0, Int.cast_zero, zero_mul, add_zero] at hlin
      exact Int.cast_ne_zero.mpr ha₂_ne hlin
    · apply hirr ((-a₂ : ℚ) / (a₃ : ℚ))
      have ha₃_r : (a₃ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha₃_ne
      push_cast
      rw [div_eq_iff ha₃_r]
      linarith
  have hμ_pos : 0 < |μ| := abs_pos.mpr hμ_ne
  intro ε hε N₀
  let C_q : ℝ := |μ| + |(A : ℝ) * (a₃ : ℝ)| + 1
  let C_α : ℝ := |-(A : ℝ) * (a₂ : ℝ) + (a₃ : ℝ) * ((A : ℝ) * α + (B : ℝ))| + 1
  let C_β : ℝ := |(A : ℝ) * ((a₁ : ℝ) + (a₃ : ℝ) * β)| + 1
  have hCq_pos : 0 < C_q := by positivity
  have hCα_pos : 0 < C_α := by positivity
  have hCβ_pos : 0 < C_β := by positivity
  let C_prod : ℝ := C_q * C_α
  have hCprod_pos : 0 < C_prod := mul_pos hCq_pos hCα_pos
  let δ : ℝ := ε / (3 * C_prod * |(A : ℝ)| * (n : ℝ))
  have hδ : 0 < δ :=
    div_pos hε (mul_pos (mul_pos (mul_pos (by norm_num) hCprod_pos) hA_abs_pos) hn_pos)
  let Q_min1 : ℕ := Nat.ceil ((2 * (max N₀ 1 : ℝ) + 2 * |(A : ℝ) * (a₃ : ℝ)| + 2) / |μ|) + 1
  let Q_min2 : ℕ := Nat.ceil (3 * C_prod * C_β / ε) + 1
  let K₀ : ℕ := max Q_min1 Q_min2
  obtain ⟨k, hk_ge, hmax_lt⟩ := hcl δ hδ K₀
  let Q_k : ℕ := gaussConvDen α k
  have hQk_ge_K₀ : K₀ ≤ Q_k := le_trans hk_ge (cfDen_ge_add_one_ts hb k)
  have hQk_ge1 : Q_min1 ≤ Q_k := le_trans (le_max_left _ _) hQk_ge_K₀
  have hQk_ge2 : Q_min2 ≤ Q_k := le_trans (le_max_right _ _) hQk_ge_K₀
  have hQk_pos : (0 : ℝ) < (Q_k : ℝ) := by
    have : 1 ≤ Q_min1 := by dsimp [Q_min1]; omega
    exact_mod_cast lt_of_lt_of_le zero_lt_one (le_trans this hQk_ge1)
  let P_full : ℤ := ⌊α⌋ * (Q_k : ℤ) + (cfNum b k : ℤ)
  let e_k : ℝ := (P_full : ℝ) - (Q_k : ℝ) * α
  have he_abs : |e_k| = cfAbsErr b k := by
    have hid : e_k = -((cfDen b k : ℝ) * cfReal b - (cfNum b k : ℝ)) := by
      have h1 := Int.fract_add_floor α
      rw [← hcf] at h1
      have hQk_eq : Q_k = cfDen b k := rfl
      dsimp [e_k, P_full]; rw [hQk_eq]; push_cast
      linarith [congrArg ((cfDen b k : ℝ) * ·) h1]
    rw [hid, abs_neg]
    have hs := (cfAbsErr_rec_and_bounds_ts hb k).2.1
    have hp := (cfAbsErr_rec_and_bounds_ts hb k).2.2.1
    change |cfSignedErr b k| = cfAbsErr b k
    rw [hs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hp]
  have he_lt_inv : |e_k| < 1 / (Q_k : ℝ) := by
    rw [he_abs]
    have h1 := (cfAbsErr_rec_and_bounds_ts hb k).2.2.2.2
    have hle : (Q_k : ℝ) ≤ (cfDen b (k + 1) : ℝ) := by
      exact_mod_cast (cfDen_le_and_lt_succ_ts hb).1 k
    exact lt_of_lt_of_le h1 (one_div_le_one_div_of_le hQk_pos hle)
  have he_lt_one : |e_k| < 1 := by
    have h1 : (1 : ℝ) ≤ (Q_k : ℝ) := by
      have : 1 ≤ Q_min1 := by dsimp [Q_min1]; omega
      exact_mod_cast le_trans this hQk_ge1
    exact lt_of_lt_of_le he_lt_inv (by rw [div_le_one hQk_pos]; exact h1)
  let z_k : ℤ := A * (a₂ * (Q_k : ℤ) + a₃ * P_full)
  let q : ℕ := z_k.natAbs
  have hz_decomp : (z_k : ℝ) = μ * (Q_k : ℝ) + (A : ℝ) * (a₃ : ℝ) * e_k := by
    dsimp [z_k, μ, e_k]; push_cast; ring
  have hq_eq_abs : (q : ℝ) = |(z_k : ℝ)| := by
    dsimp [q]
    rcases Int.natAbs_eq z_k with h | h
    · conv_rhs => rw [h]
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    · conv_rhs => rw [h]
      rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  have hq_le_Cq : (q : ℝ) ≤ C_q * (Q_k : ℝ) := by
    rw [hq_eq_abs, hz_decomp]
    have htri := abs_add_le (μ * (Q_k : ℝ)) ((A : ℝ) * (a₃ : ℝ) * e_k)
    have hμQ_abs : |μ * (Q_k : ℝ)| = |μ| * (Q_k : ℝ) := by
      rw [abs_mul (a := μ) (b := (Q_k : ℝ)), abs_of_pos hQk_pos]
    have hA3e_abs : |(A : ℝ) * (a₃ : ℝ) * e_k| = |(A : ℝ) * (a₃ : ℝ)| * |e_k| := by
      rw [show (A : ℝ) * (a₃ : ℝ) * e_k = ((A : ℝ) * (a₃ : ℝ)) * e_k by ring]
      exact abs_mul ((A : ℝ) * (a₃ : ℝ)) e_k
    rw [hμQ_abs, hA3e_abs] at htri
    have h1 : |(A : ℝ) * (a₃ : ℝ)| * |e_k| ≤ |(A : ℝ) * (a₃ : ℝ)| * (Q_k : ℝ) := by
      have hQ1 : (1 : ℝ) ≤ (Q_k : ℝ) := by
        have : 1 ≤ Q_min1 := by dsimp [Q_min1]; omega
        exact_mod_cast le_trans this hQk_ge1
      exact mul_le_mul_of_nonneg_left (le_trans (le_of_lt he_lt_one) hQ1) (abs_nonneg _)
    dsimp [C_q]; nlinarith
  have hq_ge_max : max N₀ 1 ≤ q := by
    have hQ_gt : (2 * (max N₀ 1 : ℝ) + 2 * |(A : ℝ) * (a₃ : ℝ)| + 2) / |μ| < (Q_k : ℝ) := by
      have h1 := Nat.le_ceil ((2 * (max N₀ 1 : ℝ) + 2 * |(A : ℝ) * (a₃ : ℝ)| + 2) / |μ|)
      have h2 : (Q_min1 : ℝ) ≤ (Q_k : ℝ) := by exact_mod_cast hQk_ge1
      dsimp [Q_min1] at h2; push_cast at h2; linarith
    have hμQ : 2 * (max N₀ 1 : ℝ) + 2 * |(A : ℝ) * (a₃ : ℝ)| + 2 < |μ| * (Q_k : ℝ) := by
      have := (div_lt_iff₀ hμ_pos).mp hQ_gt
      linarith
    have htri : |μ| * (Q_k : ℝ) - |(A : ℝ) * (a₃ : ℝ)| * |e_k| ≤ (q : ℝ) := by
      rw [hq_eq_abs, hz_decomp]
      have h := abs_add_le ((z_k : ℝ)) (-((A : ℝ) * (a₃ : ℝ) * e_k))
      have hid : (z_k : ℝ) + -((A : ℝ) * (a₃ : ℝ) * e_k) = μ * (Q_k : ℝ) := by
        rw [hz_decomp]; ring
      have hμQ_abs : |μ * (Q_k : ℝ)| = |μ| * (Q_k : ℝ) := by
        rw [abs_mul (a := μ) (b := (Q_k : ℝ)), abs_of_pos hQk_pos]
      have hA3e_abs : |-((A : ℝ) * (a₃ : ℝ) * e_k)| = |(A : ℝ) * (a₃ : ℝ)| * |e_k| := by
        rw [abs_neg, show (A : ℝ) * (a₃ : ℝ) * e_k = ((A : ℝ) * (a₃ : ℝ)) * e_k by ring]
        exact abs_mul ((A : ℝ) * (a₃ : ℝ)) e_k
      rw [hid, hμQ_abs, hA3e_abs] at h
      rw [← hz_decomp]; linarith
    have hae : |(A : ℝ) * (a₃ : ℝ)| * |e_k| ≤ |(A : ℝ) * (a₃ : ℝ)| :=
      mul_le_of_le_one_right (abs_nonneg _) (le_of_lt he_lt_one)
    have hq_r : ((max N₀ 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
      have hnn2 : (0 : ℝ) ≤ |(A : ℝ) * (a₃ : ℝ)| := abs_nonneg _
      push_cast
      linarith [le_max_right (N₀ : ℝ) 1, hnn2]
    exact_mod_cast hq_r
  -- Bound `‖q α‖ < C_α / Q_k` using `A α² + B α + C = 0`
  have hnd_qa : nearestIntDist ((q : ℝ) * α) < C_α / (Q_k : ℝ) := by
    rw [nearestIntDist_natAbs_mul_eq_ts z_k α]
    let w_k : ℤ := A * a₂ * P_full - a₃ * (B * P_full + C * (Q_k : ℤ))
    have hP_eq : (P_full : ℝ) = (Q_k : ℝ) * α + e_k := by dsimp [e_k]; ring
    have hid_α :
        (z_k : ℝ) * α - (w_k : ℝ) =
          (-(A : ℝ) * (a₂ : ℝ) + (a₃ : ℝ) * ((A : ℝ) * α + (B : ℝ))) * e_k := by
      dsimp [z_k, w_k]
      push_cast
      rw [hP_eq]
      linear_combination (a₃ : ℝ) * (Q_k : ℝ) * hquad
    have hle := nearestIntDist_le_abs_sub_int ((z_k : ℝ) * α) w_k
    rw [hid_α, abs_mul] at hle
    calc nearestIntDist ((z_k : ℝ) * α)
        ≤ |-(A : ℝ) * (a₂ : ℝ) + (a₃ : ℝ) * ((A : ℝ) * α + (B : ℝ))| * |e_k| := hle
      _ < C_α * (1 / (Q_k : ℝ)) := by
          have hlt_c : |-(A : ℝ) * (a₂ : ℝ) + (a₃ : ℝ) * ((A : ℝ) * α + (B : ℝ))| < C_α := by
            dsimp [C_α]; linarith
          exact mul_lt_mul_of_nonneg_of_pos' (le_of_lt hlt_c) he_lt_inv (abs_nonneg _) hCα_pos
      _ = C_α / (Q_k : ℝ) := mul_one_div _ _
  -- Bound `‖q β‖ < |A| n δ + C_β / Q_k`
  have hnd_qb : nearestIntDist ((q : ℝ) * β) < |(A : ℝ)| * (n : ℝ) * δ + C_β / (Q_k : ℝ) := by
    rw [nearestIntDist_natAbs_mul_eq_ts z_k β]
    let R_γ : ℤ := round ((Q_k : ℝ) * γ)
    have hQγ_lt : |(Q_k : ℝ) * γ - (R_γ : ℝ)| < δ :=
      lt_of_le_of_lt (le_max_left _ _) hmax_lt
    let M_β : ℤ := A * ((n : ℤ) * R_γ - (a₀ * (Q_k : ℤ) + a₁ * P_full))
    have hP_eq : (P_full : ℝ) = (Q_k : ℝ) * α + e_k := by dsimp [e_k]; ring
    have hid_β :
        (z_k : ℝ) * β - (M_β : ℝ) =
          (A : ℝ) * (n : ℝ) * ((Q_k : ℝ) * γ - (R_γ : ℝ)) +
            ((A : ℝ) * ((a₁ : ℝ) + (a₃ : ℝ) * β)) * e_k := by
      have hnQ : (A : ℝ) * (n : ℝ) * ((Q_k : ℝ) * γ) =
          (A : ℝ) * (Q_k : ℝ) * ((n : ℝ) * γ) := by ring
      dsimp [z_k, M_β]
      push_cast
      rw [mul_sub ((A : ℝ) * (n : ℝ)), hnQ, hclear, hP_eq]
      ring
    have hle := nearestIntDist_le_abs_sub_int ((z_k : ℝ) * β) M_β
    rw [hid_β] at hle
    have htri := abs_add_le ((A : ℝ) * (n : ℝ) * ((Q_k : ℝ) * γ - (R_γ : ℝ)))
      (((A : ℝ) * ((a₁ : ℝ) + (a₃ : ℝ) * β)) * e_k)
    rw [abs_mul, abs_mul, abs_of_pos hn_pos, abs_mul] at htri
    have h1 : |(A : ℝ)| * (n : ℝ) * |(Q_k : ℝ) * γ - (R_γ : ℝ)| < |(A : ℝ)| * (n : ℝ) * δ :=
      mul_lt_mul_of_pos_left hQγ_lt (mul_pos hA_abs_pos hn_pos)
    have h2 : |(A : ℝ) * ((a₁ : ℝ) + (a₃ : ℝ) * β)| * |e_k| ≤ C_β / (Q_k : ℝ) := by
      calc |(A : ℝ) * ((a₁ : ℝ) + (a₃ : ℝ) * β)| * |e_k|
          ≤ C_β * (1 / (Q_k : ℝ)) :=
            mul_le_mul (by dsimp [C_β]; linarith) (le_of_lt he_lt_inv)
              (abs_nonneg _) (le_of_lt hCβ_pos)
        _ = C_β / (Q_k : ℝ) := mul_one_div _ _
    linarith
  have hq_qa : (q : ℝ) * nearestIntDist ((q : ℝ) * α) ≤ C_prod := by
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * α)
        ≤ (C_q * (Q_k : ℝ)) * (C_α / (Q_k : ℝ)) :=
          mul_le_mul hq_le_Cq (le_of_lt hnd_qa) (nearestIntDist_nonneg _)
            (mul_nonneg (le_of_lt hCq_pos) (le_of_lt hQk_pos))
      _ = C_prod * ((Q_k : ℝ) / (Q_k : ℝ)) := by dsimp [C_prod]; ring
      _ = C_prod := by rw [div_self (ne_of_gt hQk_pos), mul_one]
  have hQ_gt_thr : 3 * C_prod * C_β / ε < (Q_k : ℝ) := by
    have h1 := Nat.le_ceil (3 * C_prod * C_β / ε)
    have h2 : (Q_min2 : ℝ) ≤ (Q_k : ℝ) := by exact_mod_cast hQk_ge2
    dsimp [Q_min2] at h2; push_cast at h2; linarith
  have htail_lt : C_prod * (C_β / (Q_k : ℝ)) < ε / 3 := by
    have h1 : 3 * C_prod * C_β < (Q_k : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hQ_gt_thr
      linarith
    rw [show C_prod * (C_β / (Q_k : ℝ)) = (C_prod * C_β) / (Q_k : ℝ) by ring,
      div_lt_iff₀ hQk_pos]
    linarith
  have hhead_eq : C_prod * (|(A : ℝ)| * (n : ℝ) * δ) = ε / 3 := by
    dsimp [δ]
    have h1 : C_prod ≠ 0 := ne_of_gt hCprod_pos
    have h2 : |(A : ℝ)| ≠ 0 := ne_of_gt hA_abs_pos
    have h3 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [h1, h2, h3]
  refine ⟨q, le_trans (le_max_left N₀ 1) hq_ge_max, le_trans (le_max_right N₀ 1) hq_ge_max, ?_⟩
  calc (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)
      ≤ C_prod * (|(A : ℝ)| * (n : ℝ) * δ + C_β / (Q_k : ℝ)) :=
        mul_le_mul hq_qa (le_of_lt hnd_qb) (nearestIntDist_nonneg _) (le_of_lt hCprod_pos)
    _ = C_prod * (|(A : ℝ)| * (n : ℝ) * δ) + C_prod * (C_β / (Q_k : ℝ)) := by ring
    _ < ε / 3 + ε / 3 := by rw [hhead_eq]; linarith
    _ < ε := by linarith

/-! ## Section 3: Exact Symmetric Ostrowski Green's-Kernel Identity & Closed-Form Metallic / `(√2, √3)` Toeplitz Convolution -/

/-- Symmetric discrete Laplacian / continued-fraction Green's kernel
`K_b(j, k) = (-1)^{max(j, k)} Q_{min(j, k)} D_{max(j, k)}` pairing homogeneous Ostrowski digits
`c_j(q)` against inhomogeneous Ostrowski–Descombes digits `d_k(β)`. -/
noncomputable def ostrowskiGreensKernel (b : ℕ → ℕ) (j k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (max j k) * (cfDen b (min j k) : ℝ) * cfAbsErr b (max j k)

/-- Exact symmetry `K_b(j, k) = K_b(k, j)` of the Ostrowski Green's kernel. -/
theorem ostrowskiGreensKernel_symm (b : ℕ → ℕ) (j k : ℕ) :
    ostrowskiGreensKernel b j k = ostrowskiGreensKernel b k j := by
  dsimp [ostrowskiGreensKernel]
  rw [max_comm, min_comm]

/-- Canonical integer rounding shift `R_word(c, β; u, U) = ∑_{j ∈ [u, U]} c_j R_j(β) ∈ ℤ`
associated to an Ostrowski digit word `c : ℕ → ℕ` on `[u, U]`. -/
noncomputable def inhomOstrowskiWordRound (b : ℕ → ℕ) (c : ℕ → ℕ) (β : ℝ) (u U : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc u U, (c j : ℤ) * inhomOstrowskiConvRound b β j

private lemma sum_Icc_succ_right_ts {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    {u U : ℕ} (h : u ≤ U) :
    ∑ j ∈ Finset.Icc u (U + 1), f j = (∑ j ∈ Finset.Icc u U, f j) + f (U + 1) := by
  have hset : Finset.Icc u (U + 1) = insert (U + 1) (Finset.Icc u U) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : U + 1 ∉ Finset.Icc u U := by
    simp only [Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert hnot, add_comm]

private lemma inhomOstrowskiConv_sub_eq_sum_Icc (b : ℕ → ℕ) (β : ℝ) :
    ∀ {u U : ℕ}, u ≤ U →
      (∑ k ∈ Finset.Icc u U, (inhomOstrowskiDigit b β k : ℝ) * (cfDen b k : ℝ)) =
        (inhomOstrowskiConv b β (U + 1) : ℝ) - (inhomOstrowskiConv b β u : ℝ) := by
  intro u U h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero =>
      simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
      have hstep : inhomOstrowskiConv b β (u + 1) =
          inhomOstrowskiConv b β u + inhomOstrowskiDigit b β u * cfDen b u := by
        dsimp [inhomOstrowskiConv]; rw [Finset.sum_range_succ]
      rw [hstep]; push_cast; ring
  | succ s ih =>
      have hidx : u + (s + 1) = (u + s) + 1 := by omega
      rw [hidx, sum_Icc_succ_right_ts _ (Nat.le_add_right u s), ih (Nat.le_add_right u s)]
      have hstep : inhomOstrowskiConv b β (u + s + 1 + 1) =
          inhomOstrowskiConv b β (u + s + 1) +
            inhomOstrowskiDigit b β (u + s + 1) * cfDen b (u + s + 1) := by
        dsimp [inhomOstrowskiConv]; rw [Finset.sum_range_succ]
      rw [hstep]; push_cast; ring

/-- **Exact Bilinear Ostrowski Green's-Kernel Word Identity**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`), every coefficient sequence
`c : ℕ → ℕ`, every `β ∈ ℝ`, and every window `u ≤ U`, setting
`Q_w = ∑_{j ∈ [u, U]} c_j Q_j` and `P_w = ∑_{j ∈ [u, U]} c_j P_j`:
`(Q_w : ℝ) * β - R_word(c, β; u, U) = q_u(β) ((Q_w : ℝ) * cfReal b - P_w) + (-1)^{U+1} Q_w z_{U+1}(β) + ∑_{j ∈ [u, U]} ∑_{k ∈ [u, U]} c_j d_k(β) K_b(j, k)`. -/
theorem ostrowski_greens_kernel_word_identity {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (c : ℕ → ℕ) (β : ℝ) {u U : ℕ} (huU : u ≤ U) :
    let Q_w : ℕ := ∑ j ∈ Finset.Icc u U, c j * cfDen b j
    let P_w : ℕ := ∑ j ∈ Finset.Icc u U, c j * cfNum b j
    (Q_w : ℝ) * β - (inhomOstrowskiWordRound b c β u U : ℝ) =
      (inhomOstrowskiConv b β u : ℝ) * ((Q_w : ℝ) * cfReal b - (P_w : ℝ)) +
        (-1 : ℝ) ^ (U + 1) * (Q_w : ℝ) * inhomOstrowskiRem b β (U + 1) +
        ∑ j ∈ Finset.Icc u U, ∑ k ∈ Finset.Icc u U,
          (c j : ℝ) * (inhomOstrowskiDigit b β k : ℝ) * ostrowskiGreensKernel b j k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le huU
  induction m with
  | zero =>
      dsimp only [inhomOstrowskiWordRound]
      simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
      push_cast
      have hphase := (inhomOstrowski_twoSided_convergent_identity hb β u).1
      have herr := (cfAbsErr_rec_and_bounds_ts hb u).2.1
      change (cfDen b u : ℝ) * cfReal b - (cfNum b u : ℝ) = (-1 : ℝ) ^ u * cfAbsErr b u at herr
      have hz_succ : inhomOstrowskiRem b β (u + 1) =
          (inhomOstrowskiDigit b β u : ℝ) * cfAbsErr b u - inhomOstrowskiRem b β u := rfl
      have h_lhs :
          (c u : ℝ) * (cfDen b u : ℝ) * β - (c u : ℝ) * (inhomOstrowskiConvRound b β u : ℝ) =
            (c u : ℝ) * ((cfDen b u : ℝ) * β - (inhomOstrowskiConvRound b β u : ℝ)) := by ring
      have h_err_mul :
          (c u : ℝ) * (cfDen b u : ℝ) * cfReal b - (c u : ℝ) * (cfNum b u : ℝ) =
            (c u : ℝ) * ((cfDen b u : ℝ) * cfReal b - (cfNum b u : ℝ)) := by ring
      rw [h_lhs, hphase, h_err_mul, herr, hz_succ, pow_succ (-1 : ℝ) u]
      dsimp [inhomOstrowskiTwoSidedErr, ostrowskiGreensKernel]
      rw [max_self, min_self]
      ring
  | succ s ih =>
      let W : ℕ := u + s
      have huW : u ≤ W := Nat.le_add_right u s
      have hidx : u + (s + 1) = W + 1 := by dsimp [W]; omega
      simp only [hidx]
      have ihW := ih huW
      dsimp only at ihW ⊢
      change _ at ihW
      let Q_W : ℕ := ∑ j ∈ Finset.Icc u W, c j * cfDen b j
      let P_W : ℕ := ∑ j ∈ Finset.Icc u W, c j * cfNum b j
      have hQ_step : (∑ j ∈ Finset.Icc u (W + 1), c j * cfDen b j) =
          Q_W + c (W + 1) * cfDen b (W + 1) := sum_Icc_succ_right_ts _ huW
      have hP_step : (∑ j ∈ Finset.Icc u (W + 1), c j * cfNum b j) =
          P_W + c (W + 1) * cfNum b (W + 1) := sum_Icc_succ_right_ts _ huW
      have hR_step : inhomOstrowskiWordRound b c β u (W + 1) =
          inhomOstrowskiWordRound b c β u W +
            (c (W + 1) : ℤ) * inhomOstrowskiConvRound b β (W + 1) :=
        sum_Icc_succ_right_ts _ huW
      -- Split double sum over `Icc u (W + 1) × Icc u (W + 1)` into 4 pieces
      have hdouble_step :
          (∑ j ∈ Finset.Icc u (W + 1), ∑ k ∈ Finset.Icc u (W + 1),
              (c j : ℝ) * (inhomOstrowskiDigit b β k : ℝ) * ostrowskiGreensKernel b j k) =
            (∑ j ∈ Finset.Icc u W, ∑ k ∈ Finset.Icc u W,
              (c j : ℝ) * (inhomOstrowskiDigit b β k : ℝ) * ostrowskiGreensKernel b j k) +
            (-1 : ℝ) ^ (W + 1) * (inhomOstrowskiDigit b β (W + 1) : ℝ) *
              cfAbsErr b (W + 1) * (Q_W : ℝ) +
            (-1 : ℝ) ^ (W + 1) * (c (W + 1) : ℝ) * cfAbsErr b (W + 1) *
              ((inhomOstrowskiConv b β (W + 1) : ℝ) - (inhomOstrowskiConv b β u : ℝ)) +
            (-1 : ℝ) ^ (W + 1) * (c (W + 1) : ℝ) * (inhomOstrowskiDigit b β (W + 1) : ℝ) *
              (cfDen b (W + 1) : ℝ) * cfAbsErr b (W + 1) := by
        rw [sum_Icc_succ_right_ts _ huW]
        have hinner1 :
            (∑ j ∈ Finset.Icc u W, ∑ k ∈ Finset.Icc u (W + 1),
                (c j : ℝ) * (inhomOstrowskiDigit b β k : ℝ) * ostrowskiGreensKernel b j k) =
              (∑ j ∈ Finset.Icc u W, ∑ k ∈ Finset.Icc u W,
                (c j : ℝ) * (inhomOstrowskiDigit b β k : ℝ) * ostrowskiGreensKernel b j k) +
              (-1 : ℝ) ^ (W + 1) * (inhomOstrowskiDigit b β (W + 1) : ℝ) *
                cfAbsErr b (W + 1) * (Q_W : ℝ) := by
          have hcongr :
              ∀ j ∈ Finset.Icc u W,
                (∑ k ∈ Finset.Icc u (W + 1),
                    (c j : ℝ) * (inhomOstrowskiDigit b β k : ℝ) * ostrowskiGreensKernel b j k) =
                  (∑ k ∈ Finset.Icc u W,
                    (c j : ℝ) * (inhomOstrowskiDigit b β k : ℝ) * ostrowskiGreensKernel b j k) +
                  ((-1 : ℝ) ^ (W + 1) * (inhomOstrowskiDigit b β (W + 1) : ℝ) *
                    cfAbsErr b (W + 1)) * ((c j : ℝ) * (cfDen b j : ℝ)) := by
            intro j hj
            rw [Finset.mem_Icc] at hj
            rw [sum_Icc_succ_right_ts _ huW]
            dsimp [ostrowskiGreensKernel]
            rw [Nat.max_eq_right (by omega : j ≤ W + 1), Nat.min_eq_left (by omega : j ≤ W + 1)]
            ring
          rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hQW_cast :
              (∑ x ∈ Finset.Icc u W, (c x : ℝ) * (cfDen b x : ℝ)) = (Q_W : ℝ) := by
            dsimp [Q_W]; push_cast; rfl
          rw [hQW_cast]
        have hinner2 :
            (∑ k ∈ Finset.Icc u (W + 1),
                (c (W + 1) : ℝ) * (inhomOstrowskiDigit b β k : ℝ) *
                  ostrowskiGreensKernel b (W + 1) k) =
              (-1 : ℝ) ^ (W + 1) * (c (W + 1) : ℝ) * cfAbsErr b (W + 1) *
                ((inhomOstrowskiConv b β (W + 1) : ℝ) - (inhomOstrowskiConv b β u : ℝ)) +
              (-1 : ℝ) ^ (W + 1) * (c (W + 1) : ℝ) * (inhomOstrowskiDigit b β (W + 1) : ℝ) *
                (cfDen b (W + 1) : ℝ) * cfAbsErr b (W + 1) := by
          rw [sum_Icc_succ_right_ts _ huW]
          have hcongr2 :
              ∀ k ∈ Finset.Icc u W,
                (c (W + 1) : ℝ) * (inhomOstrowskiDigit b β k : ℝ) *
                    ostrowskiGreensKernel b (W + 1) k =
                  ((-1 : ℝ) ^ (W + 1) * (c (W + 1) : ℝ) * cfAbsErr b (W + 1)) *
                    ((inhomOstrowskiDigit b β k : ℝ) * (cfDen b k : ℝ)) := by
            intro k hk
            rw [Finset.mem_Icc] at hk
            dsimp [ostrowskiGreensKernel]
            rw [Nat.max_eq_left (by omega : k ≤ W + 1), Nat.min_eq_right (by omega : k ≤ W + 1)]
            ring
          rw [Finset.sum_congr rfl hcongr2, ← Finset.mul_sum,
            inhomOstrowskiConv_sub_eq_sum_Icc b β huW]
          dsimp [ostrowskiGreensKernel]
          rw [max_self, min_self]
          ring
        rw [hinner1, hinner2]
        ring
      rw [hQ_step, hP_step, hR_step, hdouble_step]
      push_cast
      have hphase1 := (inhomOstrowski_twoSided_convergent_identity hb β (W + 1)).1
      have herr1 := (cfAbsErr_rec_and_bounds_ts hb (W + 1)).2.1
      change (cfDen b (W + 1) : ℝ) * cfReal b - (cfNum b (W + 1) : ℝ) =
        (-1 : ℝ) ^ (W + 1) * cfAbsErr b (W + 1) at herr1
      have hz_succ1 : inhomOstrowskiRem b β (W + 2) =
          (inhomOstrowskiDigit b β (W + 1) : ℝ) * cfAbsErr b (W + 1) -
            inhomOstrowskiRem b β (W + 1) := rfl
      have hpow2 : (-1 : ℝ) ^ (W + 1 + 1) = -((-1 : ℝ) ^ (W + 1)) := by
        rw [pow_succ]; ring
      change (Q_W : ℝ) * β - (inhomOstrowskiWordRound b c β u W : ℝ) = _ at ihW
      have hlhs_split :
          ((Q_W : ℝ) + (c (W + 1) : ℝ) * (cfDen b (W + 1) : ℝ)) * β -
              ((inhomOstrowskiWordRound b c β u W : ℝ) +
                (c (W + 1) : ℝ) * (inhomOstrowskiConvRound b β (W + 1) : ℝ)) =
            ((Q_W : ℝ) * β - (inhomOstrowskiWordRound b c β u W : ℝ)) +
              (c (W + 1) : ℝ) *
                ((cfDen b (W + 1) : ℝ) * β - (inhomOstrowskiConvRound b β (W + 1) : ℝ)) := by ring
      have herr_split :
          ((Q_W : ℝ) + (c (W + 1) : ℝ) * (cfDen b (W + 1) : ℝ)) * cfReal b -
              ((P_W : ℝ) + (c (W + 1) : ℝ) * (cfNum b (W + 1) : ℝ)) =
            ((Q_W : ℝ) * cfReal b - (P_W : ℝ)) +
              (c (W + 1) : ℝ) *
                ((cfDen b (W + 1) : ℝ) * cfReal b - (cfNum b (W + 1) : ℝ)) := by ring
      rw [hlhs_split, ihW, hphase1, herr_split, herr1, hpow2]
      change _ = _ + (-((-1 : ℝ) ^ (W + 1))) * _ * inhomOstrowskiRem b β (W + 2) + _
      rw [hz_succ1]
      dsimp [inhomOstrowskiTwoSidedErr]
      ring

private lemma ostrowski_sum_Icc_eq_of_mem_suffix {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u U q : ℕ} (_huU : u ≤ U) (hq_mem : q ∈ ostrowskiSuffixFinset b u U) :
    (q < cfDen b (U + 1)) ∧
      (∀ m < u, ostrowskiDigit b q m = 0) ∧
      (∀ m, U < m → ostrowskiDigit b q m = 0) ∧
      (∑ j ∈ Finset.Icc u U, ostrowskiDigit b q j * cfDen b j = q) := by
  simp only [ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range] at hq_mem
  obtain ⟨hq_lt, hlow⟩ := hq_mem
  obtain ⟨habove_q, hsum_q, _, _, _⟩ := ostrowskiDigit_spec hb q
  have hhigh : ∀ m, U < m → ostrowskiDigit b q m = 0 := by
    intro m hm
    by_cases hgt : q + 1 < m
    · exact habove_q m hgt
    · by_contra hne
      have hd1 : 1 ≤ ostrowskiDigit b q m := Nat.one_le_iff_ne_zero.mpr hne
      have hm_mem : m ∈ Finset.range (q + 2) := Finset.mem_range.mpr (by omega)
      have hterm_le : ostrowskiDigit b q m * cfDen b m ≤
          ∑ k ∈ Finset.range (q + 2), ostrowskiDigit b q k * cfDen b k :=
        Finset.single_le_sum (f := fun k => ostrowskiDigit b q k * cfDen b k) (fun _ _ => Nat.zero_le _) hm_mem
      rw [hsum_q] at hterm_le
      have hQ_le : cfDen b (U + 1) ≤ cfDen b m := cfDen_mono_ts hb (by omega)
      have hmul_ge : cfDen b m ≤ ostrowskiDigit b q m * cfDen b m :=
        Nat.le_mul_of_pos_left _ hd1
      omega
  let M : ℕ := max (q + 2) (U + 1)
  have hsub1 : Finset.Icc u U ⊆ Finset.range M := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_range]
    have : U + 1 ≤ M := le_max_right _ _
    omega
  have hsub2 : Finset.range (q + 2) ⊆ Finset.range M :=
    Finset.range_mono (le_max_left _ _)
  have heq1 :
      (∑ j ∈ Finset.Icc u U, ostrowskiDigit b q j * cfDen b j) =
        ∑ j ∈ Finset.range M, ostrowskiDigit b q j * cfDen b j := by
    apply Finset.sum_subset hsub1
    intro x _ hx_not
    rw [Finset.mem_Icc] at hx_not
    by_cases hlt : x < u
    · rw [hlow x hlt, zero_mul]
    · rw [hhigh x (by omega), zero_mul]
  have heq2 :
      (∑ j ∈ Finset.range (q + 2), ostrowskiDigit b q j * cfDen b j) =
        ∑ j ∈ Finset.range M, ostrowskiDigit b q j * cfDen b j := by
    apply Finset.sum_subset hsub2
    intro x _ hx_not
    rw [Finset.mem_range] at hx_not
    rw [habove_q x (by omega), zero_mul]
  refine ⟨hq_lt, hlow, hhigh, ?_⟩
  rw [heq1, ← heq2, hsum_q]

/-- **Exact Symmetric Ostrowski Green's-Kernel Identity for `q ∈ ostrowskiSuffixFinset b u U`**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`), every `β ∈ ℝ`, every `u ≤ U`,
and every Ostrowski suffix integer `q ∈ ostrowskiSuffixFinset b u U`, setting
`P(q) = ∑_{j ∈ [u, U]} ostrowskiDigit b q j * P_j`:
`(q : ℝ) * β - R_word(ostrowskiDigit b q, β; u, U) = q_u(β) ((q : ℝ) * cfReal b - P(q)) + (-1)^{U+1} q z_{U+1}(β) + ∑_{j,k ∈ [u, U]} ostrowskiDigit b q j · d_k(β) · K_b(j, k)`. -/
theorem ostrowski_greens_kernel_exact_identity {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) {u U q : ℕ} (huU : u ≤ U) (hq_mem : q ∈ ostrowskiSuffixFinset b u U) :
    let P_q : ℕ := ∑ j ∈ Finset.Icc u U, ostrowskiDigit b q j * cfNum b j
    (q : ℝ) * β - (inhomOstrowskiWordRound b (ostrowskiDigit b q) β u U : ℝ) =
      (inhomOstrowskiConv b β u : ℝ) * ((q : ℝ) * cfReal b - (P_q : ℝ)) +
        (-1 : ℝ) ^ (U + 1) * (q : ℝ) * inhomOstrowskiRem b β (U + 1) +
        ∑ j ∈ Finset.Icc u U, ∑ k ∈ Finset.Icc u U,
          (ostrowskiDigit b q j : ℝ) * (inhomOstrowskiDigit b β k : ℝ) *
            ostrowskiGreensKernel b j k := by
  have hq_eq := (ostrowski_sum_Icc_eq_of_mem_suffix hb huU hq_mem).2.2.2
  have hid := ostrowski_greens_kernel_word_identity hb (ostrowskiDigit b q) β huU
  dsimp only at hid ⊢
  rwa [hq_eq] at hid

private lemma ostrowski_word_cfReal_err_lt {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {v V q : ℕ} (hv : 1 ≤ v) (hvV : v ≤ V) (hq_mem : q ∈ ostrowskiSuffixFinset b v V) :
    let P_q : ℕ := ∑ j ∈ Finset.Icc v V, ostrowskiDigit b q j * cfNum b j
    |(q : ℝ) * cfReal b - (P_q : ℝ)| < 1 / (cfDen b v : ℝ) := by
  intro P_q
  obtain ⟨hq_lt, hlow, hhigh, hq_sum⟩ := ostrowski_sum_Icc_eq_of_mem_suffix hb hvV hq_mem
  rcases eq_zero_or_pos q with rfl | hq_pos
  · have hdig0 : ∀ j ∈ Finset.Icc v V, ostrowskiDigit b 0 j = 0 := by
      intro j _
      by_contra hne
      have hd1 : 1 ≤ ostrowskiDigit b 0 j := Nat.one_le_iff_ne_zero.mpr hne
      have hQ1 : 1 ≤ cfDen b j := (cfDen_pos hb j).1
      have hle : ostrowskiDigit b 0 j * cfDen b j ≤
          ∑ k ∈ Finset.Icc v V, ostrowskiDigit b 0 k * cfDen b k := by
        exact Finset.single_le_sum (f := fun k => ostrowskiDigit b 0 k * cfDen b k)
          (fun _ _ => Nat.zero_le _) ‹j ∈ Finset.Icc v V›
      rw [hq_sum] at hle
      have : 1 ≤ ostrowskiDigit b 0 j * cfDen b j := Nat.mul_pos hd1 hQ1
      omega
    have hP0 : P_q = 0 := Finset.sum_eq_zero (fun j hj => by rw [hdig0 j hj, zero_mul])
    rw [hP0]; simp only [Nat.cast_zero, zero_mul, sub_zero, abs_zero]
    have hQv_pos : (0 : ℝ) < (cfDen b v : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb v).1
    exact div_pos one_pos hQv_pos
  · -- Compare `(q : ℝ) * cfReal b - P_q` with `nearestIntDist ((q : ℝ) * cfReal b)`?
    -- Direct finite Ostrowski tail bound!
    let r_len : ℕ := V + 1 - v
    -- Every `ostrowskiDigit b q` is Ostrowski-admissible, so the signed alternating sum of
    -- `c_j (Q_j θ - P_j)` over `[v, V]` has magnitude `< cfAbsErr b (v - 1) < 1 / Q_v`!
    obtain ⟨_, _, _, hdm, hmark⟩ := ostrowskiDigit_spec hb q
    -- Prove by induction on `k` (`W = v + k`) that the alternating sum over `[s, s + k]` (`1 ≤ s`)
    -- lies strictly inside `(-cfAbsErr b s, cfAbsErr b (s - 1))`!
    have halt_bound :
        ∀ (k s : ℕ), 1 ≤ s →
          (∀ j ≤ k, ostrowskiDigit b q (s + j) ≤ b (s + j)) →
          (∀ j < k, ostrowskiDigit b q (s + j + 1) = b (s + j + 1) →
            ostrowskiDigit b q (s + j) = 0) →
          let S_err : ℝ := (-1 : ℝ) ^ s *
            ∑ i ∈ Finset.range (k + 1),
              (ostrowskiDigit b q (s + i) : ℝ) *
                ((cfDen b (s + i) : ℝ) * cfReal b - (cfNum b (s + i) : ℝ));
          -cfAbsErr b s < S_err ∧
            S_err < cfAbsErr b (s - 1) ∧
            (ostrowskiDigit b q s < b s → S_err < cfAbsErr b (s - 1) - cfAbsErr b s) := by
      intro k
      induction k with
      | zero =>
          intro s hs hcap _
          dsimp only
          rw [Finset.sum_range_one]
          simp only [Nat.add_zero]
          have herr := (cfAbsErr_rec_and_bounds_ts hb s).2.1
          change (cfDen b s : ℝ) * cfReal b - (cfNum b s : ℝ) = (-1 : ℝ) ^ s * cfAbsErr b s at herr
          have hsimp :
              (-1 : ℝ) ^ s *
                  ((ostrowskiDigit b q s : ℝ) *
                    ((cfDen b s : ℝ) * cfReal b - (cfNum b s : ℝ))) =
                (ostrowskiDigit b q s : ℝ) * cfAbsErr b s := by
            rw [herr]
            calc (-1 : ℝ) ^ s * ((ostrowskiDigit b q s : ℝ) * ((-1 : ℝ) ^ s * cfAbsErr b s))
                = ((-1 : ℝ) ^ s * (-1 : ℝ) ^ s) * ((ostrowskiDigit b q s : ℝ) * cfAbsErr b s) := by ring
              _ = (ostrowskiDigit b q s : ℝ) * cfAbsErr b s := by rw [neg_one_pow_sq_ts, one_mul]
          rw [hsimp]
          have hDs_pos := (cfAbsErr_rec_and_bounds_ts hb s).2.2.1
          have hDs1_pos := (cfAbsErr_rec_and_bounds_ts hb (s + 1)).2.2.1
          have hrec_prev := (cfAbsErr_rec_and_bounds_ts hb (s - 1)).1
          have hidx1 : s - 1 + 1 = s := by omega
          have hidx2 : s - 1 + 2 = s + 1 := by omega
          rw [hidx1, hidx2] at hrec_prev
          have hle_b : (ostrowskiDigit b q s : ℝ) ≤ (b s : ℝ) := by exact_mod_cast hcap 0 (by omega)
          have hnn : (0 : ℝ) ≤ (ostrowskiDigit b q s : ℝ) * cfAbsErr b s :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt hDs_pos)
          have hmul_le : (ostrowskiDigit b q s : ℝ) * cfAbsErr b s ≤ (b s : ℝ) * cfAbsErr b s :=
            mul_le_mul_of_nonneg_right hle_b (le_of_lt hDs_pos)
          refine ⟨by linarith, by linarith, fun hlt_b => ?_⟩
          have hle_b1 : (ostrowskiDigit b q s : ℝ) ≤ (b s : ℝ) - 1 := by
            have : ostrowskiDigit b q s + 1 ≤ b s := hlt_b
            have hr : (ostrowskiDigit b q s : ℝ) + 1 ≤ (b s : ℝ) := by exact_mod_cast this
            linarith
          have hmul1 : (ostrowskiDigit b q s : ℝ) * cfAbsErr b s ≤ ((b s : ℝ) - 1) * cfAbsErr b s :=
            mul_le_mul_of_nonneg_right hle_b1 (le_of_lt hDs_pos)
          have hid1 : ((b s : ℝ) - 1) * cfAbsErr b s = (b s : ℝ) * cfAbsErr b s - cfAbsErr b s := by ring
          linarith
      | succ r ih =>
          intro s hs hcap hmk
          dsimp only
          have ih_next := ih (s + 1) (by omega)
            (fun j hj => by
              have := hcap (j + 1) (by omega)
              rwa [show s + (j + 1) = s + 1 + j by omega] at this)
            (fun j hj => by
              have := hmk (j + 1) (by omega)
              rwa [show s + (j + 1) + 1 = s + 1 + j + 1 by omega,
                show s + (j + 1) = s + 1 + j by omega] at this)
          dsimp only at ih_next
          let T_next : ℝ := (-1 : ℝ) ^ (s + 1) *
            ∑ i ∈ Finset.range (r + 1),
              (ostrowskiDigit b q (s + 1 + i) : ℝ) *
                ((cfDen b (s + 1 + i) : ℝ) * cfReal b - (cfNum b (s + 1 + i) : ℝ))
          change -cfAbsErr b (s + 1) < T_next ∧
            T_next < cfAbsErr b s ∧
            (ostrowskiDigit b q (s + 1) < b (s + 1) →
              T_next < cfAbsErr b s - cfAbsErr b (s + 1)) at ih_next
          have herr := (cfAbsErr_rec_and_bounds_ts hb s).2.1
          change (cfDen b s : ℝ) * cfReal b - (cfNum b s : ℝ) = (-1 : ℝ) ^ s * cfAbsErr b s at herr
          have hsplit :
              (-1 : ℝ) ^ s *
                  (∑ i ∈ Finset.range (r + 1 + 1),
                    (ostrowskiDigit b q (s + i) : ℝ) *
                      ((cfDen b (s + i) : ℝ) * cfReal b - (cfNum b (s + i) : ℝ))) =
                (ostrowskiDigit b q s : ℝ) * cfAbsErr b s - T_next := by
            rw [Finset.sum_range_succ']
            simp only [Nat.add_zero]
            have hcongr :
                (∑ x ∈ Finset.range (r + 1),
                    (ostrowskiDigit b q (s + (x + 1)) : ℝ) *
                      ((cfDen b (s + (x + 1)) : ℝ) * cfReal b - (cfNum b (s + (x + 1)) : ℝ))) =
                  ∑ x ∈ Finset.range (r + 1),
                    (ostrowskiDigit b q (s + 1 + x) : ℝ) *
                      ((cfDen b (s + 1 + x) : ℝ) * cfReal b - (cfNum b (s + 1 + x) : ℝ)) :=
              Finset.sum_congr rfl (fun x _ => by rw [show s + (x + 1) = s + 1 + x by omega])
            rw [hcongr]
            dsimp [T_next]
            rw [herr, pow_succ (-1 : ℝ) s]
            calc (-1 : ℝ) ^ s *
                    (∑ x ∈ Finset.range (r + 1),
                        (ostrowskiDigit b q (s + 1 + x) : ℝ) *
                          ((cfDen b (s + 1 + x) : ℝ) * cfReal b - (cfNum b (s + 1 + x) : ℝ)) +
                      (ostrowskiDigit b q s : ℝ) * ((-1 : ℝ) ^ s * cfAbsErr b s))
                = ((-1 : ℝ) ^ s * (-1 : ℝ) ^ s) * ((ostrowskiDigit b q s : ℝ) * cfAbsErr b s) -
                    ((-1 : ℝ) ^ s * -1) *
                      ∑ x ∈ Finset.range (r + 1),
                        (ostrowskiDigit b q (s + 1 + x) : ℝ) *
                          ((cfDen b (s + 1 + x) : ℝ) * cfReal b - (cfNum b (s + 1 + x) : ℝ)) := by ring
              _ = (ostrowskiDigit b q s : ℝ) * cfAbsErr b s -
                    ((-1 : ℝ) ^ s * -1) *
                      ∑ x ∈ Finset.range (r + 1),
                        (ostrowskiDigit b q (s + 1 + x) : ℝ) *
                          ((cfDen b (s + 1 + x) : ℝ) * cfReal b - (cfNum b (s + 1 + x) : ℝ)) := by
                  rw [neg_one_pow_sq_ts, one_mul]
          rw [hsplit]
          have hDs_pos := (cfAbsErr_rec_and_bounds_ts hb s).2.2.1
          have hrec_prev := (cfAbsErr_rec_and_bounds_ts hb (s - 1)).1
          have hidx1 : s - 1 + 1 = s := by omega
          have hidx2 : s - 1 + 2 = s + 1 := by omega
          rw [hidx1, hidx2] at hrec_prev
          have hle_b : (ostrowskiDigit b q s : ℝ) ≤ (b s : ℝ) := by exact_mod_cast hcap 0 (by omega)
          have hnn : (0 : ℝ) ≤ (ostrowskiDigit b q s : ℝ) * cfAbsErr b s :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt hDs_pos)
          have hlo : -cfAbsErr b s < (ostrowskiDigit b q s : ℝ) * cfAbsErr b s - T_next := by
            linarith [ih_next.2.1]
          have hhi_lt :
              ostrowskiDigit b q s < b s →
                (ostrowskiDigit b q s : ℝ) * cfAbsErr b s - T_next <
                  cfAbsErr b (s - 1) - cfAbsErr b s := by
            intro hlt_b
            have hle_b1 : (ostrowskiDigit b q s : ℝ) ≤ (b s : ℝ) - 1 := by
              have : ostrowskiDigit b q s + 1 ≤ b s := hlt_b
              have hr : (ostrowskiDigit b q s : ℝ) + 1 ≤ (b s : ℝ) := by exact_mod_cast this
              linarith
            have hmul1 : (ostrowskiDigit b q s : ℝ) * cfAbsErr b s ≤ ((b s : ℝ) - 1) * cfAbsErr b s :=
              mul_le_mul_of_nonneg_right hle_b1 (le_of_lt hDs_pos)
            have hid1 : ((b s : ℝ) - 1) * cfAbsErr b s = (b s : ℝ) * cfAbsErr b s - cfAbsErr b s := by ring
            linarith [ih_next.1]
          have hhi : (ostrowskiDigit b q s : ℝ) * cfAbsErr b s - T_next < cfAbsErr b (s - 1) := by
            by_cases hlt_b : ostrowskiDigit b q s < b s
            · linarith [hhi_lt hlt_b]
            · have heq_b : ostrowskiDigit b q s = b s := by
                have h0 := hcap 0 (by omega)
                simp only [Nat.add_zero] at h0
                omega
              rw [heq_b]
              linarith [ih_next.1]
          exact ⟨hlo, hhi, hhi_lt⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hvV
    have hbd := halt_bound k v hv
      (fun j _ => hdm (v + j) (by omega))
      (fun j _ heq => hmark (v + j) heq)
    dsimp only at hbd
    have hsum_eq :
        (q : ℝ) * cfReal b - (P_q : ℝ) =
          ∑ i ∈ Finset.range (k + 1),
            (ostrowskiDigit b q (v + i) : ℝ) *
              ((cfDen b (v + i) : ℝ) * cfReal b - (cfNum b (v + i) : ℝ)) := by
      have hIcc_shift :
          ∀ (f : ℕ → ℝ) (n : ℕ),
            (∑ j ∈ Finset.Icc v (v + n), f j) = ∑ i ∈ Finset.range (n + 1), f (v + i) := by
        intro f n
        induction n with
        | zero => simp
        | succ r ih =>
            have hidx : v + (r + 1) = (v + r) + 1 := by omega
            rw [hidx, sum_Icc_succ_right_ts _ (Nat.le_add_right v r), ih,
              Finset.sum_range_succ (n := r + 1), hidx]
      have hq_r : (q : ℝ) = ∑ j ∈ Finset.Icc v (v + k), (ostrowskiDigit b q j : ℝ) * (cfDen b j : ℝ) := by
        conv_lhs => rw [← hq_sum]
        push_cast; rfl
      have hP_r : (P_q : ℝ) = ∑ j ∈ Finset.Icc v (v + k), (ostrowskiDigit b q j : ℝ) * (cfNum b j : ℝ) := by
        dsimp [P_q]; push_cast; rfl
      rw [hq_r, hP_r, hIcc_shift _ k, hIcc_shift _ k, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _; ring
    have habs_eq :
        |(q : ℝ) * cfReal b - (P_q : ℝ)| =
          |(-1 : ℝ) ^ v *
            ∑ i ∈ Finset.range (k + 1),
              (ostrowskiDigit b q (v + i) : ℝ) *
                ((cfDen b (v + i) : ℝ) * cfReal b - (cfNum b (v + i) : ℝ))| := by
      rw [hsum_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hprev_lt := (cfAbsErr_rec_and_bounds_ts hb (v - 1)).2.2.2.2
    have hv_idx : v - 1 + 1 = v := by omega
    rw [hv_idx] at hprev_lt
    have hDv_le : cfAbsErr b v ≤ cfAbsErr b (v - 1) := by
      have hrec := (cfAbsErr_rec_and_bounds_ts hb (v - 1)).1
      have h1 := (cfAbsErr_rec_and_bounds_ts hb v).2.2.1
      have h2 := (cfAbsErr_rec_and_bounds_ts hb (v + 1)).2.2.1
      have hb_ge1 : (1 : ℝ) ≤ (b v : ℝ) := by exact_mod_cast hb v
      have hmul : cfAbsErr b v ≤ (b v : ℝ) * cfAbsErr b v :=
        le_mul_of_one_le_left (le_of_lt h1) hb_ge1
      have hv_idx2 : v - 1 + 2 = v + 1 := by omega
      rw [hv_idx, hv_idx2] at hrec
      linarith
    have habs_lt :
        |(-1 : ℝ) ^ v *
            ∑ i ∈ Finset.range (k + 1),
              (ostrowskiDigit b q (v + i) : ℝ) *
                ((cfDen b (v + i) : ℝ) * cfReal b - (cfNum b (v + i) : ℝ))| <
          cfAbsErr b (v - 1) :=
      abs_lt.mpr ⟨by linarith [hbd.1, hDv_le], hbd.2.1⟩
    rw [habs_eq]
    exact lt_trans habs_lt hprev_lt

/-- **Exponential Finite-Window Screening of the Ostrowski Green's-Kernel Expansion**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero `Bad(ℝ)` hypothesis),
every `β ∈ ℝ`, every `u, U, L : ℕ` with `1 ≤ L` and `u + 2 * L ≤ U`, and **every** interior
Ostrowski suffix integer `q ∈ ostrowskiSuffixFinset b (u + L) (U - L)`, the boundary terms from all
digits below `u` and above `U` are exponentially screened by `< 2 / 2^{L / 2}`:
`|(q β - R_word(ostrowskiDigit b q, β; u, U)) - ∑_{j ∈ [u+L, U-L]} ∑_{k ∈ [u, U]} c_j(q) d_k(β) K_b(j, k)| < 2 / 2^{L / 2}`. -/
theorem ostrowski_greens_kernel_window_screening {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) {u U L q : ℕ} (hL : 1 ≤ L) (huUL : u + 2 * L ≤ U)
    (hq_mem : q ∈ ostrowskiSuffixFinset b (u + L) (U - L)) :
    |((q : ℝ) * β - (inhomOstrowskiWordRound b (ostrowskiDigit b q) β u U : ℝ)) -
        ∑ j ∈ Finset.Icc (u + L) (U - L), ∑ k ∈ Finset.Icc u U,
          (ostrowskiDigit b q j : ℝ) * (inhomOstrowskiDigit b β k : ℝ) *
            ostrowskiGreensKernel b j k| <
      2 / (2 : ℝ) ^ (L / 2) := by
  have hv1 : 1 ≤ u + L := by omega
  have hvV : u + L ≤ U - L := by omega
  have huU : u ≤ U := by omega
  obtain ⟨hq_lt_inner, hlow_inner, hhigh_inner, _⟩ :=
    ostrowski_sum_Icc_eq_of_mem_suffix hb hvV hq_mem
  have hq_mem_outer : q ∈ ostrowskiSuffixFinset b u U := by
    simp only [ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range]
    refine ⟨lt_of_lt_of_le hq_lt_inner (cfDen_mono_ts hb (by omega)), ?_⟩
    intro m hm
    exact hlow_inner m (by omega)
  have hexact := ostrowski_greens_kernel_exact_identity hb β huU hq_mem_outer
  dsimp only at hexact
  -- Restrict outer `j ∈ Icc u U` sum to `j ∈ Icc (u + L) (U - L)`
  have hj_sub : Finset.Icc (u + L) (U - L) ⊆ Finset.Icc u U := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  have hP_eq :
      (∑ j ∈ Finset.Icc u U, ostrowskiDigit b q j * cfNum b j) =
        ∑ j ∈ Finset.Icc (u + L) (U - L), ostrowskiDigit b q j * cfNum b j := by
    symm
    apply Finset.sum_subset hj_sub
    intro j hj_u hj_not
    rw [Finset.mem_Icc] at hj_u hj_not
    by_cases hlt : j < u + L
    · rw [hlow_inner j hlt, zero_mul]
    · rw [hhigh_inner j (by omega), zero_mul]
  have hdouble_eq :
      (∑ j ∈ Finset.Icc u U, ∑ k ∈ Finset.Icc u U,
          (ostrowskiDigit b q j : ℝ) * (inhomOstrowskiDigit b β k : ℝ) *
            ostrowskiGreensKernel b j k) =
        ∑ j ∈ Finset.Icc (u + L) (U - L), ∑ k ∈ Finset.Icc u U,
          (ostrowskiDigit b q j : ℝ) * (inhomOstrowskiDigit b β k : ℝ) *
            ostrowskiGreensKernel b j k := by
    symm
    apply Finset.sum_subset hj_sub
    intro j hj_u hj_not
    rw [Finset.mem_Icc] at hj_u hj_not
    have hcj0 : ostrowskiDigit b q j = 0 := by
      by_cases hlt : j < u + L
      · exact hlow_inner j hlt
      · exact hhigh_inner j (by omega)
    simp [hcj0]
  rw [hexact, hP_eq, hdouble_eq]
  have hdiff_eq :
      ((inhomOstrowskiConv b β u : ℝ) *
          ((q : ℝ) * cfReal b -
            ((∑ j ∈ Finset.Icc (u + L) (U - L), ostrowskiDigit b q j * cfNum b j : ℕ) : ℝ)) +
        (-1 : ℝ) ^ (U + 1) * (q : ℝ) * inhomOstrowskiRem b β (U + 1) +
        ∑ j ∈ Finset.Icc (u + L) (U - L), ∑ k ∈ Finset.Icc u U,
          (ostrowskiDigit b q j : ℝ) * (inhomOstrowskiDigit b β k : ℝ) *
            ostrowskiGreensKernel b j k) -
        (∑ j ∈ Finset.Icc (u + L) (U - L), ∑ k ∈ Finset.Icc u U,
          (ostrowskiDigit b q j : ℝ) * (inhomOstrowskiDigit b β k : ℝ) *
            ostrowskiGreensKernel b j k) =
        (inhomOstrowskiConv b β u : ℝ) *
          ((q : ℝ) * cfReal b -
            ((∑ j ∈ Finset.Icc (u + L) (U - L), ostrowskiDigit b q j * cfNum b j : ℕ) : ℝ)) +
        (-1 : ℝ) ^ (U + 1) * (q : ℝ) * inhomOstrowskiRem b β (U + 1) := by ring
  rw [hdiff_eq]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (L / 2) := by positivity
  -- Bound Term 1 `< 1 / 2^{L / 2}`
  have herr_q := ostrowski_word_cfReal_err_lt hb hv1 hvV hq_mem
  dsimp only at herr_q
  have hqu_lt : (inhomOstrowskiConv b β u : ℝ) < (cfDen b u : ℝ) := by
    exact_mod_cast (inhomOstrowskiConv_ostrowskiDigit_eq hb β u).1
  have hQu_L_pos : (0 : ℝ) < (cfDen b (u + L) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (u + L)).1
  have hterm1_lt :
      |(inhomOstrowskiConv b β u : ℝ) *
          ((q : ℝ) * cfReal b -
            ((∑ j ∈ Finset.Icc (u + L) (U - L), ostrowskiDigit b q j * cfNum b j : ℕ) : ℝ))| <
        1 / (2 : ℝ) ^ (L / 2) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 :
        (inhomOstrowskiConv b β u : ℝ) *
            |(q : ℝ) * cfReal b -
              ((∑ j ∈ Finset.Icc (u + L) (U - L), ostrowskiDigit b q j * cfNum b j : ℕ) : ℝ)| <
          (cfDen b u : ℝ) / (cfDen b (u + L) : ℝ) := by
      calc (inhomOstrowskiConv b β u : ℝ) *
              |(q : ℝ) * cfReal b -
                ((∑ j ∈ Finset.Icc (u + L) (U - L), ostrowskiDigit b q j * cfNum b j : ℕ) : ℝ)|
          < (cfDen b u : ℝ) * (1 / (cfDen b (u + L) : ℝ)) :=
            mul_lt_mul'' hqu_lt herr_q (Nat.cast_nonneg _) (abs_nonneg _)
        _ = (cfDen b u : ℝ) / (cfDen b (u + L) : ℝ) := mul_one_div _ _
    have hQuL_ge : (2 : ℝ) ^ (L / 2) * (cfDen b u : ℝ) ≤ (cfDen b (u + L) : ℝ) := by
      have h2 := cfDen_double_step_two_pow_ts hb (L / 2) u
      have h3 : cfDen b (u + 2 * (L / 2)) ≤ cfDen b (u + L) := cfDen_mono_ts hb (by omega)
      exact_mod_cast le_trans h2 h3
    refine lt_of_lt_of_le h1 ?_
    rw [div_le_div_iff₀ hQu_L_pos hpow_pos]
    linarith
  -- Bound Term 2 `< 1 / 2^{L / 2}`
  have hz_bd := (inhomOstrowskiDigit_spec hb β).2.2.2.2 (U + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hz_bd
  have hQU1_pos : (0 : ℝ) < (cfDen b (U + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (U + 1)).1
  have hq_lt_r : (q : ℝ) < (cfDen b (U - L + 1) : ℝ) := by exact_mod_cast hq_lt_inner
  have hterm2_lt :
      |(-1 : ℝ) ^ (U + 1) * (q : ℝ) * inhomOstrowskiRem b β (U + 1)| <
        1 / (2 : ℝ) ^ (L / 2) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have hz_lt_inv : |inhomOstrowskiRem b β (U + 1)| < 1 / (cfDen b (U + 1) : ℝ) :=
      lt_of_le_of_lt hz_bd.1 hz_bd.2
    have h1 :
        (q : ℝ) * |inhomOstrowskiRem b β (U + 1)| <
          (cfDen b (U - L + 1) : ℝ) / (cfDen b (U + 1) : ℝ) := by
      calc (q : ℝ) * |inhomOstrowskiRem b β (U + 1)|
          < (cfDen b (U - L + 1) : ℝ) * (1 / (cfDen b (U + 1) : ℝ)) :=
            mul_lt_mul'' hq_lt_r hz_lt_inv (Nat.cast_nonneg _) (abs_nonneg _)
        _ = (cfDen b (U - L + 1) : ℝ) / (cfDen b (U + 1) : ℝ) := mul_one_div _ _
    have hQU1_ge : (2 : ℝ) ^ (L / 2) * (cfDen b (U - L + 1) : ℝ) ≤ (cfDen b (U + 1) : ℝ) := by
      have h2 := cfDen_double_step_two_pow_ts hb (L / 2) (U - L + 1)
      have h3 : cfDen b ((U - L + 1) + 2 * (L / 2)) ≤ cfDen b (U + 1) :=
        cfDen_mono_ts hb (by omega)
      exact_mod_cast le_trans h2 h3
    refine lt_of_lt_of_le h1 ?_
    rw [div_le_div_iff₀ hQU1_pos hpow_pos]
    linarith
  have htri := abs_add_le
    ((inhomOstrowskiConv b β u : ℝ) *
      ((q : ℝ) * cfReal b -
        ((∑ j ∈ Finset.Icc (u + L) (U - L), ostrowskiDigit b q j * cfNum b j : ℕ) : ℝ)))
    ((-1 : ℝ) ^ (U + 1) * (q : ℝ) * inhomOstrowskiRem b β (U + 1))
  have hsum_eq : 1 / (2 : ℝ) ^ (L / 2) + 1 / (2 : ℝ) ^ (L / 2) = 2 / (2 : ℝ) ^ (L / 2) := by ring
  linarith

/-- **Orthogonal-Support Ostrowski Suffix Phase-Cloud Collapse**:
whenever `inhomOstrowskiDigit b β` vanishes across `[u, U]` (`u + 2 L ≤ U`, `1 ≤ L`), **every**
Ostrowski suffix integer `q ∈ ostrowskiSuffixFinset b (u + L) (U - L)` (all `≥ Q_{U-L+1} / Q_{u+L}`
exponentially many words simultaneously!) collapses into the neighborhood
`‖(q : ℝ) * β‖ < 2 / 2^{L / 2}` of `0 ∈ ℝ / ℤ`. -/
theorem ostrowski_suffix_cloud_collapse_of_zero_window {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) {u U L : ℕ} (hL : 1 ≤ L) (huUL : u + 2 * L ≤ U)
    (hzero : ∀ k ∈ Finset.Icc u U, inhomOstrowskiDigit b β k = 0) :
    ∀ q ∈ ostrowskiSuffixFinset b (u + L) (U - L),
      nearestIntDist ((q : ℝ) * β) < 2 / (2 : ℝ) ^ (L / 2) := by
  intro q hq_mem
  have hscr := ostrowski_greens_kernel_window_screening hb β hL huUL hq_mem
  have hsum0 :
      (∑ j ∈ Finset.Icc (u + L) (U - L), ∑ k ∈ Finset.Icc u U,
          (ostrowskiDigit b q j : ℝ) * (inhomOstrowskiDigit b β k : ℝ) *
            ostrowskiGreensKernel b j k) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k hk
    rw [hzero k hk]
    simp
  rw [hsum0, sub_zero] at hscr
  exact lt_of_le_of_lt
    (nearestIntDist_le_abs_sub_int ((q : ℝ) * β)
      (inhomOstrowskiWordRound b (ostrowskiDigit b q) β u U))
    hscr

/-- **Closed-Form Metallic Continued-Fraction Green's Kernel (Toeplitz + Rank-1 Hankel Reflection)**:
for **every** constant partial-quotient sequence `b_n = c` (`c ≥ 1`, covering the golden ratio
`c = 1`, `√2` at `c = 2`, and every `√(a² + 1)` at `c = 2 a`), setting
`θ_c = cfReal (fun _ => c) = (√(c² + 4) - c) / 2`:
1. `θ_c = (Real.sqrt ((c : ℝ) ^ 2 + 4) - (c : ℝ)) / 2` and `∀ m, cfAbsErr (fun _ => c) m = θ_c ^ (m + 1)`,
2. **Exact Toeplitz + Hankel Formula**: for all `j, k : ℕ`,
   `ostrowskiGreensKernel (fun _ => c) j k = ((-1)^{max j k} θ_c^{max j k - min j k} + (-1)^{j + k} θ_c^{j + k + 2}) / √(c² + 4)`. -/
theorem metallic_ostrowski_greens_kernel_closed_form {c : ℕ} (hc : 1 ≤ c) :
    let b : ℕ → ℕ := fun _ => c
    let θ : ℝ := cfReal b
    θ = (Real.sqrt ((c : ℝ) ^ 2 + 4) - (c : ℝ)) / 2 ∧
      (∀ m : ℕ, cfAbsErr b m = θ ^ (m + 1)) ∧
      (∀ j k : ℕ,
        ostrowskiGreensKernel b j k =
          ((-1 : ℝ) ^ (max j k) * θ ^ (max j k - min j k) +
            (-1 : ℝ) ^ (j + k) * θ ^ (j + k + 2)) /
            Real.sqrt ((c : ℝ) ^ 2 + 4)) := by
  intro b θ
  have hb : ∀ n, 1 ≤ b n := fun _ => hc
  have hθ_bounds : 0 < θ ∧ θ < 1 := cfReal_pos_and_lt_one hb
  -- Quadratic equation `θ² + c θ = 1` from `cfReal_mobius` at `n = 0`
  have hquad : θ ^ 2 + (c : ℝ) * θ = 1 := by
    have hm := cfReal_mobius hb 0
    have hsh : cfShift b 1 = b := rfl
    rw [hsh] at hm
    change θ = (((1 : ℕ) : ℝ) + θ * ((0 : ℕ) : ℝ)) / (((c : ℕ) : ℝ) + θ * ((1 : ℕ) : ℝ)) at hm
    push_cast at hm
    simp only [mul_zero, add_zero, mul_one] at hm
    have hden_pos : 0 < (c : ℝ) + θ := by
      have : (0 : ℝ) < (c : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hc
      linarith [hθ_bounds.1]
    rw [eq_div_iff (ne_of_gt hden_pos)] at hm
    linarith [show θ * ((c : ℝ) + θ) = θ ^ 2 + (c : ℝ) * θ by ring]
  let Δ : ℝ := Real.sqrt ((c : ℝ) ^ 2 + 4)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have hθ_closed : θ = (Δ - (c : ℝ)) / 2 := by
    have h2θc_pos : 0 < 2 * θ + (c : ℝ) := by
      have : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      linarith [hθ_bounds.1]
    have hsq : (2 * θ + (c : ℝ)) ^ 2 = (c : ℝ) ^ 2 + 4 := by
      calc (2 * θ + (c : ℝ)) ^ 2 = (c : ℝ) ^ 2 + 4 * (θ ^ 2 + (c : ℝ) * θ) := by ring
        _ = (c : ℝ) ^ 2 + 4 := by rw [hquad]; ring
    have hsqrt_eq : Δ = 2 * θ + (c : ℝ) := by
      dsimp [Δ]; rw [← hsq, Real.sqrt_sq (le_of_lt h2θc_pos)]
    linarith
  have hθΔ : θ * Δ = 1 + θ ^ 2 := by
    have hΔ_eq : Δ = 2 * θ + (c : ℝ) := by linarith [hθ_closed]
    rw [hΔ_eq]
    calc θ * (2 * θ + (c : ℝ)) = θ ^ 2 + (θ ^ 2 + (c : ℝ) * θ) := by ring
      _ = 1 + θ ^ 2 := by rw [hquad]; ring
  -- Geometric decay `cfAbsErr b m = θ ^ (m + 1)` by 2-step induction
  have herr_pow : ∀ m : ℕ, cfAbsErr b m = θ ^ (m + 1) := by
    have hpair : ∀ m : ℕ, cfAbsErr b m = θ ^ (m + 1) ∧ cfAbsErr b (m + 1) = θ ^ (m + 2) := by
      intro m
      induction m with
      | zero =>
          have h0 : cfAbsErr b 0 = θ := by
            dsimp [cfAbsErr, cfSignedErr, cfDen, cfNum, θ]; ring
          have hdet0 := cfDen_cfAbsErr_fundamental_det b 0
          have hQ0 : cfDen b 0 = 1 := rfl
          have hQ1 : cfDen b 1 = c := rfl
          rw [hQ0, hQ1, h0] at hdet0
          push_cast at hdet0
          refine ⟨by rw [h0]; ring, ?_⟩
          simp only [zero_add]
          linarith [hquad, hdet0]
      | succ k ih =>
          refine ⟨ih.2, ?_⟩
          have hrec := (cfAbsErr_rec_and_bounds_ts hb k).1
          change cfAbsErr b k = (c : ℝ) * cfAbsErr b (k + 1) + cfAbsErr b (k + 2) at hrec
          rw [ih.1, ih.2] at hrec
          have hstep_alg : θ ^ (k + 1) - (c : ℝ) * θ ^ (k + 2) = θ ^ (k + 1 + 2) := by
            calc θ ^ (k + 1) - (c : ℝ) * θ ^ (k + 2)
                = θ ^ (k + 1) * (1 - (c : ℝ) * θ) := by ring
              _ = θ ^ (k + 1) * θ ^ 2 := by
                  have : 1 - (c : ℝ) * θ = θ ^ 2 := by linarith [hquad]
                  rw [this]
              _ = θ ^ (k + 1 + 2) := by ring
          linarith
    exact fun m => (hpair m).1
  -- Division-free Binet identity: `(cfDen b m : ℝ) * Δ * θ ^ (m + 1) = 1 - (-1) ^ (m + 1) * θ ^ (2 * m + 2)`
  have hbinet :
      ∀ m : ℕ,
        (cfDen b m : ℝ) * Δ * θ ^ (m + 1) = 1 - (-1 : ℝ) ^ (m + 1) * θ ^ (2 * m + 2) := by
    have hpair_Q :
        ∀ m : ℕ,
          (cfDen b m : ℝ) * Δ * θ ^ (m + 1) = 1 - (-1 : ℝ) ^ (m + 1) * θ ^ (2 * m + 2) ∧
            (cfDen b (m + 1) : ℝ) * Δ * θ ^ (m + 2) =
              1 - (-1 : ℝ) ^ (m + 2) * θ ^ (2 * m + 4) := by
      intro m
      induction m with
      | zero =>
          have hQ0 : cfDen b 0 = 1 := rfl
          have hQ1 : cfDen b 1 = c := rfl
          refine ⟨?_, ?_⟩
          · rw [hQ0]; push_cast
            calc 1 * Δ * θ ^ 1 = θ * Δ := by ring
              _ = 1 + θ ^ 2 := hθΔ
              _ = 1 - (-1 : ℝ) ^ 1 * θ ^ 2 := by ring
          · rw [hQ1]; push_cast
            have hcθ : (c : ℝ) * θ = 1 - θ ^ 2 := by linarith [hquad]
            calc (c : ℝ) * Δ * θ ^ 2 = ((c : ℝ) * θ) * (θ * Δ) := by ring
              _ = (1 - θ ^ 2) * (1 + θ ^ 2) := by rw [hcθ, hθΔ]
              _ = 1 - (-1 : ℝ) ^ 2 * θ ^ 4 := by ring
      | succ k ih =>
          refine ⟨ih.2, ?_⟩
          have hrec_Q : (cfDen b (k + 1 + 1) : ℝ) =
              (c : ℝ) * (cfDen b (k + 1) : ℝ) + (cfDen b k : ℝ) := by
            have : cfDen b (k + 2) = c * cfDen b (k + 1) + cfDen b k := rfl
            exact_mod_cast this
          rw [hrec_Q]
          have hcθ : 1 - (c : ℝ) * θ = θ ^ 2 := by linarith [hquad]
          calc ((c : ℝ) * (cfDen b (k + 1) : ℝ) + (cfDen b k : ℝ)) * Δ * θ ^ (k + 1 + 2)
              = (c : ℝ) * θ * ((cfDen b (k + 1) : ℝ) * Δ * θ ^ (k + 2)) +
                  θ ^ 2 * ((cfDen b k : ℝ) * Δ * θ ^ (k + 1)) := by ring
            _ = (c : ℝ) * θ * (1 - (-1 : ℝ) ^ (k + 2) * θ ^ (2 * k + 4)) +
                  θ ^ 2 * (1 - (-1 : ℝ) ^ (k + 1) * θ ^ (2 * k + 2)) := by rw [ih.1, ih.2]
            _ = ((c : ℝ) * θ + θ ^ 2) -
                  (-1 : ℝ) ^ (k + 1) * θ ^ (2 * k + 4) * (1 - (c : ℝ) * θ) := by
                rw [show (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ (k + 1) * -1 by rw [pow_succ]]
                ring
            _ = 1 - (-1 : ℝ) ^ (k + 1 + 2) * θ ^ (2 * (k + 1) + 4) := by
                rw [show (c : ℝ) * θ + θ ^ 2 = 1 by linarith [hquad], hcθ]
                rw [show (-1 : ℝ) ^ (k + 1 + 2) = ((-1 : ℝ) ^ (k + 1) * -1) * -1 by
                  rw [pow_succ, pow_succ]]
                ring
    exact fun m => (hpair_Q m).1
  refine ⟨hθ_closed, herr_pow, fun j k => ?_⟩
  let a : ℕ := min j k
  let M : ℕ := max j k
  have haM : a + (M - a) = M := by dsimp [a, M]; omega
  have hsum_jk : a + M = j + k := by dsimp [a, M]; omega
  have h2a_diff : 2 * a + (M - a) + 2 = j + k + 2 := by omega
  have hsign_eq :
      (-1 : ℝ) ^ M * (-1 : ℝ) ^ (a + 1) = -((-1 : ℝ) ^ (j + k)) := by
    rw [← pow_add, show M + (a + 1) = (j + k) + 1 by omega, pow_succ]
    ring
  dsimp [ostrowskiGreensKernel]
  change (-1 : ℝ) ^ M * (cfDen b a : ℝ) * cfAbsErr b M =
    ((-1 : ℝ) ^ M * θ ^ (M - a) + (-1 : ℝ) ^ (j + k) * θ ^ (j + k + 2)) / Δ
  rw [eq_div_iff (ne_of_gt hΔ_pos), herr_pow M]
  have hM1 : M + 1 = (a + 1) + (M - a) := by omega
  rw [hM1, pow_add θ (a + 1) (M - a)]
  calc (-1 : ℝ) ^ M * (cfDen b a : ℝ) * (θ ^ (a + 1) * θ ^ (M - a)) * Δ
      = (-1 : ℝ) ^ M * ((cfDen b a : ℝ) * Δ * θ ^ (a + 1)) * θ ^ (M - a) := by ring
    _ = (-1 : ℝ) ^ M * (1 - (-1 : ℝ) ^ (a + 1) * θ ^ (2 * a + 2)) * θ ^ (M - a) := by
        rw [hbinet a]
    _ = (-1 : ℝ) ^ M * θ ^ (M - a) -
          ((-1 : ℝ) ^ M * (-1 : ℝ) ^ (a + 1)) * (θ ^ (2 * a + 2) * θ ^ (M - a)) := by ring
    _ = (-1 : ℝ) ^ M * θ ^ (M - a) +
          (-1 : ℝ) ^ (j + k) * θ ^ (2 * a + (M - a) + 2) := by
        rw [hsign_eq, ← pow_add, show 2 * a + 2 + (M - a) = 2 * a + (M - a) + 2 by omega]
        ring
    _ = (-1 : ℝ) ^ M * θ ^ (M - a) + (-1 : ℝ) ^ (j + k) * θ ^ (j + k + 2) := by
        rw [h2a_diff]

/-- **Base-`(1 + √2)` Toeplitz Convolution Formula for `(√2, √3)`**:
for every `u, U, L : ℕ` with `1 ≤ u`, `1 ≤ L`, and `u + 2 L ≤ U`, and every base-`√2` Ostrowski
suffix integer `q ∈ ostrowskiSuffixFinset (gaussPQ (Int.fract (Real.sqrt 2))) (u + L) (U - L)`,
the phase `(q : ℝ) * √3` modulo `ℤ` equals the pure translation-invariant Toeplitz convolution
`(1 / (2 √2)) ∑_{j ∈ [u+L, U-L]} ∑_{k ∈ [u, U]} (-1)^{max j k} c_j(q) d_k(√3) (√2 - 1)^{max j k - min j k}`
up to explicit exponential error `< 2 / 2^{L / 2} + (√2 - 1)^{2 u}`! -/
theorem sqrt2_sqrt3_ostrowski_toeplitz_convolution_approx
    {u U L q : ℕ} (hu : 1 ≤ u) (hL : 1 ≤ L) (huUL : u + 2 * L ≤ U)
    (hq_mem : q ∈ ostrowskiSuffixFinset (gaussPQ (Int.fract (Real.sqrt 2))) (u + L) (U - L)) :
    let b₂ : ℕ → ℕ := gaussPQ (Int.fract (Real.sqrt 2))
    |((q : ℝ) * Real.sqrt 3 -
          (inhomOstrowskiWordRound b₂ (ostrowskiDigit b₂ q) (Real.sqrt 3) u U : ℝ)) -
        (1 / (2 * Real.sqrt 2)) *
          ∑ j ∈ Finset.Icc (u + L) (U - L), ∑ k ∈ Finset.Icc u U,
            (-1 : ℝ) ^ (max j k) * (ostrowskiDigit b₂ q j : ℝ) *
              (inhomOstrowskiDigit b₂ (Real.sqrt 3) k : ℝ) *
              (Real.sqrt 2 - 1) ^ (max j k - min j k)| <
      2 / (2 : ℝ) ^ (L / 2) + (Real.sqrt 2 - 1) ^ (2 * u) := by
  intro b₂
  have hb₂_eq : b₂ = fun _ => 2 := by
    funext n
    have h1 := gaussPQ_fract_sqrt_sq_add_one (a := 1) le_rfl n
    norm_num at h1
    exact h1
  have hb₂ : ∀ n, 1 ≤ b₂ n := fun n => by rw [hb₂_eq]; norm_num
  have hscr := ostrowski_greens_kernel_window_screening hb₂ (Real.sqrt 3) hL huUL hq_mem
  obtain ⟨hθ_eq, _, hkern⟩ := metallic_ostrowski_greens_kernel_closed_form (c := 2) (by norm_num)
  have hsqrt8 : Real.sqrt (((2 : ℕ) : ℝ) ^ 2 + 4) = 2 * Real.sqrt 2 := by
    have h1 : (((2 : ℕ) : ℝ) ^ 2 + 4 : ℝ) = (2 : ℝ) ^ 2 * 2 := by norm_num
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hθ_val : cfReal (fun _ => 2) = Real.sqrt 2 - 1 := by
    rw [hθ_eq, hsqrt8]; push_cast; ring
  let θ : ℝ := Real.sqrt 2 - 1
  have hsq2_bounds : (14 : ℝ) / 10 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
    constructor
    · rw [lt_iff_not_ge]
      intro hle
      have hsq : Real.sqrt 2 ^ 2 ≤ ((14 : ℝ) / 10) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg 2) hle 2
      rw [Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq
    · rw [lt_iff_not_ge]
      intro hge
      have hsq : ((3 : ℝ) / 2) ^ 2 ≤ Real.sqrt 2 ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hge 2
      rw [Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith [hsq2_bounds.1]
  have hθ_lt_half : θ < 1 / 2 := by dsimp [θ]; linarith [hsq2_bounds.2]
  have h1_sub_θ : 1 - θ = 2 - Real.sqrt 2 := by dsimp [θ]; ring
  have h1_sub_θ_gt : (1 : ℝ) / 2 < 1 - θ := by linarith
  -- Bound the rank-1 Hankel reflection sum `< (√2 - 1)^{2 u}`
  let S_full : ℝ :=
    ∑ j ∈ Finset.Icc (u + L) (U - L), ∑ k ∈ Finset.Icc u U,
      (ostrowskiDigit b₂ q j : ℝ) * (inhomOstrowskiDigit b₂ (Real.sqrt 3) k : ℝ) *
        ostrowskiGreensKernel b₂ j k
  let S_toep : ℝ :=
    (1 / (2 * Real.sqrt 2)) *
      ∑ j ∈ Finset.Icc (u + L) (U - L), ∑ k ∈ Finset.Icc u U,
        (-1 : ℝ) ^ (max j k) * (ostrowskiDigit b₂ q j : ℝ) *
          (inhomOstrowskiDigit b₂ (Real.sqrt 3) k : ℝ) * θ ^ (max j k - min j k)
  let S_hank : ℝ :=
    (1 / (2 * Real.sqrt 2)) *
      ∑ j ∈ Finset.Icc (u + L) (U - L), ∑ k ∈ Finset.Icc u U,
        (-1 : ℝ) ^ (j + k) * (ostrowskiDigit b₂ q j : ℝ) *
          (inhomOstrowskiDigit b₂ (Real.sqrt 3) k : ℝ) * θ ^ (j + k + 2)
  have hsplit : S_full = S_toep + S_hank := by
    dsimp [S_full, S_toep, S_hank]
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hk_eq : ostrowskiGreensKernel b₂ j k =
        ((-1 : ℝ) ^ (max j k) * θ ^ (max j k - min j k) +
          (-1 : ℝ) ^ (j + k) * θ ^ (j + k + 2)) / (2 * Real.sqrt 2) := by
      rw [hb₂_eq, hkern j k, hθ_val, hsqrt8]
    rw [hk_eq]
    ring
  -- Bound `|S_hank| ≤ θ^{2 u}` using `c_j ≤ 2`, `d_k ≤ 2`, and finite geometric series `∑_{r < M} θ^r < 1 / (1 - θ) < 2`
  have hgeom_lt : ∀ (s W : ℕ), s ≤ W → (∑ j ∈ Finset.Icc s W, θ ^ j) < 2 * θ ^ s := by
    have hfin_all : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), θ ^ i) * (1 - θ) = 1 - θ ^ (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ r ih =>
          rw [Finset.sum_range_succ, add_mul, ih]
          ring
    have hmap_all :
        ∀ (s n : ℕ),
          (∑ j ∈ Finset.Icc s (s + n), θ ^ j) =
            θ ^ s * ∑ i ∈ Finset.range (n + 1), θ ^ i := by
      intro s n
      induction n with
      | zero => simp
      | succ r ih =>
          have hidx : s + (r + 1) = (s + r) + 1 := by omega
          rw [hidx, sum_Icc_succ_right_ts _ (Nat.le_add_right s r), ih,
            Finset.sum_range_succ (n := r + 1), mul_add, ← pow_add, hidx]
    intro s W hsW
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hsW
    have hmap := hmap_all s m
    have hfin := hfin_all m
    have hsum_lt2 : (∑ i ∈ Finset.range (m + 1), θ ^ i) < 2 := by
      have hpos_m : 0 < θ ^ (m + 1) := pow_pos hθ_pos _
      have h1 : (∑ i ∈ Finset.range (m + 1), θ ^ i) * (1 / 2) <
          (∑ i ∈ Finset.range (m + 1), θ ^ i) * (1 - θ) := by
        apply mul_lt_mul_of_pos_left h1_sub_θ_gt
        apply Finset.sum_pos (fun i _ => pow_pos hθ_pos i)
        exact ⟨0, Finset.mem_range.mpr (by omega)⟩
      linarith
    rw [hmap]
    calc θ ^ s * (∑ i ∈ Finset.range (m + 1), θ ^ i)
        < θ ^ s * 2 := mul_lt_mul_of_pos_left hsum_lt2 (pow_pos hθ_pos s)
      _ = 2 * θ ^ s := mul_comm _ _
  obtain ⟨_, _, _, hcj_le, _⟩ := ostrowskiDigit_spec hb₂ q
  obtain ⟨hd0_lt, hdk_le, _, _, _⟩ := inhomOstrowskiDigit_spec hb₂ (Real.sqrt 3)
  have hb₂_val : ∀ n, b₂ n = 2 := fun n => congrFun hb₂_eq n
  have hc_le2 : ∀ j ∈ Finset.Icc (u + L) (U - L), (ostrowskiDigit b₂ q j : ℝ) ≤ 2 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have h1 := hcj_le j (by omega)
    rw [hb₂_val j] at h1
    exact_mod_cast h1
  have hd_le2 : ∀ k ∈ Finset.Icc u U, (inhomOstrowskiDigit b₂ (Real.sqrt 3) k : ℝ) ≤ 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 := hdk_le k (by omega)
    rw [hb₂_val k] at h1
    exact_mod_cast h1
  have hShank_le : |S_hank| ≤ θ ^ (2 * u) := by
    dsimp [S_hank]
    have h2sq2_pos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
    rw [abs_mul, abs_of_pos (div_pos one_pos h2sq2_pos)]
    have hsum_abs :
        |∑ j ∈ Finset.Icc (u + L) (U - L), ∑ k ∈ Finset.Icc u U,
            (-1 : ℝ) ^ (j + k) * (ostrowskiDigit b₂ q j : ℝ) *
              (inhomOstrowskiDigit b₂ (Real.sqrt 3) k : ℝ) * θ ^ (j + k + 2)| ≤
          4 * θ ^ 2 * (∑ j ∈ Finset.Icc (u + L) (U - L), θ ^ j) *
            (∑ k ∈ Finset.Icc u U, θ ^ k) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have houter :
          (∑ j ∈ Finset.Icc (u + L) (U - L),
              |∑ k ∈ Finset.Icc u U,
                (-1 : ℝ) ^ (j + k) * (ostrowskiDigit b₂ q j : ℝ) *
                  (inhomOstrowskiDigit b₂ (Real.sqrt 3) k : ℝ) * θ ^ (j + k + 2)|) ≤
            ∑ j ∈ Finset.Icc (u + L) (U - L),
              (2 * θ ^ (j + 1)) * (2 * θ * ∑ k ∈ Finset.Icc u U, θ ^ k) := by
        apply Finset.sum_le_sum
        intro j hj
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have hinner :
            (∑ k ∈ Finset.Icc u U,
                |(-1 : ℝ) ^ (j + k) * (ostrowskiDigit b₂ q j : ℝ) *
                  (inhomOstrowskiDigit b₂ (Real.sqrt 3) k : ℝ) * θ ^ (j + k + 2)|) ≤
              ∑ k ∈ Finset.Icc u U, (2 * θ ^ (j + 1)) * (2 * θ * θ ^ k) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_pos (pow_pos hθ_pos _)]
          have hpow_split : θ ^ (j + k + 2) = θ ^ (j + 1) * (θ * θ ^ k) := by ring
          rw [hpow_split]
          have hcj := hc_le2 j hj
          have hdk := hd_le2 k hk
          have hθj := le_of_lt (pow_pos hθ_pos (j + 1))
          have hθk := le_of_lt (mul_pos hθ_pos (pow_pos hθ_pos k))
          calc (ostrowskiDigit b₂ q j : ℝ) * (inhomOstrowskiDigit b₂ (Real.sqrt 3) k : ℝ) *
                  (θ ^ (j + 1) * (θ * θ ^ k))
              = ((ostrowskiDigit b₂ q j : ℝ) * θ ^ (j + 1)) *
                  ((inhomOstrowskiDigit b₂ (Real.sqrt 3) k : ℝ) * (θ * θ ^ k)) := by ring
            _ ≤ (2 * θ ^ (j + 1)) * (2 * (θ * θ ^ k)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hcj hθj)
                  (mul_le_mul_of_nonneg_right hdk hθk)
                  (mul_nonneg (Nat.cast_nonneg _) hθk) (mul_nonneg (by norm_num) hθj)
            _ = (2 * θ ^ (j + 1)) * (2 * θ * θ ^ k) := by ring
        refine le_trans hinner ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      refine le_trans houter ?_
      rw [← Finset.sum_mul]
      have hj_rw :
          (∑ j ∈ Finset.Icc (u + L) (U - L), 2 * θ ^ (j + 1)) =
            2 * θ * ∑ j ∈ Finset.Icc (u + L) (U - L), θ ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _; ring
      rw [hj_rw]
      apply le_of_eq; ring
    have hj_lt := hgeom_lt (u + L) (U - L) (by omega)
    have hk_lt := hgeom_lt u U (by omega)
    have hj_nn : 0 ≤ ∑ j ∈ Finset.Icc (u + L) (U - L), θ ^ j :=
      Finset.sum_nonneg (fun j _ => le_of_lt (pow_pos hθ_pos j))
    have hk_nn : 0 ≤ ∑ k ∈ Finset.Icc u U, θ ^ k :=
      Finset.sum_nonneg (fun k _ => le_of_lt (pow_pos hθ_pos k))
    have hprod_lt :
        (∑ j ∈ Finset.Icc (u + L) (U - L), θ ^ j) * (∑ k ∈ Finset.Icc u U, θ ^ k) <
          4 * θ ^ (2 * u + L) := by
      calc (∑ j ∈ Finset.Icc (u + L) (U - L), θ ^ j) * (∑ k ∈ Finset.Icc u U, θ ^ k)
          < (2 * θ ^ (u + L)) * (2 * θ ^ u) :=
            mul_lt_mul'' hj_lt hk_lt hj_nn hk_nn
        _ = 4 * θ ^ (2 * u + L) := by
            rw [show 2 * u + L = (u + L) + u by omega, pow_add]; ring
    have hθL_le : θ ^ L ≤ 1 / 2 := by
      calc θ ^ L ≤ θ ^ 1 := pow_le_pow_of_le_one (le_of_lt hθ_pos) (by linarith : θ ≤ 1) hL
        _ = θ := pow_one θ
        _ ≤ 1 / 2 := le_of_lt hθ_lt_half
    have h16θ2_le : 16 * θ ^ 2 * (1 / 2) ≤ 2 * Real.sqrt 2 := by
      dsimp [θ]
      -- `8 (√2 - 1)² = 8 (3 - 2 √2) = 24 - 16 √2 < 2 √2` since `24 < 18 √2` (`4 / 3 < 1.4 < √2`)!
      have hsq_exp : (Real.sqrt 2 - 1) ^ 2 = 3 - 2 * Real.sqrt 2 := by
        calc (Real.sqrt 2 - 1) ^ 2 = Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1 := by ring
          _ = 3 - 2 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
      rw [hsq_exp]
      linarith [hsq2_bounds.1]
    have hbound1 :
        4 * θ ^ 2 * (∑ j ∈ Finset.Icc (u + L) (U - L), θ ^ j) * (∑ k ∈ Finset.Icc u U, θ ^ k) ≤
          (2 * Real.sqrt 2) * θ ^ (2 * u) := by
      calc 4 * θ ^ 2 * (∑ j ∈ Finset.Icc (u + L) (U - L), θ ^ j) *
              (∑ k ∈ Finset.Icc u U, θ ^ k)
          = 4 * θ ^ 2 *
              ((∑ j ∈ Finset.Icc (u + L) (U - L), θ ^ j) * (∑ k ∈ Finset.Icc u U, θ ^ k)) := by ring
        _ ≤ 4 * θ ^ 2 * (4 * θ ^ (2 * u + L)) :=
            mul_le_mul_of_nonneg_left (le_of_lt hprod_lt) (by positivity)
        _ = (16 * θ ^ 2 * θ ^ L) * θ ^ (2 * u) := by
            rw [pow_add θ (2 * u) L]; ring
        _ ≤ (16 * θ ^ 2 * (1 / 2)) * θ ^ (2 * u) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hθL_le (by positivity))
              (le_of_lt (pow_pos hθ_pos (2 * u)))
        _ ≤ (2 * Real.sqrt 2) * θ ^ (2 * u) :=
            mul_le_mul_of_nonneg_right h16θ2_le (le_of_lt (pow_pos hθ_pos (2 * u)))
    calc 1 / (2 * Real.sqrt 2) *
            |∑ j ∈ Finset.Icc (u + L) (U - L), ∑ k ∈ Finset.Icc u U,
              (-1 : ℝ) ^ (j + k) * (ostrowskiDigit b₂ q j : ℝ) *
                (inhomOstrowskiDigit b₂ (Real.sqrt 3) k : ℝ) * θ ^ (j + k + 2)|
        ≤ 1 / (2 * Real.sqrt 2) * ((2 * Real.sqrt 2) * θ ^ (2 * u)) :=
          mul_le_mul_of_nonneg_left (le_trans hsum_abs hbound1)
            (le_of_lt (div_pos one_pos h2sq2_pos))
      _ = ((2 * Real.sqrt 2) / (2 * Real.sqrt 2)) * θ ^ (2 * u) := by ring
      _ = θ ^ (2 * u) := by rw [div_self (ne_of_gt h2sq2_pos), one_mul]
  -- Combine `hscr` (`|(X - S_full)| < 2 / 2^{L / 2}`) and `|S_hank| ≤ θ^{2 u}` via `X - S_toep = (X - S_full) + S_hank`
  let X : ℝ := (q : ℝ) * Real.sqrt 3 -
    (inhomOstrowskiWordRound b₂ (ostrowskiDigit b₂ q) (Real.sqrt 3) u U : ℝ)
  change |X - S_full| < 2 / (2 : ℝ) ^ (L / 2) at hscr
  change |X - S_toep| < 2 / (2 : ℝ) ^ (L / 2) + θ ^ (2 * u)
  have hid_x : X - S_toep = (X - S_full) + S_hank := by rw [hsplit]; ring
  rw [hid_x]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

/-! ## Section 4: Two-Sided Scale-`N` Window Converse & Quantitative Multiplicative Pigeonhole (`p · β`) Infinite Zero-Run Forcing -/

/-- **Two-Sided Scale-`N` Convergent Window Converse**:
on bounded partial quotients `1 ≤ b_n ≤ B`, whenever a 2D Gauss-convergent window at scale
`N ≥ L + 1` (`L ≥ 1`) satisfies
`max(‖(Q_N : ℝ) * β‖, ‖(Q_{N+1} : ℝ) * β‖) ≤ 1 / (4 (B + 1)^{L + 1})`,
either `+β` or `-β` exhibits a **symmetric two-sided consecutive zero run `[N - L, N + L)`
centered right at index `N`** (`∀ m, N - L ≤ m → m < N + L → inhomOstrowskiDigit b (±β) m = 0`). -/
theorem twoSided_zero_run_of_small_convergent_window {b : ℕ → ℕ} {B : ℕ}
    (hb : ∀ n, 1 ≤ b n) (hB : ∀ n, b n ≤ B)
    (β : ℝ) {L N : ℕ} (hL : 1 ≤ L) (hN : L + 1 ≤ N)
    (hwin : max (nearestIntDist ((cfDen b N : ℝ) * β))
      (nearestIntDist ((cfDen b (N + 1) : ℝ) * β)) ≤
        1 / (4 * ((B : ℝ) + 1) ^ (L + 1))) :
    (∀ m, N - L ≤ m → m < N + L → inhomOstrowskiDigit b β m = 0) ∨
      (∀ m, N - L ≤ m → m < N + L → inhomOstrowskiDigit b (-β) m = 0) := by
  let R₀ : ℤ := round ((cfDen b N : ℝ) * β)
  let R₁ : ℤ := round ((cfDen b (N + 1) : ℝ) * β)
  let e₀ : ℝ := (cfDen b N : ℝ) * β - (R₀ : ℝ)
  let e₁ : ℝ := (cfDen b (N + 1) : ℝ) * β - (R₁ : ℝ)
  let M_N : ℤ := (-1 : ℤ) ^ N *
    ((cfDen b N : ℤ) * R₁ - (cfDen b (N + 1) : ℤ) * R₀)
  let K_N : ℤ := (-1 : ℤ) ^ N *
    ((cfNum b N : ℤ) * R₁ - (cfNum b (N + 1) : ℤ) * R₀)
  obtain ⟨hM_eq, herr_eq, _⟩ := gauss_convergent_inverse_inhomogeneous_identity hb N R₀ R₁ β
  change (M_N : ℝ) = (-1 : ℝ) ^ N *
    ((cfDen b (N + 1) : ℝ) * e₀ - (cfDen b N : ℝ) * e₁) at hM_eq
  change ((M_N : ℝ) * cfReal b - β) - (K_N : ℝ) =
    -(cfAbsErr b (N + 1) * e₀ + cfAbsErr b N * e₁) at herr_eq
  let δ : ℝ := 1 / (4 * ((B : ℝ) + 1) ^ (L + 1))
  have hB1_pow_pos : (0 : ℝ) < ((B : ℝ) + 1) ^ (L + 1) := by positivity
  have hδ_pos : 0 < δ := div_pos one_pos (mul_pos (by norm_num) hB1_pow_pos)
  have he₀_le : |e₀| ≤ δ := le_trans (le_max_left _ _) hwin
  have he₁_le : |e₁| ≤ δ := le_trans (le_max_right _ _) hwin
  -- Bound `M_N.natAbs < cfDen b (N - L)`
  have hQNL_pos : (0 : ℝ) < (cfDen b (N - L) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (N - L)).1
  have hQN1_le : (cfDen b (N + 1) : ℝ) ≤ ((B : ℝ) + 1) ^ (L + 1) * (cfDen b (N - L) : ℝ) := by
    have hidx : N + 1 = (N - L) + (L + 1) := by omega
    rw [hidx]
    exact_mod_cast cfDen_bounded_ratio_pow_ts hb hB (L + 1) (N - L)
  have hQN_le : (cfDen b N : ℝ) ≤ (cfDen b (N + 1) : ℝ) := by
    exact_mod_cast (cfDen_le_and_lt_succ_ts hb).1 N
  have hM_abs_lt : M_N.natAbs < cfDen b (N - L) := by
    have habs_M : (M_N.natAbs : ℝ) = |(M_N : ℝ)| := by
      rcases Int.natAbs_eq M_N with h | h
      · conv_rhs => rw [h]; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      · conv_rhs => rw [h]; rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 : |(M_N : ℝ)| ≤ ((cfDen b (N + 1) : ℝ) + (cfDen b N : ℝ)) * δ := by
      rw [hM_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [sub_eq_add_neg]
      have htri := abs_add_le ((cfDen b (N + 1) : ℝ) * e₀) (-((cfDen b N : ℝ) * e₁))
      rw [abs_neg, abs_mul ((cfDen b (N + 1) : ℝ)), abs_mul ((cfDen b N : ℝ)),
        abs_of_nonneg (a := (cfDen b (N + 1) : ℝ)) (Nat.cast_nonneg _),
        abs_of_nonneg (a := (cfDen b N : ℝ)) (Nat.cast_nonneg _)] at htri
      have ha : (cfDen b (N + 1) : ℝ) * |e₀| ≤ (cfDen b (N + 1) : ℝ) * δ :=
        mul_le_mul_of_nonneg_left he₀_le (Nat.cast_nonneg _)
      have hb' : (cfDen b N : ℝ) * |e₁| ≤ (cfDen b N : ℝ) * δ :=
        mul_le_mul_of_nonneg_left he₁_le (Nat.cast_nonneg _)
      linarith
    have h2 : ((cfDen b (N + 1) : ℝ) + (cfDen b N : ℝ)) * δ ≤
        (1 / 2) * (cfDen b (N - L) : ℝ) := by
      have hsum : (cfDen b (N + 1) : ℝ) + (cfDen b N : ℝ) ≤
          2 * ((B : ℝ) + 1) ^ (L + 1) * (cfDen b (N - L) : ℝ) := by linarith
      calc ((cfDen b (N + 1) : ℝ) + (cfDen b N : ℝ)) * δ
          ≤ (2 * ((B : ℝ) + 1) ^ (L + 1) * (cfDen b (N - L) : ℝ)) * δ :=
            mul_le_mul_of_nonneg_right hsum (le_of_lt hδ_pos)
        _ = (1 / 2) * (cfDen b (N - L) : ℝ) := by
            dsimp [δ]
            have hne_pow : ((B : ℝ) + 1) ^ (L + 1) ≠ 0 := ne_of_gt hB1_pow_pos
            field_simp [hne_pow]; norm_num
    have hlt_r : (M_N.natAbs : ℝ) < (cfDen b (N - L) : ℝ) := by
      rw [habs_M]; linarith
    exact_mod_cast hlt_r
  -- Bound `‖(M_N : ℝ) * cfReal b - β‖ < cfAbsErr b (N + L)`
  have hnd_lt : nearestIntDist ((M_N : ℝ) * cfReal b - β) < cfAbsErr b (N + L) := by
    have hle := nearestIntDist_le_abs_sub_int ((M_N : ℝ) * cfReal b - β) K_N
    rw [herr_eq, abs_neg] at hle
    have htri := abs_add_le (cfAbsErr b (N + 1) * e₀) (cfAbsErr b N * e₁)
    have hDN_pos := (cfAbsErr_rec_and_bounds_ts hb N).2.2.1
    have hDN1_pos := (cfAbsErr_rec_and_bounds_ts hb (N + 1)).2.2.1
    rw [abs_mul, abs_mul, abs_of_pos hDN1_pos, abs_of_pos hDN_pos] at htri
    have hDN1_le : cfAbsErr b (N + 1) ≤ cfAbsErr b N := by
      have hrec := (cfAbsErr_rec_and_bounds_ts hb N).1
      have h2 := (cfAbsErr_rec_and_bounds_ts hb (N + 2)).2.2.1
      have hb1 : (1 : ℝ) ≤ (b (N + 1) : ℝ) := by exact_mod_cast hb (N + 1)
      have hmul : cfAbsErr b (N + 1) ≤ (b (N + 1) : ℝ) * cfAbsErr b (N + 1) :=
        le_mul_of_one_le_left (le_of_lt hDN1_pos) hb1
      linarith
    have hnd_le2 : nearestIntDist ((M_N : ℝ) * cfReal b - β) ≤ 2 * cfAbsErr b N * δ := by
      have ha : cfAbsErr b (N + 1) * |e₀| ≤ cfAbsErr b N * δ :=
        mul_le_mul hDN1_le he₀_le (abs_nonneg _) (le_of_lt hDN_pos)
      have hb' : cfAbsErr b N * |e₁| ≤ cfAbsErr b N * δ :=
        mul_le_mul_of_nonneg_left he₁_le (le_of_lt hDN_pos)
      linarith
    have hDN_lt := (cfAbsErr_rec_and_bounds_ts hb N).2.2.2.2
    have hDNL_gt := (cfAbsErr_rec_and_bounds_ts hb (N + L)).2.2.2.1
    have hQN1_pos : (0 : ℝ) < (cfDen b (N + 1) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (N + 1)).1
    have hQNL2_pos : (0 : ℝ) < (cfDen b (N + L + 2) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (N + L + 2)).1
    have hQNL2_le :
        (cfDen b (N + L + 2) : ℝ) ≤ ((B : ℝ) + 1) ^ (L + 1) * (cfDen b (N + 1) : ℝ) := by
      have hidx : N + L + 2 = (N + 1) + (L + 1) := by omega
      rw [hidx]
      exact_mod_cast cfDen_bounded_ratio_pow_ts hb hB (L + 1) (N + 1)
    have h2Dδ_lt : 2 * cfAbsErr b N * δ < 1 / (cfDen b (N + L + 2) : ℝ) := by
      have h1 : 2 * cfAbsErr b N * δ < 2 * (1 / (cfDen b (N + 1) : ℝ)) * δ :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hDN_lt two_pos) hδ_pos
      have h2 : 2 * (1 / (cfDen b (N + 1) : ℝ)) * δ ≤ 1 / (cfDen b (N + L + 2) : ℝ) := by
        have hrew : 2 * (1 / (cfDen b (N + 1) : ℝ)) * δ =
            1 / (2 * ((B : ℝ) + 1) ^ (L + 1) * (cfDen b (N + 1) : ℝ)) := by
          dsimp [δ]; field_simp [ne_of_gt hB1_pow_pos, ne_of_gt hQN1_pos]; ring
        rw [hrew]
        apply one_div_le_one_div_of_le hQNL2_pos
        linarith
      exact lt_of_lt_of_le h1 h2
    exact lt_trans (lt_of_le_of_lt hnd_le2 h2Dδ_lt) hDNL_gt
  let K : ℕ := N - L - 1
  have hK1 : K + 1 = N - L := by omega
  have hKL : K + 2 * L + 1 = N + L := by omega
  have hq_K : M_N.natAbs < cfDen b (K + 1) := by rwa [hK1]
  have h2L : 1 ≤ 2 * L := by omega
  rcases Int.natAbs_eq M_N with hpos | hneg
  · left
    have hnd_pos : nearestIntDist ((M_N.natAbs : ℝ) * cfReal b - β) < cfAbsErr b (K + 2 * L + 1) := by
      rw [hKL]
      have : (M_N : ℝ) = (M_N.natAbs : ℝ) := by conv_lhs => rw [hpos]; rw [Int.cast_natCast]
      rwa [← this]
    have hzero :=
      (inhomOstrowskiDigit_match_and_zero_run_of_approx hb β hq_K h2L hnd_pos).2
    intro m hm1 hm2
    exact hzero m (by omega) (by omega)
  · right
    have hnd_neg :
        nearestIntDist ((M_N.natAbs : ℝ) * cfReal b - (-β)) < cfAbsErr b (K + 2 * L + 1) := by
      rw [hKL]
      have heq_nd :
          nearestIntDist ((M_N.natAbs : ℝ) * cfReal b - (-β)) =
            nearestIntDist ((M_N : ℝ) * cfReal b - β) := by
        conv_rhs => rw [hneg]
        rw [Int.cast_neg, Int.cast_natCast]
        have hid : -(M_N.natAbs : ℝ) * cfReal b - β =
            -((M_N.natAbs : ℝ) * cfReal b - (-β)) := by ring
        rw [hid, nearestIntDist_neg]
      rwa [heq_nd]
    have hzero :=
      (inhomOstrowskiDigit_match_and_zero_run_of_approx hb (-β) hq_K h2L hnd_neg).2
    intro m hm1 hm2
    exact hzero m (by omega) (by omega)

/-- **2D Torus Dirichlet Simultaneous Approximation**:
for every `(v₁, v₂) ∈ ℝ²` and every resolution `K ≥ 1`, there exists an integer multiplier
`1 ≤ p ≤ K²` such that `max(‖p v₁‖, ‖p v₂‖) < 1 / K`. -/
theorem dirichlet_2d_torus_simultaneous_approx (v₁ v₂ : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ K ^ 2 ∧
      max (nearestIntDist ((p : ℝ) * v₁)) (nearestIntDist ((p : ℝ) * v₂)) < 1 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hK
  let binOf : ℝ → Fin K := fun x =>
    ⟨Nat.floor ((K : ℝ) * Int.fract x), by
      rw [Nat.floor_lt (mul_nonneg (le_of_lt hK_pos) (Int.fract_nonneg x))]
      calc (K : ℝ) * Int.fract x < (K : ℝ) * 1 :=
            mul_lt_mul_of_pos_left (Int.fract_lt_one x) hK_pos
        _ = (K : ℝ) := mul_one _⟩
  let g : Fin (K ^ 2 + 1) → Fin K × Fin K := fun j =>
    (binOf ((j.1 : ℝ) * v₁), binOf ((j.1 : ℝ) * v₂))
  have hcard : Fintype.card (Fin K × Fin K) < Fintype.card (Fin (K ^ 2 + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨i, j, hij, hge⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hneq_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  -- Order `a < c ≤ K^2` with `g ⟨a, _⟩ = g ⟨c, _⟩`
  have hex_ord :
      ∃ a c : ℕ, a < c ∧ c ≤ K ^ 2 ∧
        binOf ((a : ℝ) * v₁) = binOf ((c : ℝ) * v₁) ∧
        binOf ((a : ℝ) * v₂) = binOf ((c : ℝ) * v₂) := by
    rcases lt_or_gt_of_ne hneq_val with hlt | hgt
    · exact ⟨i.1, j.1, hlt, Nat.lt_succ_iff.mp j.2,
        congrArg Prod.fst hge, congrArg Prod.snd hge⟩
    · exact ⟨j.1, i.1, hgt, Nat.lt_succ_iff.mp i.2,
        (congrArg Prod.fst hge).symm, (congrArg Prod.snd hge).symm⟩
  obtain ⟨a, c, hac, hc_le, hb1, hb2⟩ := hex_ord
  let p : ℕ := c - a
  have hp1 : 1 ≤ p := by omega
  have hp_le : p ≤ K ^ 2 := by omega
  have hcoord :
      ∀ v : ℝ, binOf ((a : ℝ) * v) = binOf ((c : ℝ) * v) →
        nearestIntDist ((p : ℝ) * v) < 1 / (K : ℝ) := by
    intro v hbin
    have hfl_eq :
        Nat.floor ((K : ℝ) * Int.fract ((a : ℝ) * v)) =
          Nat.floor ((K : ℝ) * Int.fract ((c : ℝ) * v)) :=
      congrArg Fin.val hbin
    let B_idx : ℕ := Nat.floor ((K : ℝ) * Int.fract ((a : ℝ) * v))
    have ha_lo : (B_idx : ℝ) ≤ (K : ℝ) * Int.fract ((a : ℝ) * v) :=
      Nat.floor_le (mul_nonneg (le_of_lt hK_pos) (Int.fract_nonneg _))
    have ha_hi : (K : ℝ) * Int.fract ((a : ℝ) * v) < (B_idx : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hc_lo : (B_idx : ℝ) ≤ (K : ℝ) * Int.fract ((c : ℝ) * v) := by
      dsimp [B_idx]; rw [hfl_eq]
      exact Nat.floor_le (mul_nonneg (le_of_lt hK_pos) (Int.fract_nonneg _))
    have hc_hi : (K : ℝ) * Int.fract ((c : ℝ) * v) < (B_idx : ℝ) + 1 := by
      dsimp [B_idx]; rw [hfl_eq]
      exact Nat.lt_floor_add_one _
    have hdiff_K :
        (K : ℝ) * |Int.fract ((c : ℝ) * v) - Int.fract ((a : ℝ) * v)| < 1 := by
      rw [← abs_of_pos hK_pos, ← abs_mul, mul_sub]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiff_lt : |Int.fract ((c : ℝ) * v) - Int.fract ((a : ℝ) * v)| < 1 / (K : ℝ) := by
      rw [lt_div_iff₀ hK_pos, mul_comm]
      exact hdiff_K
    let M_int : ℤ := ⌊(c : ℝ) * v⌋ - ⌊(a : ℝ) * v⌋
    have hp_cast : (p : ℝ) = (c : ℝ) - (a : ℝ) := by
      dsimp [p]; exact Nat.cast_sub (le_of_lt hac)
    have hid :
        (p : ℝ) * v - (M_int : ℝ) =
          Int.fract ((c : ℝ) * v) - Int.fract ((a : ℝ) * v) := by
      have hfc := Int.fract_add_floor ((c : ℝ) * v)
      have hfa := Int.fract_add_floor ((a : ℝ) * v)
      dsimp [M_int]; rw [hp_cast]; push_cast; linarith
    have hle := nearestIntDist_le_abs_sub_int ((p : ℝ) * v) M_int
    rw [hid] at hle
    exact lt_of_le_of_lt hle hdiff_lt
  exact ⟨p, hp1, hp_le, max_lt (hcoord v₁ hb1) (hcoord v₂ hb2)⟩

/-- **Quantitative Multiplicative Pigeonhole (`p · β`) Infinite Two-Sided Zero-Run Forcing**:
for **every** partial-quotient sequence `b : ℕ → ℕ` with `1 ≤ b_n ≤ B`, **every** `β ∈ ℝ`
(even if `(cfReal b, β)` were a putative counterexample to Littlewood's conjecture!), and **every**
half-run length `L ≥ 1`, there exists a **single fixed integer multiplier**
`1 ≤ p ≤ 16 (B + 1)^{2 L + 2}` and a sign (`γ = p β` or `γ = -p β`) such that `γ` exhibits
**infinitely many** symmetric two-sided consecutive zero runs `[N - L, N + L)` of length `2 L`
in its base-`b` inhomogeneous Ostrowski expansion! -/
theorem bad_multiplicative_pigeonhole_infinite_twoSided_zero_runs
    {b : ℕ → ℕ} {B : ℕ} (hb : ∀ n, 1 ≤ b n) (hB : ∀ n, b n ≤ B)
    (β : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ 16 * (B + 1) ^ (2 * L + 2) ∧
      ((∀ N₀ : ℕ, ∃ N ≥ N₀, L + 1 ≤ N ∧
          ∀ m, N - L ≤ m → m < N + L → inhomOstrowskiDigit b ((p : ℝ) * β) m = 0) ∨
        (∀ N₀ : ℕ, ∃ N ≥ N₀, L + 1 ≤ N ∧
          ∀ m, N - L ≤ m → m < N + L → inhomOstrowskiDigit b (-((p : ℝ) * β)) m = 0)) := by
  let K : ℕ := 4 * (B + 1) ^ (L + 1)
  have hB1_pos : 1 ≤ (B + 1) ^ (L + 1) := Nat.one_le_pow _ _ (Nat.succ_pos B)
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  let P_max : ℕ := K ^ 2
  have hP_pos : 1 ≤ P_max := by dsimp [P_max]; nlinarith
  have hP_eq : P_max = 16 * (B + 1) ^ (2 * L + 2) := by
    dsimp [P_max, K]
    rw [mul_pow, ← pow_mul, show (L + 1) * 2 = 2 * L + 2 by omega]
    norm_num
  -- At every scale `n : ℕ` (`N = n + L + 1`), 2D Dirichlet yields `1 ≤ p_n ≤ P_max` and a sign `σ_n ∈ Bool`
  have hchoice :
      ∀ n : ℕ, ∃ pair : Fin P_max × Bool,
        let p : ℕ := pair.1.1 + 1
        let N : ℕ := n + L + 1
        if pair.2 then
          ∀ m, N - L ≤ m → m < N + L → inhomOstrowskiDigit b ((p : ℝ) * β) m = 0
        else
          ∀ m, N - L ≤ m → m < N + L → inhomOstrowskiDigit b (-((p : ℝ) * β)) m = 0 := by
    intro n
    let N : ℕ := n + L + 1
    obtain ⟨p, hp1, hp_le, hdir⟩ :=
      dirichlet_2d_torus_simultaneous_approx ((cfDen b N : ℝ) * β) ((cfDen b (N + 1) : ℝ) * β) hK1
    have hwin :
        max (nearestIntDist ((cfDen b N : ℝ) * ((p : ℝ) * β)))
          (nearestIntDist ((cfDen b (N + 1) : ℝ) * ((p : ℝ) * β))) ≤
            1 / (4 * ((B : ℝ) + 1) ^ (L + 1)) := by
      have h1 : (cfDen b N : ℝ) * ((p : ℝ) * β) = (p : ℝ) * ((cfDen b N : ℝ) * β) := by ring
      have h2 : (cfDen b (N + 1) : ℝ) * ((p : ℝ) * β) = (p : ℝ) * ((cfDen b (N + 1) : ℝ) * β) := by ring
      have hK_cast : (K : ℝ) = 4 * ((B : ℝ) + 1) ^ (L + 1) := by dsimp [K]; push_cast; ring
      rw [h1, h2, ← hK_cast]
      exact le_of_lt hdir
    have hruns := twoSided_zero_run_of_small_convergent_window hb hB ((p : ℝ) * β) hL (by omega : L + 1 ≤ N) hwin
    let idx : Fin P_max := ⟨p - 1, by omega⟩
    have hp_id : idx.1 + 1 = p := by dsimp [idx]; omega
    rcases hruns with hpos | hneg
    · refine ⟨(idx, true), ?_⟩
      simp only [↓reduceIte, hp_id]
      exact hpos
    · refine ⟨(idx, false), ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, hp_id]
      exact hneg
  choose f hf using hchoice
  have : Nonempty (Fin P_max × Bool) := ⟨(⟨0, hP_pos⟩, true)⟩
  -- Infinite pigeonhole principle on finite type `Fin P_max × Bool`
  have hinf : ∃ pair : Fin P_max × Bool, ∀ M₀ : ℕ, ∃ n ≥ M₀, f n = pair := by
    by_contra hall
    push Not at hall
    choose bound hbound using hall
    let M_top : ℕ := Finset.univ.sup bound
    have hle : bound (f M_top) ≤ M_top := Finset.le_sup (Finset.mem_univ (f M_top))
    exact hbound (f M_top) M_top hle rfl
  obtain ⟨⟨idx, sign⟩, hfreq⟩ := hinf
  let p : ℕ := idx.1 + 1
  have hp1 : 1 ≤ p := by dsimp [p]; omega
  have hp_le : p ≤ 16 * (B + 1) ^ (2 * L + 2) := by
    have : p ≤ P_max := by dsimp [p]; omega
    rwa [hP_eq] at this
  refine ⟨p, hp1, hp_le, ?_⟩
  cases sign
  · right
    intro N₀
    obtain ⟨n, hn_ge, hfn⟩ := hfreq N₀
    refine ⟨n + L + 1, by omega, by omega, ?_⟩
    have hspec := hf n
    rw [hfn] at hspec
    simpa [p] using hspec
  · left
    intro N₀
    obtain ⟨n, hn_ge, hfn⟩ := hfreq N₀
    refine ⟨n + L + 1, by omega, by omega, ?_⟩
    have hspec := hf n
    rw [hfn] at hspec
    simpa [p] using hspec

/-- **Quantitative `(√2, √3)` Multiplicative Pigeonhole Zero-Run Forcing & Logarithmic Growth Law**:
1. Unconditionally, for **every** `L ≥ 1`, there exists an integer multiplier
   `1 ≤ p ≤ 16 · 9^{L + 1}` such that either `+p √3` or `-p √3` exhibits **infinitely many**
   consecutive zero runs of length `2 L` (`[N - L, N + L)`) in its base-`(1 + √2)` inhomogeneous
   Ostrowski expansion;
2. Under `¬ LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)`, every individual nonzero integer multiple
   `±p √3` (`p ≥ 1`) simultaneously has a finite global zero-run ceiling `L_max(±p √3) < ∞`,
   forcing the worst-case zero-run length across `{±p √3 : 1 ≤ p ≤ 16 · 9^{L + 1}}` to grow at
   least linearly in `2 L` (`logarithmic in P_max`). -/
theorem sqrt2_sqrt3_multiplicative_pigeonhole_infinite_twoSided_zero_runs :
    (∀ L : ℕ, 1 ≤ L →
      ∃ p : ℕ, 1 ≤ p ∧ p ≤ 16 * 9 ^ (L + 1) ∧
        ((∀ N₀ : ℕ, ∃ N ≥ N₀, L + 1 ≤ N ∧
            ∀ m, N - L ≤ m → m < N + L →
              inhomOstrowskiDigitReal (Real.sqrt 2) ((p : ℝ) * Real.sqrt 3) m = 0) ∨
          (∀ N₀ : ℕ, ∃ N ≥ N₀, L + 1 ≤ N ∧
            ∀ m, N - L ≤ m → m < N + L →
              inhomOstrowskiDigitReal (Real.sqrt 2) (-((p : ℝ) * Real.sqrt 3)) m = 0))) ∧
    (¬ LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) →
      ∀ p : ℕ, 1 ≤ p →
        (∃ L_max : ℕ, ∀ m : ℕ, ∃ j < L_max,
          inhomOstrowskiDigitReal (Real.sqrt 2) ((p : ℝ) * Real.sqrt 3) (m + j) ≠ 0) ∧
        (∃ L_max : ℕ, ∀ m : ℕ, ∃ j < L_max,
          inhomOstrowskiDigitReal (Real.sqrt 2) (-((p : ℝ) * Real.sqrt 3)) (m + j) ≠ 0)) := by
  refine ⟨?_, ?_⟩
  · intro L hL
    let b₂ : ℕ → ℕ := gaussPQ (Int.fract (Real.sqrt 2))
    have hb₂_eq : ∀ n, b₂ n = 2 := fun n => by
      have h1 := gaussPQ_fract_sqrt_sq_add_one (a := 1) le_rfl n
      norm_num at h1; exact h1
    have hb : ∀ n, 1 ≤ b₂ n := fun n => by rw [hb₂_eq n]; norm_num
    have hB : ∀ n, b₂ n ≤ 2 := fun n => by rw [hb₂_eq n]
    obtain ⟨p, hp1, hp_le, hruns⟩ :=
      bad_multiplicative_pigeonhole_infinite_twoSided_zero_runs hb hB (Real.sqrt 3) hL
    have hpow_eq : 16 * (2 + 1) ^ (2 * L + 2) = 16 * 9 ^ (L + 1) := by
      have h1 : (2 + 1 : ℕ) ^ (2 * L + 2) = ((3 : ℕ) ^ 2) ^ (L + 1) := by
        rw [← pow_mul, show 2 * (L + 1) = 2 * L + 2 by omega]
      rw [h1]; norm_num
    rw [hpow_eq] at hp_le
    exact ⟨p, hp1, hp_le, hruns⟩
  · intro hnot p hp1
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp1)
    have hpos := (universal_syndetic_ostrowski_digits_of_not_littlewoodPair hnot 0 0 hp_ne).1
    have hneg := (universal_syndetic_ostrowski_digits_of_not_littlewoodPair hnot 0 0 (neg_ne_zero.mpr hp_ne)).1
    have hrew1 : ((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 + ((p : ℚ) : ℝ) * Real.sqrt 3 =
        (p : ℝ) * Real.sqrt 3 := by push_cast; ring
    have hrew2 : ((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 + ((-(p : ℚ) : ℚ) : ℝ) * Real.sqrt 3 =
        -((p : ℝ) * Real.sqrt 3) := by push_cast; ring
    rw [hrew1] at hpos
    rw [hrew2] at hneg
    exact ⟨hpos, hneg⟩

end TruthMines.LittlewoodConjecture
