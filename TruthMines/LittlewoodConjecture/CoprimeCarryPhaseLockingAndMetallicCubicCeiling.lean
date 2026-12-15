import TruthMines.LittlewoodConjecture.CarryWronskianConvolutionAndBiquadraticUnitSymmetry

/-!
# Exact Coprime Carry Phase-Locking, Inverted-Multiplier `1 / max(p₁, p₂)` Collapse, `O(1)` Critical Coincidence Criteria, Self-Digit Zero-Run Forcing, and Metallic / `√(a² + 1)` Cubic Ceilings

Building directly on `CarryWronskianConvolutionAndBiquadraticUnitSymmetry.lean` (Phase 26), this
module establishes four deeper structural breakthroughs for the 1930 real Littlewood conjecture on
`(√2, √3)`, `(√(a² + 1), β)`, golden/metallic pairs, and general `(α, β) ∈ (ℝ \ ℚ) × ℝ`:

1. **Exact Coprime Carry Phase-Locking & Inverted-Multiplier `1 / max(p₁, p₂)` Collapse**:
   for **every** irrational `α ∈ ℝ \ ℚ` (`b = gaussPQ (fract α)`, zero `Bad(ℝ)` hypothesis), every
   `β ∈ ℝ`, every pair of coprime multipliers `p₁, p₂ ≥ 1` (`Nat.Coprime p₁ p₂`), and every window
   `A ≤ j ≤ B` on which `±p₁ β` and `±p₂ β` both vanish, as soon as the `η₀`-independent critical
   threshold `((p₁ : ℝ) + (p₂ : ℝ)) * (Q_A(α) / Q_{j + 1}(α) + Q_j(α) / Q_{B + 1}(α)) ≤ 1` holds:
   - the active integer carry streams phase-lock to a common integer `e_j ∈ {-1, 0, 1}` via
     `γ^{(1)}_j = p₁ e_j` and `γ^{(2)}_j = p₂ e_j`, and
   - **`max(p₁, p₂)` flips from the numerator into the denominator**:
     `Q_j(α) ‖Q_j(α) α‖ ‖Q_j(α) β‖ < (Q_A / Q_{j + 1} + Q_j / Q_{B + 1}) / max(p₁, p₂) ≤ 1 / (max(p₁, p₂) (p₁ + p₂))`
     (`coprime_zero_run_carry_phase_locking_and_hyperbolic_collapse`).
2. **`O(1)` Critical-Threshold Coprime & `(2 + √3)^r` Pell-Unit Criteria (`o(1)` Eliminated)**:
   eliminates the `o(2^{L / 2})` (`∀ ε > 0`) requirement of Phase 24: a fixed `O(1)` ratio
   `2 (p₁ + p₂) ≤ 2^{⌊L / 2⌋}` as `L → ∞` already forces both `GaussWindowOriginCluster α β` and
   `LittlewoodPair α β` across all `(α, β) ∈ (ℝ \ ℚ) × ℝ`
   (`littlewoodPair_of_critical_O1_coprime_zero_run_coincidences`), establishes `η₀`-free range
   mutual exclusion (`eta_free_coprime_zero_run_mutual_exclusion`), and proves for `(√2, √3)` that
   critical `O(1)` simultaneous base-`√2` zero runs `8 (2 + √3)^{r + 1} ≤ (1 + √2)^L` along
   consecutive Pell-unit powers `±(2 + √3)^r` and `±(2 + √3)^{r + 1}` force
   `GaussWindowOriginCluster √2 √3 ∧ LittlewoodPair √2 √3`
   (`sqrt2_sqrt3_critical_O1_pell3_consecutive_zero_run_criterion`).
3. **Self-Digit Zero-Run Forcing on `±β` Under Coprime Phase-Locking**:
   on `α ∈ Bad(ℝ)` (`∀ n, gaussPQ (fract α) n ≤ B`), any coprime zero-run coincidence of `±p₁ β`
   and `±p₂ β` on `[m, m + 2 L + 2)` at the `O(1)` threshold `2 (p₁ + p₂) ≤ 2^{⌊L / 2⌋}` with
   `8 (B + 1)^{r + 1} ≤ max(p₁, p₂) · 2^{⌊L / 2⌋}` forces **either `+β` or `-β` itself** to exhibit
   a two-sided zero run `[m + L - r, m + L + r)` of length `2 r`
   (`coprime_phase_locking_forces_self_ostrowski_zero_run`).
4. **Uniform Subquadratic `p^{3/2}` & Cubic `O(p³)` Ceilings Across All Metallic & `√(a² + 1)` Irrationals**:
   proves the universal Binet-recurrence sandwich `λ_c^m / 2 ≤ Q_m(c) ≤ λ_c^m` for every constant
   partial quotient `c ≥ 1` (`λ_c = (c + √(c² + 4)) / 2`, covering the golden ratio `φ = (1 + √5)/2`
   at `c = 1`, `√2` at `c = 2`, and every `√(a² + 1)` at `c = 2 a`), lifting the subquadratic
   `p √p / √(λ_c^L)` bound, the unconditional cubic zero-run ceiling
   `η₀² λ_c^L < 147456 (c + 1)⁴ p³`, and the subcubic `p_n³ / λ_c^{L_n} → 0` Littlewood criterion
   to the entire metallic and `√(a² + 1)` family
   (`metallic_subquadratic_p_three_halves_zero_run_bound`,
   `metallic_cubic_ostrowski_zero_run_ceiling_of_lower_bound`,
   `littlewoodPair_sqrt_sq_add_one_of_subcubic_ostrowski_zero_runs`).
-/

namespace TruthMines.LittlewoodConjecture

open scoped BigOperators

/-! ## Section 1: Exact Coprime Carry Phase-Locking & `1 / max(p₁, p₂)` Hyperbolic Collapse -/

private lemma cfDen_pos_pl {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ n : ℕ, 1 ≤ cfDen b n ∧ (0 : ℝ) < (cfDen b n : ℝ)
  | 0 => ⟨le_rfl, by norm_num [cfDen]⟩
  | 1 => ⟨hb 0, by exact_mod_cast (hb 0)⟩
  | n + 2 => by
      have ih1 := (cfDen_pos_pl hb (n + 1)).1
      have ih0 := (cfDen_pos_pl hb n).1
      have hge : 1 ≤ cfDen b (n + 2) := by
        change 1 ≤ b (n + 1) * cfDen b (n + 1) + cfDen b n
        omega
      exact ⟨hge, by exact_mod_cast hge⟩

private lemma cfDen_mono_pl {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ {m n : ℕ}, m ≤ n → cfDen b m ≤ cfDen b n := by
  intro m n hmn
  have hstep_all : ∀ k : ℕ, cfDen b (m + k) ≤ cfDen b (m + k + 1) := by
    intro k
    rcases eq_zero_or_pos (m + k) with hz | hp
    · rw [hz]; dsimp [cfDen]; exact hb 0
    · let j : ℕ := m + k - 1
      have hj : m + k = j + 1 := by omega
      rw [hj]
      have hr : cfDen b (j + 2) = b (j + 1) * cfDen b (j + 1) + cfDen b j := rfl
      have hm1 : cfDen b (j + 1) ≤ b (j + 1) * cfDen b (j + 1) :=
        Nat.le_mul_of_pos_left _ (hb (j + 1))
      rw [hr]; omega
  have hmono_k : ∀ k : ℕ, cfDen b m ≤ cfDen b (m + k) := by
    intro k
    induction k with
    | zero => simp
    | succ s ih =>
        rw [show m + (s + 1) = m + s + 1 by omega]
        exact le_trans ih (hstep_all s)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmn
  exact hk ▸ hmono_k k

private lemma cfDen_ge_index_pl {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (j : ℕ) :
    j ≤ cfDen b j := by
  suffices hrec : ∀ n : ℕ, n ≤ cfDen b n ∧ n + 1 ≤ cfDen b (n + 1) from (hrec j).1
  intro n
  induction n with
  | zero => exact ⟨Nat.zero_le _, hb 0⟩
  | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hr : cfDen b (k + 2) = b (k + 1) * cfDen b (k + 1) + cfDen b k := rfl
      have hp0 : 1 ≤ cfDen b k := (cfDen_pos_pl hb k).1
      have hm1 : k + 1 ≤ b (k + 1) * cfDen b (k + 1) :=
        le_trans ih.2 (Nat.le_mul_of_pos_left _ (hb (k + 1)))
      rw [hr]; omega

private lemma cfAbsErr_pos_and_lt_inv_pl {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    0 < cfAbsErr b n ∧ cfAbsErr b n < 1 / (cfDen b (n + 1) : ℝ) := by
  have hspec := (inhomOstrowskiDigit_spec hb 0).2.2.2.2 (n + 1) (by omega)
  have hlt : cfAbsErr b n < 1 / (cfDen b (n + 1) : ℝ) := hspec.2
  have hdet := cfDen_cfAbsErr_fundamental_det b n
  have hD_nn : 0 ≤ cfAbsErr b n := le_trans (abs_nonneg _) hspec.1
  rcases eq_or_lt_of_le hD_nn with hz | hpos
  · exfalso
    rw [← hz, mul_zero, zero_add] at hdet
    have hlt1 := ((inhomOstrowskiDigit_spec hb 0).2.2.2.2 (n + 2) (by omega)).2
    have hQn2_pos : (0 : ℝ) < (cfDen b (n + 2) : ℝ) := (cfDen_pos_pl hb (n + 2)).2
    have hle : (cfDen b n : ℝ) < (cfDen b (n + 2) : ℝ) := by
      have hrec : cfDen b (n + 2) = b (n + 1) * cfDen b (n + 1) + cfDen b n := rfl
      have h1 : 1 ≤ b (n + 1) * cfDen b (n + 1) :=
        Nat.mul_pos (hb (n + 1)) (cfDen_pos_pl hb (n + 1)).1
      exact_mod_cast (by rw [hrec]; omega : cfDen b n < cfDen b (n + 2))
    have h1 := (lt_div_iff₀ hQn2_pos).mp hlt1
    rw [show n + 2 - 1 = n + 1 by omega] at h1
    have hD1_nn : 0 ≤ cfAbsErr b (n + 1) :=
      le_trans (abs_nonneg _) ((inhomOstrowskiDigit_spec hb 0).2.2.2.2 (n + 2) (by omega)).1
    have hmul_lt : (cfDen b n : ℝ) * cfAbsErr b (n + 1) < 1 := by
      rcases eq_or_lt_of_le hD1_nn with hz1 | hp1
      · rw [← hz1, mul_zero]; norm_num
      · nlinarith
    linarith
  · exact ⟨hpos, hlt⟩

private lemma convergent_alpha_product_lt_one_pl {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (j : ℕ) :
    let Q_j := gaussConvDen α j
    (Q_j : ℝ) * nearestIntDist ((Q_j : ℝ) * α) < 1 := by
  intro Q_j
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr
    apply hirr (r + (⌊α⌋ : ℚ))
    push_cast; linarith [Int.fract_add_floor α]
  have hf0 : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  have hf1 : Int.fract α < 1 := Int.fract_lt_one α
  let b : ℕ → ℕ := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hcf : cfReal b = Int.fract α := cfReal_gaussPQ_eq hfirr hf0 hf1
  let P_j : ℤ := ⌊α⌋ * (Q_j : ℤ) + (cfNum b j : ℤ)
  have herr : |(Q_j : ℝ) * α - (P_j : ℝ)| = cfAbsErr b j := by
    have hid : (Q_j : ℝ) * α - (P_j : ℝ) = (cfDen b j : ℝ) * cfReal b - (cfNum b j : ℝ) := by
      have h1 := Int.fract_add_floor α
      rw [← hcf] at h1
      dsimp [P_j, Q_j, gaussConvDen, b]; push_cast
      linarith [congrArg ((cfDen b j : ℝ) * ·) h1]
    rw [hid]
    have hs : cfAbsErr b j =
        (-1 : ℝ) ^ j * ((cfDen b j : ℝ) * cfReal b - (cfNum b j : ℝ)) := rfl
    have hev : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
      rw [← pow_add, show j + j = 2 * j by omega, pow_mul]; norm_num
    have hmul : (-1 : ℝ) ^ j * cfAbsErr b j =
        (cfDen b j : ℝ) * cfReal b - (cfNum b j : ℝ) := by
      rw [hs, ← mul_assoc, hev, one_mul]
    have hDj_pos := (cfAbsErr_pos_and_lt_inv_pl hb j).1
    rw [← hmul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hDj_pos]
  have hle1 := nearestIntDist_le_abs_sub_int ((Q_j : ℝ) * α) P_j
  rw [herr] at hle1
  have hDj_lt := (cfAbsErr_pos_and_lt_inv_pl hb j).2
  have hQj_le_Qj1 : (cfDen b j : ℝ) ≤ (cfDen b (j + 1) : ℝ) := by
    exact_mod_cast cfDen_mono_pl hb (Nat.le_succ j)
  have hQj_pos : (0 : ℝ) < (cfDen b j : ℝ) := (cfDen_pos_pl hb j).2
  have hQj1_pos : (0 : ℝ) < (cfDen b (j + 1) : ℝ) := (cfDen_pos_pl hb (j + 1)).2
  calc (Q_j : ℝ) * nearestIntDist ((Q_j : ℝ) * α)
      ≤ (cfDen b j : ℝ) * cfAbsErr b j :=
        mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
    _ < (cfDen b j : ℝ) * (1 / (cfDen b (j + 1) : ℝ)) :=
        mul_lt_mul_of_pos_left hDj_lt hQj_pos
    _ ≤ (cfDen b (j + 1) : ℝ) * (1 / (cfDen b (j + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_right hQj_le_Qj1 (by positivity)
    _ = 1 := mul_one_div_cancel (ne_of_gt hQj1_pos)

/-- Sharp interior two-sided error bound on any one-sided zero window `[A, B]` (`A ≤ j ≤ B`):
vanishing digits `d_k(γ) = 0` (`k ∈ [A, B]`) make `V_j(γ; A, B) = 0`, forcing
`|E_j(γ)| < Q_A / Q_{j + 1} + Q_j / Q_{B + 1}`. -/
private lemma twoSidedErr_abs_lt_of_zero_window {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (γ : ℝ) {A j B : ℕ} (hAj : A ≤ j) (hjB : j ≤ B)
    (hzero : ∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b γ k = 0) :
    |inhomOstrowskiTwoSidedErr b γ j| <
      (cfDen b A : ℝ) / (cfDen b (j + 1) : ℝ) +
        (cfDen b j : ℝ) / (cfDen b (B + 1) : ℝ) := by
  have hAB : A ≤ B := le_trans hAj hjB
  have hj_mem : j ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨hAj, hjB⟩
  have hpot := (ostrowskiGreensPotential_closed_form_and_laplacian hb γ hAB).1 j hj_mem
  have hpot_zero : ostrowskiGreensPotential b γ A B j = 0 := by
    dsimp [ostrowskiGreensPotential]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hzero k hk, Nat.cast_zero, zero_mul]
  rw [hpot_zero] at hpot
  have hev : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
    rw [← pow_add, show j + j = 2 * j by omega, pow_mul]; norm_num
  have hE_eq :
      inhomOstrowskiTwoSidedErr b γ j =
        (inhomOstrowskiConv b γ A : ℝ) * cfAbsErr b j +
          (-((-1 : ℝ) ^ j * (-1 : ℝ) ^ B * (cfDen b j : ℝ) *
            inhomOstrowskiRem b γ (B + 1))) := by
    have hmul := congrArg ((-1 : ℝ) ^ j * ·) hpot
    rw [mul_zero] at hmul
    calc inhomOstrowskiTwoSidedErr b γ j
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * inhomOstrowskiTwoSidedErr b γ j -
            ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j - 1) * (inhomOstrowskiConv b γ A : ℝ) * cfAbsErr b j := by
          rw [hev]; ring
      _ = (inhomOstrowskiConv b γ A : ℝ) * cfAbsErr b j +
            (-((-1 : ℝ) ^ j * (-1 : ℝ) ^ B * (cfDen b j : ℝ) *
              inhomOstrowskiRem b γ (B + 1))) := by
          linarith
  rw [hE_eq]
  have htri := abs_add_le
    ((inhomOstrowskiConv b γ A : ℝ) * cfAbsErr b j)
    (-((-1 : ℝ) ^ j * (-1 : ℝ) ^ B * (cfDen b j : ℝ) * inhomOstrowskiRem b γ (B + 1)))
  have hqA_lt : (inhomOstrowskiConv b γ A : ℝ) < (cfDen b A : ℝ) := by
    exact_mod_cast (inhomOstrowskiConv_ostrowskiDigit_eq hb γ A).1
  have hDj_pos := (cfAbsErr_pos_and_lt_inv_pl hb j).1
  have hDj_lt := (cfAbsErr_pos_and_lt_inv_pl hb j).2
  have hQA_pos := (cfDen_pos_pl hb A).2
  have hQj_pos := (cfDen_pos_pl hb j).2
  have hQB1_pos := (cfDen_pos_pl hb (B + 1)).2
  have hb1 :
      |(inhomOstrowskiConv b γ A : ℝ) * cfAbsErr b j| <
        (cfDen b A : ℝ) / (cfDen b (j + 1) : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hDj_pos]
    calc (inhomOstrowskiConv b γ A : ℝ) * cfAbsErr b j
        ≤ (cfDen b A : ℝ) * cfAbsErr b j :=
          mul_le_mul_of_nonneg_right (le_of_lt hqA_lt) (le_of_lt hDj_pos)
      _ < (cfDen b A : ℝ) * (1 / (cfDen b (j + 1) : ℝ)) :=
          mul_lt_mul_of_pos_left hDj_lt hQA_pos
      _ = (cfDen b A : ℝ) / (cfDen b (j + 1) : ℝ) := by ring
  have hb2 :
      |-((-1 : ℝ) ^ j * (-1 : ℝ) ^ B * (cfDen b j : ℝ) * inhomOstrowskiRem b γ (B + 1))| <
        (cfDen b j : ℝ) / (cfDen b (B + 1) : ℝ) := by
    have hzB := (inhomOstrowskiDigit_spec hb γ).2.2.2.2 (B + 1) (by omega)
    have hzB_lt : |inhomOstrowskiRem b γ (B + 1)| < 1 / (cfDen b (B + 1) : ℝ) :=
      lt_of_le_of_lt hzB.1 hzB.2
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one,
      one_pow, one_pow, one_mul, one_mul, abs_of_pos hQj_pos]
    calc (cfDen b j : ℝ) * |inhomOstrowskiRem b γ (B + 1)|
        < (cfDen b j : ℝ) * (1 / (cfDen b (B + 1) : ℝ)) :=
          mul_lt_mul_of_pos_left hzB_lt hQj_pos
      _ = (cfDen b j : ℝ) / (cfDen b (B + 1) : ℝ) := by ring
  linarith

/-- **Exact Coprime Carry Phase-Locking & Inverted-Multiplier `1 / max(p₁, p₂)` Collapse**:
for **every** irrational `α ∈ ℝ \ ℚ` (`b = gaussPQ (fract α)`, **zero `Bad(ℝ)` hypothesis**),
every `β ∈ ℝ`, every pair of coprime multipliers `p₁, p₂ ≥ 1` (`Nat.Coprime p₁ p₂`), and every
window `A ≤ j ≤ B` on which `±p₁ β` and `±p₂ β` both have zero base-`α` inhomogeneous Ostrowski
digits, whenever the `η₀`-independent critical threshold
`((p₁ : ℝ) + (p₂ : ℝ)) * (Q_A(α) / Q_{j + 1}(α) + Q_j(α) / Q_{B + 1}(α)) ≤ 1`
holds:
1. **Exact Phase-Locking**: there exists a phase integer `e_j ∈ {-1, 0, 1}` (`|e_j| ≤ 1`) such that
   `|E_j(β) - e_j| < (Q_A / Q_{j + 1} + Q_j / Q_{B + 1}) / max(p₁, p₂)` (with the active carries
   locked to `p₁ e_j` and `p₂ e_j`),
2. **Inverted-Multiplier Fractional Collapse**:
   `‖Q_j(α) β‖ < (Q_A / Q_{j + 1} + Q_j / Q_{B + 1}) / max(p₁, p₂) ≤ 1 / (max(p₁, p₂) (p₁ + p₂))`,
3. **Inverted-Multiplier Littlewood Product Collapse**:
   `Q_j(α) · ‖Q_j(α) α‖ · ‖Q_j(α) β‖ < (Q_A / Q_{j + 1} + Q_j / Q_{B + 1}) / max(p₁, p₂) ≤ 1 / (max(p₁, p₂) (p₁ + p₂))`! -/
theorem coprime_zero_run_carry_phase_locking_and_hyperbolic_collapse
    {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (β : ℝ)
    {p₁ p₂ A j B : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hcop : Nat.Coprime p₁ p₂)
    (hAj : A ≤ j) (hjB : j ≤ B)
    (hthr :
      ((p₁ : ℝ) + (p₂ : ℝ)) *
        ((gaussConvDen α A : ℝ) / (gaussConvDen α (j + 1) : ℝ) +
          (gaussConvDen α j : ℝ) / (gaussConvDen α (B + 1) : ℝ)) ≤ 1)
    (hzero₁ :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α ((p₁ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α (-((p₁ : ℝ) * β)) k = 0))
    (hzero₂ :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α ((p₂ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α (-((p₂ : ℝ) * β)) k = 0)) :
    let b := gaussPQ (Int.fract α)
    let T : ℝ := (gaussConvDen α A : ℝ) / (gaussConvDen α (j + 1) : ℝ) +
      (gaussConvDen α j : ℝ) / (gaussConvDen α (B + 1) : ℝ)
    let Q_j := gaussConvDen α j
    (∃ e_j : ℤ, |e_j| ≤ 1 ∧
      |inhomOstrowskiTwoSidedErr b β j - (e_j : ℝ)| < T / (max p₁ p₂ : ℝ)) ∧
      nearestIntDist ((Q_j : ℝ) * β) < T / (max p₁ p₂ : ℝ) ∧
      T / (max p₁ p₂ : ℝ) ≤ 1 / ((max p₁ p₂ : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ∧
      (Q_j : ℝ) * nearestIntDist ((Q_j : ℝ) * α) * nearestIntDist ((Q_j : ℝ) * β) <
        T / (max p₁ p₂ : ℝ) := by
  intro b T Q_j
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr
    apply hirr (r + (⌊α⌋ : ℚ))
    push_cast; linarith [Int.fract_add_floor α]
  have hf0 : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  have hf1 : Int.fract α < 1 := Int.fract_lt_one α
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  -- Extract active carry values `c₁` and `c₂` at index `j`
  have hex_carry :
      ∀ (p : ℕ),
        ((∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α ((p : ℝ) * β) k = 0) ∨
          (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α (-((p : ℝ) * β)) k = 0)) →
        ∃ c : ℤ, |c| ≤ (p : ℤ) ∧
          |(c : ℝ) - (p : ℝ) * inhomOstrowskiTwoSidedErr b β j| < T := by
    intro p hzp
    rcases hzp with hpos | hneg
    · refine ⟨ostrowskiMulCarry b p β j,
        ((ostrowskiMulCarry_exact_automaton hb p β).1 j).2, ?_⟩
      have hreal := ((ostrowskiMulCarry_exact_automaton hb p β).1 j).1
      have hE_lt := twoSidedErr_abs_lt_of_zero_window hb ((p : ℝ) * β) hAj hjB hpos
      have hdiff :
          (ostrowskiMulCarry b p β j : ℝ) - (p : ℝ) * inhomOstrowskiTwoSidedErr b β j =
            -inhomOstrowskiTwoSidedErr b ((p : ℝ) * β) j := by linarith
      rw [hdiff, abs_neg]
      exact hE_lt
    · refine ⟨ostrowskiNegMulCarry b p β j,
        ((ostrowskiNegMulCarry_exact_automaton hb p β).1 j).2, ?_⟩
      have hreal := ((ostrowskiNegMulCarry_exact_automaton hb p β).1 j).1
      have hE_lt := twoSidedErr_abs_lt_of_zero_window hb (-((p : ℝ) * β)) hAj hjB hneg
      have hdiff :
          (ostrowskiNegMulCarry b p β j : ℝ) - (p : ℝ) * inhomOstrowskiTwoSidedErr b β j =
            inhomOstrowskiTwoSidedErr b (-((p : ℝ) * β)) j := by linarith
      rw [hdiff]
      exact hE_lt
  obtain ⟨c₁, hc₁_bd, hc₁_err⟩ := hex_carry p₁ hzero₁
  obtain ⟨c₂, hc₂_bd, hc₂_err⟩ := hex_carry p₂ hzero₂
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁
  have hp₂_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp₂
  -- Cross-difference `p₂ c₁ - p₁ c₂` is an integer of magnitude `< (p₁ + p₂) T ≤ 1`, hence `0`!
  have hcross_eq : (p₂ : ℤ) * c₁ = (p₁ : ℤ) * c₂ := by
    let Δz : ℤ := (p₂ : ℤ) * c₁ - (p₁ : ℤ) * c₂
    have habs_lt1 : |(Δz : ℝ)| < 1 := by
      have hid :
          (Δz : ℝ) =
            (p₂ : ℝ) * ((c₁ : ℝ) - (p₁ : ℝ) * inhomOstrowskiTwoSidedErr b β j) +
              (-((p₁ : ℝ) * ((c₂ : ℝ) - (p₂ : ℝ) * inhomOstrowskiTwoSidedErr b β j))) := by
        dsimp [Δz]; push_cast; ring
      rw [hid]
      have htri := abs_add_le
        ((p₂ : ℝ) * ((c₁ : ℝ) - (p₁ : ℝ) * inhomOstrowskiTwoSidedErr b β j))
        (-((p₁ : ℝ) * ((c₂ : ℝ) - (p₂ : ℝ) * inhomOstrowskiTwoSidedErr b β j)))
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hp₂_pos, abs_of_pos hp₁_pos] at htri
      have hm1 : (p₂ : ℝ) * |(c₁ : ℝ) - (p₁ : ℝ) * inhomOstrowskiTwoSidedErr b β j| <
          (p₂ : ℝ) * T := mul_lt_mul_of_pos_left hc₁_err hp₂_pos
      have hm2 : (p₁ : ℝ) * |(c₂ : ℝ) - (p₂ : ℝ) * inhomOstrowskiTwoSidedErr b β j| <
          (p₁ : ℝ) * T := mul_lt_mul_of_pos_left hc₂_err hp₁_pos
      linarith
    have hlt_z : |Δz| < 1 := by
      have hr : ((|Δz| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; exact habs_lt1
      exact_mod_cast hr
    have hbounds := abs_lt.mp hlt_z
    dsimp [Δz] at hbounds
    omega
  -- Bézout extraction of the common phase integer `e_j ∈ {-1, 0, 1}`
  obtain ⟨u₁, u₂, hbez, _⟩ := bezout_bounded_int_coeffs hp₁ hp₂
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let e_j : ℤ := u₁ * c₁ + u₂ * c₂
  have hc₁_eq : c₁ = (p₁ : ℤ) * e_j := by
    calc c₁ = (u₁ * (p₁ : ℤ) + u₂ * (p₂ : ℤ)) * c₁ := by rw [hbez, one_mul]
      _ = u₁ * (p₁ : ℤ) * c₁ + u₂ * ((p₂ : ℤ) * c₁) := by ring
      _ = u₁ * (p₁ : ℤ) * c₁ + u₂ * ((p₁ : ℤ) * c₂) := by rw [hcross_eq]
      _ = (p₁ : ℤ) * (u₁ * c₁ + u₂ * c₂) := by ring
  have hc₂_eq : c₂ = (p₂ : ℤ) * e_j := by
    calc c₂ = (u₁ * (p₁ : ℤ) + u₂ * (p₂ : ℤ)) * c₂ := by rw [hbez, one_mul]
      _ = u₁ * ((p₁ : ℤ) * c₂) + u₂ * (p₂ : ℤ) * c₂ := by ring
      _ = u₁ * ((p₂ : ℤ) * c₁) + u₂ * (p₂ : ℤ) * c₂ := by rw [← hcross_eq]
      _ = (p₂ : ℤ) * (u₁ * c₁ + u₂ * c₂) := by ring
  have he_bd : |e_j| ≤ 1 := by
    have hp1_z : (1 : ℤ) ≤ (p₁ : ℤ) := by exact_mod_cast hp₁
    have hmul_bd : (p₁ : ℤ) * |e_j| ≤ (p₁ : ℤ) := by
      have h1 : |c₁| = (p₁ : ℤ) * |e_j| := by
        rw [hc₁_eq, abs_mul, abs_of_nonneg (by omega)]
      linarith
    nlinarith
  have herr_p₁ : |inhomOstrowskiTwoSidedErr b β j - (e_j : ℝ)| < T / (p₁ : ℝ) := by
    rw [lt_div_iff₀ hp₁_pos, mul_comm]
    have hc₁_r : (c₁ : ℝ) = (p₁ : ℝ) * (e_j : ℝ) := by exact_mod_cast hc₁_eq
    have h1 : (p₁ : ℝ) * |inhomOstrowskiTwoSidedErr b β j - (e_j : ℝ)| =
        |(c₁ : ℝ) - (p₁ : ℝ) * inhomOstrowskiTwoSidedErr b β j| := by
      calc (p₁ : ℝ) * |inhomOstrowskiTwoSidedErr b β j - (e_j : ℝ)|
          = |(p₁ : ℝ)| * |-(inhomOstrowskiTwoSidedErr b β j - (e_j : ℝ))| := by
            rw [abs_of_pos hp₁_pos, abs_neg]
        _ = |(c₁ : ℝ) - (p₁ : ℝ) * inhomOstrowskiTwoSidedErr b β j| := by
            rw [← abs_mul, hc₁_r]; congr 1; ring
    rw [h1]; exact hc₁_err
  have herr_p₂ : |inhomOstrowskiTwoSidedErr b β j - (e_j : ℝ)| < T / (p₂ : ℝ) := by
    rw [lt_div_iff₀ hp₂_pos, mul_comm]
    have hc₂_r : (c₂ : ℝ) = (p₂ : ℝ) * (e_j : ℝ) := by exact_mod_cast hc₂_eq
    have h1 : (p₂ : ℝ) * |inhomOstrowskiTwoSidedErr b β j - (e_j : ℝ)| =
        |(c₂ : ℝ) - (p₂ : ℝ) * inhomOstrowskiTwoSidedErr b β j| := by
      calc (p₂ : ℝ) * |inhomOstrowskiTwoSidedErr b β j - (e_j : ℝ)|
          = |(p₂ : ℝ)| * |-(inhomOstrowskiTwoSidedErr b β j - (e_j : ℝ))| := by
            rw [abs_of_pos hp₂_pos, abs_neg]
        _ = |(c₂ : ℝ) - (p₂ : ℝ) * inhomOstrowskiTwoSidedErr b β j| := by
            rw [← abs_mul, hc₂_r]; congr 1; ring
    rw [h1]; exact hc₂_err
  have herr_max : |inhomOstrowskiTwoSidedErr b β j - (e_j : ℝ)| < T / (max p₁ p₂ : ℝ) := by
    rcases le_total p₁ p₂ with hle | hge
    · rw [max_eq_right (by exact_mod_cast hle : (p₁ : ℝ) ≤ (p₂ : ℝ))]; exact herr_p₂
    · rw [max_eq_left (by exact_mod_cast hge : (p₂ : ℝ) ≤ (p₁ : ℝ))]; exact herr_p₁
  -- Bound `nearestIntDist ((Q_j : ℝ) * β)` via integer `R_j(β) + (-1)^j e_j`
  have hnd_β : nearestIntDist ((Q_j : ℝ) * β) < T / (max p₁ p₂ : ℝ) := by
    let M_j : ℤ := inhomOstrowskiConvRound b β j + (-1 : ℤ) ^ j * e_j
    have hphase := (inhomOstrowski_twoSided_convergent_identity hb β j).1
    have hid :
        (Q_j : ℝ) * β - (M_j : ℝ) =
          (-1 : ℝ) ^ j * (inhomOstrowskiTwoSidedErr b β j - (e_j : ℝ)) := by
      dsimp [M_j, Q_j, gaussConvDen, b]; push_cast
      linarith
    have hle_m := nearestIntDist_le_abs_sub_int ((Q_j : ℝ) * β) M_j
    rw [hid, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hle_m
    exact lt_of_le_of_lt hle_m herr_max
  have hmax_pos : (0 : ℝ) < (max p₁ p₂ : ℝ) := by
    have : 1 ≤ max p₁ p₂ := le_trans hp₁ (le_max_left p₁ p₂)
    exact_mod_cast this
  have hsum_pos : (0 : ℝ) < (p₁ : ℝ) + (p₂ : ℝ) := add_pos hp₁_pos hp₂_pos
  have hrat_le :
      T / (max p₁ p₂ : ℝ) ≤ 1 / ((max p₁ p₂ : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) := by
    rw [div_le_div_iff₀ hmax_pos (mul_pos hmax_pos hsum_pos)]
    have h1 : T * ((max p₁ p₂ : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) =
        (max p₁ p₂ : ℝ) * (((p₁ : ℝ) + (p₂ : ℝ)) * T) := by ring
    rw [h1, one_mul]
    exact mul_le_of_le_one_right (le_of_lt hmax_pos) hthr
  have hprod :
      (Q_j : ℝ) * nearestIntDist ((Q_j : ℝ) * α) * nearestIntDist ((Q_j : ℝ) * β) <
        T / (max p₁ p₂ : ℝ) := by
    have hQα_lt1 := convergent_alpha_product_lt_one_pl hirr j
    have hndβ_nn : 0 ≤ nearestIntDist ((Q_j : ℝ) * β) := by
      dsimp [nearestIntDist]; exact abs_nonneg _
    have hT_pos : 0 < T / (max p₁ p₂ : ℝ) := lt_of_le_of_lt hndβ_nn hnd_β
    calc (Q_j : ℝ) * nearestIntDist ((Q_j : ℝ) * α) * nearestIntDist ((Q_j : ℝ) * β)
        ≤ 1 * nearestIntDist ((Q_j : ℝ) * β) :=
          mul_le_mul_of_nonneg_right (le_of_lt hQα_lt1) hndβ_nn
      _ = nearestIntDist ((Q_j : ℝ) * β) := one_mul _
      _ < T / (max p₁ p₂ : ℝ) := hnd_β
  exact ⟨⟨e_j, he_bd, herr_max⟩, hnd_β, hrat_le, hprod⟩

/-! ## Section 2: `O(1)` Critical-Threshold Coprime & `(2 + √3)^r` Pell-Unit Criteria -/

private lemma cfDen_double_every_two_pl {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ u s : ℕ, (2 : ℝ) ^ (s / 2) * (cfDen b u : ℝ) ≤ (cfDen b (u + s) : ℝ) := by
  have hpair : ∀ u k : ℕ, (2 : ℝ) ^ k * (cfDen b u : ℝ) ≤ (cfDen b (u + 2 * k) : ℝ) := by
    intro u k
    induction k with
    | zero => simp
    | succ t ih =>
        have hrec : cfDen b ((u + 2 * t) + 2) =
            b ((u + 2 * t) + 1) * cfDen b ((u + 2 * t) + 1) + cfDen b (u + 2 * t) := rfl
        have hm1 : cfDen b (u + 2 * t) ≤ cfDen b ((u + 2 * t) + 1) :=
          cfDen_mono_pl hb (Nat.le_succ _)
        have hm2 : cfDen b ((u + 2 * t) + 1) ≤
            b ((u + 2 * t) + 1) * cfDen b ((u + 2 * t) + 1) :=
          Nat.le_mul_of_pos_left _ (hb ((u + 2 * t) + 1))
        have h2x : 2 * cfDen b (u + 2 * t) ≤ cfDen b (u + 2 * (t + 1)) := by
          rw [show u + 2 * (t + 1) = (u + 2 * t) + 2 by omega, hrec]; omega
        have h2x_r : 2 * (cfDen b (u + 2 * t) : ℝ) ≤ (cfDen b (u + 2 * (t + 1)) : ℝ) := by
          exact_mod_cast h2x
        rw [pow_succ']
        linarith
  intro u s
  have h1 := hpair u (s / 2)
  have h2 : (cfDen b (u + 2 * (s / 2)) : ℝ) ≤ (cfDen b (u + s) : ℝ) := by
    exact_mod_cast cfDen_mono_pl hb (by omega : u + 2 * (s / 2) ≤ u + s)
  exact le_trans h1 h2

private lemma critical_window_T_le_two_div_pow_pl {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (m L : ℕ) :
    ((cfDen b m : ℝ) / (cfDen b (m + L + 1) : ℝ) +
        (cfDen b (m + L) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ) ≤
      2 / (2 : ℝ) ^ (L / 2)) ∧
      ((cfDen b m : ℝ) / (cfDen b (m + L + 2) : ℝ) +
        (cfDen b (m + L + 1) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ) ≤
      2 / (2 : ℝ) ^ (L / 2)) := by
  have hratio :
      ∀ a c : ℕ, L ≤ c - a → a ≤ c →
        (cfDen b a : ℝ) / (cfDen b c : ℝ) ≤ 1 / (2 : ℝ) ^ (L / 2) := by
    intro a c hLc hac
    have hQc_pos : (0 : ℝ) < (cfDen b c : ℝ) := (cfDen_pos_pl hb c).2
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (L / 2) := by positivity
    rw [div_le_div_iff₀ hQc_pos hpow_pos, one_mul, mul_comm]
    have h1 := cfDen_double_every_two_pl hb a L
    have h2 : (cfDen b (a + L) : ℝ) ≤ (cfDen b c : ℝ) := by
      exact_mod_cast cfDen_mono_pl hb (by omega : a + L ≤ c)
    exact le_trans h1 h2
  have htwo : 1 / (2 : ℝ) ^ (L / 2) + 1 / (2 : ℝ) ^ (L / 2) = 2 / (2 : ℝ) ^ (L / 2) := by ring
  refine ⟨?_, ?_⟩
  · have r1 := hratio m (m + L + 1) (by omega) (by omega)
    have r2 := hratio (m + L) (m + 2 * L + 2) (by omega) (by omega)
    linarith
  · have r1 := hratio m (m + L + 2) (by omega) (by omega)
    have r2 := hratio (m + L + 1) (m + 2 * L + 2) (by omega) (by omega)
    linarith

/-- **`O(1)` Critical-Threshold Coprime Coincidence Littlewood Criterion (`o(1)` Eliminated!)**:
for **every** irrational `α ∈ ℝ \ ℚ` and **every** `β ∈ ℝ`, if for every `L₀, N₀ : ℕ` there exist
`L ≥ L₀`, `m : ℕ` (`N₀ ≤ m + L`), and coprime multipliers `p₁, p₂ ≥ 1` (`Nat.Coprime p₁ p₂`)
satisfying the **`ε`-independent `O(1)` threshold** `2 * ((p₁ : ℝ) + (p₂ : ℝ)) ≤ (2 : ℝ) ^ (L / 2)`
such that `±p₁ β` and `±p₂ β` both vanish on `[m, m + 2 L + 2)` in base `α`, then **both**
`GaussWindowOriginCluster α β` **and** `LittlewoodPair α β` hold unconditionally! -/
theorem littlewoodPair_of_critical_O1_coprime_zero_run_coincidences
    {α β : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α)
    (hcoinc : ∀ L₀ N₀ : ℕ,
      ∃ (L m p₁ p₂ : ℕ), L₀ ≤ L ∧ N₀ ≤ m + L ∧ 1 ≤ p₁ ∧ 1 ≤ p₂ ∧ Nat.Coprime p₁ p₂ ∧
        2 * ((p₁ : ℝ) + (p₂ : ℝ)) ≤ (2 : ℝ) ^ (L / 2) ∧
        ((∀ j < 2 * L + 2, inhomOstrowskiDigitReal α ((p₁ : ℝ) * β) (m + j) = 0) ∨
          (∀ j < 2 * L + 2, inhomOstrowskiDigitReal α (-((p₁ : ℝ) * β)) (m + j) = 0)) ∧
        ((∀ j < 2 * L + 2, inhomOstrowskiDigitReal α ((p₂ : ℝ) * β) (m + j) = 0) ∨
          (∀ j < 2 * L + 2, inhomOstrowskiDigitReal α (-((p₂ : ℝ) * β)) (m + j) = 0))) :
    GaussWindowOriginCluster α β ∧ LittlewoodPair α β := by
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr
    apply hirr (r + (⌊α⌋ : ℚ))
    push_cast; linarith [Int.fract_add_floor α]
  have hf0 : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  have hf1 : Int.fract α < 1 := Int.fract_lt_one α
  let b : ℕ → ℕ := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  -- Choose `L₀` from any `δ > 0` so `2 / 2^{L₀ / 2} ≤ δ`
  have hex_L₀ : ∀ δ > (0 : ℝ), ∃ L₀ : ℕ, 2 / (2 : ℝ) ^ (L₀ / 2) ≤ δ := by
    intro δ hδ
    let K : ℕ := Nat.ceil (2 / δ) + 1
    refine ⟨2 * K, ?_⟩
    rw [show 2 * K / 2 = K by omega]
    have hK_le_pow : (K : ℝ) ≤ (2 : ℝ) ^ K := by
      induction K with
      | zero => norm_num
      | succ s ih =>
          push_cast
          have hs_pos : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          rw [pow_succ']
          linarith
    have h2δ_lt_K : 2 / δ < (K : ℝ) := by
      dsimp [K]; push_cast; linarith [Nat.le_ceil (2 / δ)]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    rw [div_le_iff₀ hpow_pos]
    have hmul := (div_lt_iff₀ hδ).mp h2δ_lt_K
    nlinarith
  refine ⟨?_, ?_⟩
  · intro δ hδ K₀
    obtain ⟨L₀, hL₀_δ⟩ := hex_L₀ δ hδ
    obtain ⟨L, m, p₁, p₂, hLL₀, hmL, hp₁, hp₂, hcop, h2sum, hz₁, hz₂⟩ := hcoinc L₀ K₀
    let B : ℕ := m + 2 * L + 1
    have hB1 : B + 1 = m + 2 * L + 2 := by omega
    have hz₁_Icc :
        (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α ((p₁ : ℝ) * β) k = 0) ∨
          (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α (-((p₁ : ℝ) * β)) k = 0) := by
      rcases hz₁ with h1 | h2
      · refine Or.inl (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        rw [show k = m + (k - m) by omega]; exact h1 (k - m) (by omega)
      · refine Or.inr (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        rw [show k = m + (k - m) by omega]; exact h2 (k - m) (by omega)
    have hz₂_Icc :
        (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α ((p₂ : ℝ) * β) k = 0) ∨
          (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α (-((p₂ : ℝ) * β)) k = 0) := by
      rcases hz₂ with h1 | h2
      · refine Or.inl (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        rw [show k = m + (k - m) by omega]; exact h1 (k - m) (by omega)
      · refine Or.inr (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        rw [show k = m + (k - m) by omega]; exact h2 (k - m) (by omega)
    obtain ⟨hT0, hT1⟩ := critical_window_T_le_two_div_pow_pl hb m L
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (L / 2) := by positivity
    have hsum_le_inv : (p₁ : ℝ) + (p₂ : ℝ) ≤ (2 : ℝ) ^ (L / 2) / 2 := by linarith
    have hthr0 :
        ((p₁ : ℝ) + (p₂ : ℝ)) *
          ((gaussConvDen α m : ℝ) / (gaussConvDen α (m + L + 1) : ℝ) +
            (gaussConvDen α (m + L) : ℝ) / (gaussConvDen α (B + 1) : ℝ)) ≤ 1 := by
      rw [hB1]
      calc ((p₁ : ℝ) + (p₂ : ℝ)) *
              ((cfDen b m : ℝ) / (cfDen b (m + L + 1) : ℝ) +
                (cfDen b (m + L) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ))
          ≤ ((p₁ : ℝ) + (p₂ : ℝ)) * (2 / (2 : ℝ) ^ (L / 2)) :=
            mul_le_mul_of_nonneg_left hT0 (by positivity)
        _ ≤ ((2 : ℝ) ^ (L / 2) / 2) * (2 / (2 : ℝ) ^ (L / 2)) :=
            mul_le_mul_of_nonneg_right hsum_le_inv (by positivity)
        _ = 1 := by field_simp [ne_of_gt hpow_pos]
    have hthr1 :
        ((p₁ : ℝ) + (p₂ : ℝ)) *
          ((gaussConvDen α m : ℝ) / (gaussConvDen α (m + L + 1 + 1) : ℝ) +
            (gaussConvDen α (m + L + 1) : ℝ) / (gaussConvDen α (B + 1) : ℝ)) ≤ 1 := by
      rw [hB1, show m + L + 1 + 1 = m + L + 2 by omega]
      calc ((p₁ : ℝ) + (p₂ : ℝ)) *
              ((cfDen b m : ℝ) / (cfDen b (m + L + 2) : ℝ) +
                (cfDen b (m + L + 1) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ))
          ≤ ((p₁ : ℝ) + (p₂ : ℝ)) * (2 / (2 : ℝ) ^ (L / 2)) :=
            mul_le_mul_of_nonneg_left hT1 (by positivity)
        _ ≤ ((2 : ℝ) ^ (L / 2) / 2) * (2 / (2 : ℝ) ^ (L / 2)) :=
            mul_le_mul_of_nonneg_right hsum_le_inv (by positivity)
        _ = 1 := by field_simp [ne_of_gt hpow_pos]
    have hpl0 := coprime_zero_run_carry_phase_locking_and_hyperbolic_collapse
      hirr β hp₁ hp₂ hcop (Nat.le_add_right m L) (by omega : m + L ≤ B) hthr0 hz₁_Icc hz₂_Icc
    have hpl1 := coprime_zero_run_carry_phase_locking_and_hyperbolic_collapse
      hirr β hp₁ hp₂ hcop (by omega : m ≤ m + L + 1) (by omega : m + L + 1 ≤ B) hthr1 hz₁_Icc hz₂_Icc
    dsimp only at hpl0 hpl1
    have hmax_ge1 : (1 : ℝ) ≤ (max p₁ p₂ : ℝ) := by
      exact_mod_cast le_trans hp₁ (le_max_left p₁ p₂)
    have hpow_mono : (2 : ℝ) ^ (L₀ / 2) ≤ (2 : ℝ) ^ (L / 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right hLL₀)
    have hdiv_le_δ : 2 / (2 : ℝ) ^ (L / 2) ≤ δ :=
      le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_mono) hL₀_δ
    have hb0_lt_δ : nearestIntDist ((gaussConvDen α (m + L) : ℝ) * β) < δ := by
      have h1 : ((gaussConvDen α m : ℝ) / (gaussConvDen α (m + L + 1) : ℝ) +
            (gaussConvDen α (m + L) : ℝ) / (gaussConvDen α (B + 1) : ℝ)) / (max p₁ p₂ : ℝ) ≤
          2 / (2 : ℝ) ^ (L / 2) := by
        rw [hB1]
        calc ((cfDen b m : ℝ) / (cfDen b (m + L + 1) : ℝ) +
                (cfDen b (m + L) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ)) / (max p₁ p₂ : ℝ)
            ≤ ((cfDen b m : ℝ) / (cfDen b (m + L + 1) : ℝ) +
                (cfDen b (m + L) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ)) / 1 :=
              div_le_div_of_nonneg_left (by positivity) one_pos hmax_ge1
          _ ≤ 2 / (2 : ℝ) ^ (L / 2) := by rw [div_one]; exact hT0
      exact lt_of_lt_of_le hpl0.2.1 (le_trans h1 hdiv_le_δ)
    have hb1_lt_δ : nearestIntDist ((gaussConvDen α (m + L + 1) : ℝ) * β) < δ := by
      have h1 : ((gaussConvDen α m : ℝ) / (gaussConvDen α (m + L + 1 + 1) : ℝ) +
            (gaussConvDen α (m + L + 1) : ℝ) / (gaussConvDen α (B + 1) : ℝ)) / (max p₁ p₂ : ℝ) ≤
          2 / (2 : ℝ) ^ (L / 2) := by
        rw [hB1, show m + L + 1 + 1 = m + L + 2 by omega]
        calc ((cfDen b m : ℝ) / (cfDen b (m + L + 2) : ℝ) +
                (cfDen b (m + L + 1) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ)) / (max p₁ p₂ : ℝ)
            ≤ ((cfDen b m : ℝ) / (cfDen b (m + L + 2) : ℝ) +
                (cfDen b (m + L + 1) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ)) / 1 :=
              div_le_div_of_nonneg_left (by positivity) one_pos hmax_ge1
          _ ≤ 2 / (2 : ℝ) ^ (L / 2) := by rw [div_one]; exact hT1
      exact lt_of_lt_of_le hpl1.2.1 (le_trans h1 hdiv_le_δ)
    exact ⟨m + L, hmL, max_lt hb0_lt_δ hb1_lt_δ⟩
  · intro ε hε N₀
    obtain ⟨L₀, hL₀_ε⟩ := hex_L₀ ε hε
    obtain ⟨L, m, p₁, p₂, hLL₀, hmL, hp₁, hp₂, hcop, h2sum, hz₁, hz₂⟩ :=
      hcoinc (max L₀ 1) (max N₀ 1)
    let B : ℕ := m + 2 * L + 1
    have hB1 : B + 1 = m + 2 * L + 2 := by omega
    have hz₁_Icc :
        (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α ((p₁ : ℝ) * β) k = 0) ∨
          (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α (-((p₁ : ℝ) * β)) k = 0) := by
      rcases hz₁ with h1 | h2
      · refine Or.inl (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        rw [show k = m + (k - m) by omega]; exact h1 (k - m) (by omega)
      · refine Or.inr (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        rw [show k = m + (k - m) by omega]; exact h2 (k - m) (by omega)
    have hz₂_Icc :
        (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α ((p₂ : ℝ) * β) k = 0) ∨
          (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α (-((p₂ : ℝ) * β)) k = 0) := by
      rcases hz₂ with h1 | h2
      · refine Or.inl (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        rw [show k = m + (k - m) by omega]; exact h1 (k - m) (by omega)
      · refine Or.inr (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        rw [show k = m + (k - m) by omega]; exact h2 (k - m) (by omega)
    have hT0 := (critical_window_T_le_two_div_pow_pl hb m L).1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (L / 2) := by positivity
    have hsum_le_inv : (p₁ : ℝ) + (p₂ : ℝ) ≤ (2 : ℝ) ^ (L / 2) / 2 := by linarith
    have hthr0 :
        ((p₁ : ℝ) + (p₂ : ℝ)) *
          ((gaussConvDen α m : ℝ) / (gaussConvDen α (m + L + 1) : ℝ) +
            (gaussConvDen α (m + L) : ℝ) / (gaussConvDen α (B + 1) : ℝ)) ≤ 1 := by
      rw [hB1]
      calc ((p₁ : ℝ) + (p₂ : ℝ)) *
              ((cfDen b m : ℝ) / (cfDen b (m + L + 1) : ℝ) +
                (cfDen b (m + L) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ))
          ≤ ((p₁ : ℝ) + (p₂ : ℝ)) * (2 / (2 : ℝ) ^ (L / 2)) :=
            mul_le_mul_of_nonneg_left hT0 (by positivity)
        _ ≤ ((2 : ℝ) ^ (L / 2) / 2) * (2 / (2 : ℝ) ^ (L / 2)) :=
            mul_le_mul_of_nonneg_right hsum_le_inv (by positivity)
        _ = 1 := by field_simp [ne_of_gt hpow_pos]
    have hpl0 := coprime_zero_run_carry_phase_locking_and_hyperbolic_collapse
      hirr β hp₁ hp₂ hcop (Nat.le_add_right m L) (by omega : m + L ≤ B) hthr0 hz₁_Icc hz₂_Icc
    dsimp only at hpl0
    have hmax_ge1 : (1 : ℝ) ≤ (max p₁ p₂ : ℝ) := by
      exact_mod_cast le_trans hp₁ (le_max_left p₁ p₂)
    have hLL₀' : L₀ ≤ L := le_trans (le_max_left _ _) hLL₀
    have hpow_mono : (2 : ℝ) ^ (L₀ / 2) ≤ (2 : ℝ) ^ (L / 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right hLL₀')
    have hdiv_le_ε : 2 / (2 : ℝ) ^ (L / 2) ≤ ε :=
      le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_mono) hL₀_ε
    have hprod_lt_ε :
        (gaussConvDen α (m + L) : ℝ) *
            nearestIntDist ((gaussConvDen α (m + L) : ℝ) * α) *
            nearestIntDist ((gaussConvDen α (m + L) : ℝ) * β) < ε := by
      have h1 : ((gaussConvDen α m : ℝ) / (gaussConvDen α (m + L + 1) : ℝ) +
            (gaussConvDen α (m + L) : ℝ) / (gaussConvDen α (B + 1) : ℝ)) / (max p₁ p₂ : ℝ) ≤
          2 / (2 : ℝ) ^ (L / 2) := by
        rw [hB1]
        calc ((cfDen b m : ℝ) / (cfDen b (m + L + 1) : ℝ) +
                (cfDen b (m + L) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ)) / (max p₁ p₂ : ℝ)
            ≤ ((cfDen b m : ℝ) / (cfDen b (m + L + 1) : ℝ) +
                (cfDen b (m + L) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ)) / 1 :=
              div_le_div_of_nonneg_left (by positivity) one_pos hmax_ge1
          _ ≤ 2 / (2 : ℝ) ^ (L / 2) := by rw [div_one]; exact hT0
      exact lt_of_lt_of_le hpl0.2.2.2 (le_trans h1 hdiv_le_ε)
    have hQ_ge_mL : m + L ≤ gaussConvDen α (m + L) := cfDen_ge_index_pl hb (m + L)
    exact ⟨gaussConvDen α (m + L),
      le_trans (le_trans (le_max_left _ _) hmL) hQ_ge_mL,
      (cfDen_pos_pl hb (m + L)).1,
      hprod_lt_ε⟩

/-- **`η₀`-Free Range Coprime Zero-Run Mutual Exclusion on Putative Counterexamples**:
under any uniform lower bound `∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q α‖ ‖q β‖` (`η₀ > 0`), at **every**
window `[m, m + 2 L + 2)` (`N₀ ≤ m + L`) and **every** coprime pair `p₁, p₂ ≥ 1` within the
**`η₀`-free range** `2 (p₁ + p₂) ≤ 2^{⌊L / 2⌋}`, if **either**
`2 ≤ η₀ * max(p₁, p₂) * 2^{⌊L / 2⌋}` **or** `1 ≤ η₀ * max(p₁, p₂) * (p₁ + p₂)` (e.g., **any** two
coprime multipliers ≥ `1 / √η₀` regardless of how small `L` is!), then `±p₁ β` and `±p₂ β` are
**mutually excluded** from simultaneously vanishing on `[m, m + 2 L + 2)`! -/
theorem eta_free_coprime_zero_run_mutual_exclusion
    {α β η₀ : ℝ} {N₀ : ℕ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (_hη₀ : 0 < η₀)
    (hlb : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β))
    {p₁ p₂ m L : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hcop : Nat.Coprime p₁ p₂)
    (hmL : N₀ ≤ m + L)
    (hrange : 2 * ((p₁ : ℝ) + (p₂ : ℝ)) ≤ (2 : ℝ) ^ (L / 2))
    (hregime :
      2 ≤ η₀ * (max p₁ p₂ : ℝ) * (2 : ℝ) ^ (L / 2) ∨
        1 ≤ η₀ * (max p₁ p₂ : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ)))
    (hzero₁ :
      (∀ j < 2 * L + 2, inhomOstrowskiDigitReal α ((p₁ : ℝ) * β) (m + j) = 0) ∨
        (∀ j < 2 * L + 2, inhomOstrowskiDigitReal α (-((p₁ : ℝ) * β)) (m + j) = 0)) :
    ¬ ((∀ j < 2 * L + 2, inhomOstrowskiDigitReal α ((p₂ : ℝ) * β) (m + j) = 0) ∨
        (∀ j < 2 * L + 2, inhomOstrowskiDigitReal α (-((p₂ : ℝ) * β)) (m + j) = 0)) := by
  intro hzero₂
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr; apply hirr (r + (⌊α⌋ : ℚ)); push_cast; linarith [Int.fract_add_floor α]
  have hf0 : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  have hf1 : Int.fract α < 1 := Int.fract_lt_one α
  let b : ℕ → ℕ := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  let B : ℕ := m + 2 * L + 1
  have hB1 : B + 1 = m + 2 * L + 2 := by omega
  have hz₁_Icc :
      (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α ((p₁ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α (-((p₁ : ℝ) * β)) k = 0) := by
    rcases hzero₁ with h1 | h2
    · refine Or.inl (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = m + (k - m) by omega]; exact h1 (k - m) (by omega)
    · refine Or.inr (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = m + (k - m) by omega]; exact h2 (k - m) (by omega)
  have hz₂_Icc :
      (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α ((p₂ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α (-((p₂ : ℝ) * β)) k = 0) := by
    rcases hzero₂ with h1 | h2
    · refine Or.inl (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = m + (k - m) by omega]; exact h1 (k - m) (by omega)
    · refine Or.inr (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = m + (k - m) by omega]; exact h2 (k - m) (by omega)
  have hT0 := (critical_window_T_le_two_div_pow_pl hb m L).1
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (L / 2) := by positivity
  have hsum_le_inv : (p₁ : ℝ) + (p₂ : ℝ) ≤ (2 : ℝ) ^ (L / 2) / 2 := by linarith
  have hthr0 :
      ((p₁ : ℝ) + (p₂ : ℝ)) *
        ((gaussConvDen α m : ℝ) / (gaussConvDen α (m + L + 1) : ℝ) +
          (gaussConvDen α (m + L) : ℝ) / (gaussConvDen α (B + 1) : ℝ)) ≤ 1 := by
    rw [hB1]
    calc ((p₁ : ℝ) + (p₂ : ℝ)) *
            ((cfDen b m : ℝ) / (cfDen b (m + L + 1) : ℝ) +
              (cfDen b (m + L) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ))
        ≤ ((p₁ : ℝ) + (p₂ : ℝ)) * (2 / (2 : ℝ) ^ (L / 2)) :=
          mul_le_mul_of_nonneg_left hT0 (by positivity)
      _ ≤ ((2 : ℝ) ^ (L / 2) / 2) * (2 / (2 : ℝ) ^ (L / 2)) :=
          mul_le_mul_of_nonneg_right hsum_le_inv (by positivity)
      _ = 1 := by field_simp [ne_of_gt hpow_pos]
  have hpl0 := coprime_zero_run_carry_phase_locking_and_hyperbolic_collapse
    hirr β hp₁ hp₂ hcop (Nat.le_add_right m L) (by omega : m + L ≤ B) hthr0 hz₁_Icc hz₂_Icc
  dsimp only at hpl0
  have hQ_ge : N₀ ≤ gaussConvDen α (m + L) :=
    le_trans hmL (cfDen_ge_index_pl hb (m + L))
  have hη_le := hlb (gaussConvDen α (m + L)) hQ_ge (cfDen_pos_pl hb (m + L)).1
  have hη_lt := lt_of_le_of_lt hη_le hpl0.2.2.2
  have hmax_pos : (0 : ℝ) < (max p₁ p₂ : ℝ) := by
    exact_mod_cast le_trans hp₁ (le_max_left p₁ p₂)
  have hsum_pos : (0 : ℝ) < (p₁ : ℝ) + (p₂ : ℝ) := by
    have : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁
    have : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂
    linarith
  rcases hregime with hreg1 | hreg2
  · have h1 : ((gaussConvDen α m : ℝ) / (gaussConvDen α (m + L + 1) : ℝ) +
          (gaussConvDen α (m + L) : ℝ) / (gaussConvDen α (B + 1) : ℝ)) / (max p₁ p₂ : ℝ) ≤
        2 / ((max p₁ p₂ : ℝ) * (2 : ℝ) ^ (L / 2)) := by
      rw [hB1]
      calc ((cfDen b m : ℝ) / (cfDen b (m + L + 1) : ℝ) +
              (cfDen b (m + L) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ)) / (max p₁ p₂ : ℝ)
          ≤ (2 / (2 : ℝ) ^ (L / 2)) / (max p₁ p₂ : ℝ) :=
            div_le_div_of_nonneg_right hT0 (le_of_lt hmax_pos)
        _ = 2 / ((max p₁ p₂ : ℝ) * (2 : ℝ) ^ (L / 2)) := by
            rw [div_div, mul_comm]
    have hlt2 := (lt_div_iff₀ (mul_pos hmax_pos hpow_pos)).mp (lt_of_lt_of_le hη_lt h1)
    linarith
  · have hlt2 := (lt_div_iff₀ (mul_pos hmax_pos hsum_pos)).mp (lt_of_lt_of_le hη_lt hpl0.2.2.1)
    linarith

/-! ## Section 3: Self-Digit Zero-Run Forcing on `±β` Under Coprime Phase-Locking -/

/-- **Coprime Phase-Locking Forces Consecutive Zero Digits in `±β` Itself**:
for **every** `α ∈ Bad(ℝ)` (`∀ n, gaussPQ (fract α) n ≤ B_max`) and `β ∈ ℝ`, whenever coprime
multipliers `p₁, p₂ ≥ 1` (`Nat.Coprime p₁ p₂`) simultaneously exhibit zero runs on
`[m, m + 2 L + 2)` in `±p₁ β` and `±p₂ β` at the `O(1)` critical threshold
`2 (p₁ + p₂) ≤ 2^{⌊L / 2⌋}` with `8 (B_max + 1)^{r + 1} ≤ max(p₁, p₂) · 2^{⌊L / 2⌋}`
(`1 ≤ r`, `r + 1 ≤ m + L`), **either `+β` or `-β` itself** has consecutive zero base-`α`
inhomogeneous Ostrowski digits across `[m + L - r, m + L + r)`! -/
theorem coprime_phase_locking_forces_self_ostrowski_zero_run
    {α : ℝ} {B_max : ℕ} (hirr : ∀ q : ℚ, (q : ℝ) ≠ α)
    (hB : ∀ n : ℕ, gaussPQ (Int.fract α) n ≤ B_max) (β : ℝ)
    {p₁ p₂ m L r : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hcop : Nat.Coprime p₁ p₂)
    (hr : 1 ≤ r) (hrN : r + 1 ≤ m + L)
    (hthr : 2 * ((p₁ : ℝ) + (p₂ : ℝ)) ≤ (2 : ℝ) ^ (L / 2))
    (hwin_r : 8 * ((B_max : ℝ) + 1) ^ (r + 1) ≤ (max p₁ p₂ : ℝ) * (2 : ℝ) ^ (L / 2))
    (hzero₁ :
      (∀ j < 2 * L + 2, inhomOstrowskiDigitReal α ((p₁ : ℝ) * β) (m + j) = 0) ∨
        (∀ j < 2 * L + 2, inhomOstrowskiDigitReal α (-((p₁ : ℝ) * β)) (m + j) = 0))
    (hzero₂ :
      (∀ j < 2 * L + 2, inhomOstrowskiDigitReal α ((p₂ : ℝ) * β) (m + j) = 0) ∨
        (∀ j < 2 * L + 2, inhomOstrowskiDigitReal α (-((p₂ : ℝ) * β)) (m + j) = 0)) :
    (∀ k, m + L - r ≤ k → k < m + L + r → inhomOstrowskiDigitReal α β k = 0) ∨
      (∀ k, m + L - r ≤ k → k < m + L + r → inhomOstrowskiDigitReal α (-β) k = 0) := by
  have hfirr : ∀ q : ℚ, (q : ℝ) ≠ Int.fract α := by
    intro q hq; apply hirr (q + (⌊α⌋ : ℚ)); push_cast; linarith [Int.fract_add_floor α]
  have hf0 : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  have hf1 : Int.fract α < 1 := Int.fract_lt_one α
  let b : ℕ → ℕ := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  let B : ℕ := m + 2 * L + 1
  have hB1 : B + 1 = m + 2 * L + 2 := by omega
  have hz₁_Icc :
      (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α ((p₁ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α (-((p₁ : ℝ) * β)) k = 0) := by
    rcases hzero₁ with h1 | h2
    · refine Or.inl (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = m + (k - m) by omega]; exact h1 (k - m) (by omega)
    · refine Or.inr (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = m + (k - m) by omega]; exact h2 (k - m) (by omega)
  have hz₂_Icc :
      (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α ((p₂ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal α (-((p₂ : ℝ) * β)) k = 0) := by
    rcases hzero₂ with h1 | h2
    · refine Or.inl (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = m + (k - m) by omega]; exact h1 (k - m) (by omega)
    · refine Or.inr (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = m + (k - m) by omega]; exact h2 (k - m) (by omega)
  obtain ⟨hT0, hT1⟩ := critical_window_T_le_two_div_pow_pl hb m L
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (L / 2) := by positivity
  have hsum_le_inv : (p₁ : ℝ) + (p₂ : ℝ) ≤ (2 : ℝ) ^ (L / 2) / 2 := by linarith
  have hthr0 :
      ((p₁ : ℝ) + (p₂ : ℝ)) *
        ((gaussConvDen α m : ℝ) / (gaussConvDen α (m + L + 1) : ℝ) +
          (gaussConvDen α (m + L) : ℝ) / (gaussConvDen α (B + 1) : ℝ)) ≤ 1 := by
    rw [hB1]
    calc ((p₁ : ℝ) + (p₂ : ℝ)) *
            ((cfDen b m : ℝ) / (cfDen b (m + L + 1) : ℝ) +
              (cfDen b (m + L) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ))
        ≤ ((p₁ : ℝ) + (p₂ : ℝ)) * (2 / (2 : ℝ) ^ (L / 2)) :=
          mul_le_mul_of_nonneg_left hT0 (by positivity)
      _ ≤ ((2 : ℝ) ^ (L / 2) / 2) * (2 / (2 : ℝ) ^ (L / 2)) :=
          mul_le_mul_of_nonneg_right hsum_le_inv (by positivity)
      _ = 1 := by field_simp [ne_of_gt hpow_pos]
  have hthr1 :
      ((p₁ : ℝ) + (p₂ : ℝ)) *
        ((gaussConvDen α m : ℝ) / (gaussConvDen α (m + L + 1 + 1) : ℝ) +
          (gaussConvDen α (m + L + 1) : ℝ) / (gaussConvDen α (B + 1) : ℝ)) ≤ 1 := by
    rw [hB1, show m + L + 1 + 1 = m + L + 2 by omega]
    calc ((p₁ : ℝ) + (p₂ : ℝ)) *
            ((cfDen b m : ℝ) / (cfDen b (m + L + 2) : ℝ) +
              (cfDen b (m + L + 1) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ))
        ≤ ((p₁ : ℝ) + (p₂ : ℝ)) * (2 / (2 : ℝ) ^ (L / 2)) :=
          mul_le_mul_of_nonneg_left hT1 (by positivity)
      _ ≤ ((2 : ℝ) ^ (L / 2) / 2) * (2 / (2 : ℝ) ^ (L / 2)) :=
          mul_le_mul_of_nonneg_right hsum_le_inv (by positivity)
      _ = 1 := by field_simp [ne_of_gt hpow_pos]
  have hpl0 := coprime_zero_run_carry_phase_locking_and_hyperbolic_collapse
    hirr β hp₁ hp₂ hcop (Nat.le_add_right m L) (by omega : m + L ≤ B) hthr0 hz₁_Icc hz₂_Icc
  have hpl1 := coprime_zero_run_carry_phase_locking_and_hyperbolic_collapse
    hirr β hp₁ hp₂ hcop (by omega : m ≤ m + L + 1) (by omega : m + L + 1 ≤ B) hthr1 hz₁_Icc hz₂_Icc
  dsimp only at hpl0 hpl1
  have hmax_pos : (0 : ℝ) < (max p₁ p₂ : ℝ) := by
    exact_mod_cast le_trans hp₁ (le_max_left p₁ p₂)
  have hcap_le :
      2 / ((max p₁ p₂ : ℝ) * (2 : ℝ) ^ (L / 2)) ≤
        1 / (4 * ((B_max : ℝ) + 1) ^ (r + 1)) := by
    have h4_pos : (0 : ℝ) < 4 * ((B_max : ℝ) + 1) ^ (r + 1) := by positivity
    rw [div_le_div_iff₀ (mul_pos hmax_pos hpow_pos) h4_pos, one_mul]
    linarith
  have hnd0_le :
      nearestIntDist ((cfDen b (m + L) : ℝ) * β) ≤
        1 / (4 * ((B_max : ℝ) + 1) ^ (r + 1)) := by
    have h1 : ((gaussConvDen α m : ℝ) / (gaussConvDen α (m + L + 1) : ℝ) +
          (gaussConvDen α (m + L) : ℝ) / (gaussConvDen α (B + 1) : ℝ)) / (max p₁ p₂ : ℝ) ≤
        2 / ((max p₁ p₂ : ℝ) * (2 : ℝ) ^ (L / 2)) := by
      rw [hB1]
      calc ((cfDen b m : ℝ) / (cfDen b (m + L + 1) : ℝ) +
              (cfDen b (m + L) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ)) / (max p₁ p₂ : ℝ)
          ≤ (2 / (2 : ℝ) ^ (L / 2)) / (max p₁ p₂ : ℝ) :=
            div_le_div_of_nonneg_right hT0 (le_of_lt hmax_pos)
        _ = 2 / ((max p₁ p₂ : ℝ) * (2 : ℝ) ^ (L / 2)) := by rw [div_div, mul_comm]
    exact le_of_lt (lt_of_lt_of_le hpl0.2.1 (le_trans h1 hcap_le))
  have hnd1_le :
      nearestIntDist ((cfDen b (m + L + 1) : ℝ) * β) ≤
        1 / (4 * ((B_max : ℝ) + 1) ^ (r + 1)) := by
    have h1 : ((gaussConvDen α m : ℝ) / (gaussConvDen α (m + L + 1 + 1) : ℝ) +
          (gaussConvDen α (m + L + 1) : ℝ) / (gaussConvDen α (B + 1) : ℝ)) / (max p₁ p₂ : ℝ) ≤
        2 / ((max p₁ p₂ : ℝ) * (2 : ℝ) ^ (L / 2)) := by
      rw [hB1, show m + L + 1 + 1 = m + L + 2 by omega]
      calc ((cfDen b m : ℝ) / (cfDen b (m + L + 2) : ℝ) +
              (cfDen b (m + L + 1) : ℝ) / (cfDen b (m + 2 * L + 2) : ℝ)) / (max p₁ p₂ : ℝ)
          ≤ (2 / (2 : ℝ) ^ (L / 2)) / (max p₁ p₂ : ℝ) :=
            div_le_div_of_nonneg_right hT1 (le_of_lt hmax_pos)
        _ = 2 / ((max p₁ p₂ : ℝ) * (2 : ℝ) ^ (L / 2)) := by rw [div_div, mul_comm]
    exact le_of_lt (lt_of_lt_of_le hpl1.2.1 (le_trans h1 hcap_le))
  exact twoSided_zero_run_of_small_convergent_window hb hB β hr hrN (max_le hnd0_le hnd1_le)

/-! ## Section 4: Metallic & `√(a² + 1)` Subquadratic `p^{3/2}` Bounds, Cubic `O(p³)` Ceilings, and `(√2, √3)` Critical `O(1)` Pell-Unit Criterion -/

/-- Dominant metallic characteristic root `λ_c = (c + √(c² + 4)) / 2` (`c ≥ 1`), equal to the
golden ratio `(1 + √5) / 2` at `c = 1`, `1 + √2` at `c = 2`, and `a + √(a² + 1)` at `c = 2 a`. -/
noncomputable def metallicRoot (c : ℕ) : ℝ :=
  ((c : ℝ) + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2

private lemma metallicRoot_spec {c : ℕ} (hc : 1 ≤ c) :
    1 < metallicRoot c ∧
      (c : ℝ) < metallicRoot c ∧
      metallicRoot c < (c : ℝ) + 1 ∧
      metallicRoot c / 2 ≤ (c : ℝ) ∧
      metallicRoot c ^ 2 = (c : ℝ) * metallicRoot c + 1 := by
  have hc_r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hsq_gt_c : (c : ℝ) < Real.sqrt ((c : ℝ) ^ 2 + 4) := by
    conv_lhs => rw [show (c : ℝ) = Real.sqrt ((c : ℝ) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hsq_lt_c2 : Real.sqrt ((c : ℝ) ^ 2 + 4) < (c : ℝ) + 2 := by
    rw [show (c : ℝ) + 2 = Real.sqrt (((c : ℝ) + 2) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hsq_le_3c : Real.sqrt ((c : ℝ) ^ 2 + 4) ≤ 3 * (c : ℝ) := by
    rw [show 3 * (c : ℝ) = Real.sqrt ((3 * (c : ℝ)) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hquad : metallicRoot c ^ 2 = (c : ℝ) * metallicRoot c + 1 := by
    dsimp [metallicRoot]
    have hs : Real.sqrt ((c : ℝ) ^ 2 + 4) ^ 2 = (c : ℝ) ^ 2 + 4 :=
      Real.sq_sqrt (by positivity)
    calc (((c : ℝ) + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2) ^ 2
        = ((c : ℝ) ^ 2 + 2 * (c : ℝ) * Real.sqrt ((c : ℝ) ^ 2 + 4) +
            Real.sqrt ((c : ℝ) ^ 2 + 4) ^ 2) / 4 := by ring
      _ = ((c : ℝ) ^ 2 + 2 * (c : ℝ) * Real.sqrt ((c : ℝ) ^ 2 + 4) + ((c : ℝ) ^ 2 + 4)) / 4 := by
          rw [hs]
      _ = (c : ℝ) * (((c : ℝ) + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2) + 1 := by ring
  dsimp [metallicRoot]
  exact ⟨by linarith, by linarith, by linarith, by linarith, hquad⟩

/-- **Universal Metallic Continuant Geometric Sandwich**:
for **every** constant partial quotient `c ≥ 1` (`c = 1` Fibonacci / golden ratio, `c = 2` Pell /
`1 + √2`, `c = 2 a` for `√(a² + 1)`) and every `m : ℕ`,
`(metallicRoot c)^m / 2 ≤ cfDen (fun _ => c) m ≤ (metallicRoot c)^m`. -/
theorem cfDen_const_metallic_geometric_sandwich {c : ℕ} (hc : 1 ≤ c) (m : ℕ) :
    metallicRoot c ^ m / 2 ≤ (cfDen (fun _ => c) m : ℝ) ∧
      (cfDen (fun _ => c) m : ℝ) ≤ metallicRoot c ^ m := by
  let lam := metallicRoot c
  obtain ⟨_, hc_lt, _, hhalf_le, hquad⟩ := metallicRoot_spec hc
  suffices hpair :
      ∀ k : ℕ,
        (lam ^ k / 2 ≤ (cfDen (fun _ => c) k : ℝ) ∧ (cfDen (fun _ => c) k : ℝ) ≤ lam ^ k) ∧
          (lam ^ (k + 1) / 2 ≤ (cfDen (fun _ => c) (k + 1) : ℝ) ∧
            (cfDen (fun _ => c) (k + 1) : ℝ) ≤ lam ^ (k + 1)) from
    (hpair m).1
  intro k
  induction k with
  | zero =>
      dsimp [cfDen, lam]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
  | succ s ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : (cfDen (fun _ => c) (s + 2) : ℝ) =
          (c : ℝ) * (cfDen (fun _ => c) (s + 1) : ℝ) + (cfDen (fun _ => c) s : ℝ) := by
        have hr : cfDen (fun _ => c) (s + 2) =
            c * cfDen (fun _ => c) (s + 1) + cfDen (fun _ => c) s := rfl
        exact_mod_cast hr
      have hlam_rec : lam ^ (s + 2) = (c : ℝ) * lam ^ (s + 1) + lam ^ s := by
        calc lam ^ (s + 2) = lam ^ s * lam ^ 2 := by ring
          _ = lam ^ s * ((c : ℝ) * lam + 1) := by rw [hquad]
          _ = (c : ℝ) * lam ^ (s + 1) + lam ^ s := by ring
      rw [show s + 1 + 1 = s + 2 by omega, hrec, hlam_rec]
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have hlo1 : (c : ℝ) * (lam ^ (s + 1) / 2) ≤ (c : ℝ) * (cfDen (fun _ => c) (s + 1) : ℝ) :=
        mul_le_mul_of_nonneg_left ih.2.1 hc_nn
      have hhi1 : (c : ℝ) * (cfDen (fun _ => c) (s + 1) : ℝ) ≤ (c : ℝ) * lam ^ (s + 1) :=
        mul_le_mul_of_nonneg_left ih.2.2 hc_nn
      exact ⟨by linarith [ih.1.1], by linarith [ih.1.2]⟩

/-- **Subquadratic `p^{3/2}` Single-Multiplier Zero-Run Bound Across All Metallic Irrationals**:
for **every** `α ∈ ℝ \ ℚ` with constant continued fraction `gaussPQ (fract α) = fun _ => c` (`c ≥ 1`),
every `β ∈ ℝ`, and every `p ≥ 1`, `A ≥ 1`, `L ≥ 1` with `2 * (c + 1) * p ≤ (metallicRoot c)^L`,
whenever `±p β` vanishes on `[A, A + L)` in base `α`, there exists `Q_A(α) ≤ q < Q_{A + L}(α)` with
`q · ‖q α‖ · ‖q β‖ < 384 (c + 1)² · p √p / √((metallicRoot c)^L)`! -/
theorem metallic_subquadratic_p_three_halves_zero_run_bound
    {α : ℝ} {c : ℕ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (hc : 1 ≤ c)
    (hconst : gaussPQ (Int.fract α) = fun _ => c) (β : ℝ)
    {p A L : ℕ} (hp : 1 ≤ p) (hA : 1 ≤ A) (hL : 1 ≤ L)
    (hpL : 2 * ((c : ℝ) + 1) * (p : ℝ) ≤ metallicRoot c ^ L)
    (hzero :
      (∀ j < L, inhomOstrowskiDigitReal α ((p : ℝ) * β) (A + j) = 0) ∨
        (∀ j < L, inhomOstrowskiDigitReal α (-((p : ℝ) * β)) (A + j) = 0)) :
    ∃ q : ℕ,
      gaussConvDen α A ≤ q ∧ q < gaussConvDen α (A + L) ∧
        (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) <
          384 * ((c : ℝ) + 1) ^ 2 * (p : ℝ) * Real.sqrt (p : ℝ) /
            Real.sqrt (metallicRoot c ^ L) := by
  let b := gaussPQ (Int.fract α)
  let lam := metallicRoot c
  obtain ⟨hlam_gt1, _, hlam_lt_c1, _, _⟩ := metallicRoot_spec hc
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt1
  -- Minimal `W ≥ 1` with `p < cfDen (fun _ => c) W`
  have hex_W : ∃ w : ℕ, 1 ≤ w ∧ p < cfDen (fun _ => c) w := by
    refine ⟨p + 1, by omega, ?_⟩
    exact lt_of_lt_of_le (Nat.lt_succ_self p)
      (cfDen_ge_index_pl (b := fun _ => c) (fun _ => hc) (p + 1))
  classical
  let W : ℕ := Nat.find hex_W
  have hW_spec := Nat.find_spec hex_W
  have hW1 : 1 ≤ W := hW_spec.1
  have hp_lt_QW : p < cfDen (fun _ => c) W := hW_spec.2
  have hlamW_le : lam ^ W ≤ 2 * ((c : ℝ) + 1) * (p : ℝ) := by
    have hp_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    by_cases hW_eq1 : W = 1
    · rw [hW_eq1, pow_one]
      have h1 : lam ≤ (c : ℝ) + 1 := le_of_lt hlam_lt_c1
      have h2 : (c : ℝ) + 1 ≤ 2 * ((c : ℝ) + 1) * (p : ℝ) := by
        have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
        nlinarith
      exact le_trans h1 h2
    · have hnot_prev : ¬ (1 ≤ W - 1 ∧ p < cfDen (fun _ => c) (W - 1)) :=
        Nat.find_min hex_W (by omega : W - 1 < W)
      have hQW1_le_p : cfDen (fun _ => c) (W - 1) ≤ p := by
        by_contra hgt; exact hnot_prev ⟨by omega, by omega⟩
      have hQW1_r : (cfDen (fun _ => c) (W - 1) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hQW1_le_p
      have hlo := (cfDen_const_metallic_geometric_sandwich hc (W - 1)).1
      have hW_pow : lam ^ W = lam * lam ^ (W - 1) := by
        conv_lhs => rw [show W = (W - 1) + 1 by omega]
        rw [pow_succ']
      have hlamW1_pos : 0 ≤ lam ^ (W - 1) := by positivity
      nlinarith
  have hW_le_L : W ≤ L := by
    by_contra hgt
    have hpow_lt : lam ^ L < lam ^ W := pow_lt_pow_right₀ hlam_gt1 (by omega : L < W)
    linarith
  let M : ℕ := (L - W) / 2
  let u : ℕ := A + M
  let B : ℕ := A + L - 1
  have hAu : A ≤ u := Nat.le_add_right A M
  have hUB : u + W - 1 ≤ B := by omega
  have hB1 : B + 1 = A + L := by omega
  have hshift_b : cfShift b u = fun _ => c := by
    ext n; dsimp [cfShift, b]; rw [hconst]
  have hp_lt_shift : p < cfDen (cfShift b u) W := by rwa [hshift_b]
  have hzero_Icc :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α ((p : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α (-((p : ℝ) * β)) k = 0) := by
    rcases hzero with hz1 | hz2
    · refine Or.inl (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = A + (k - A) by omega]; exact hz1 (k - A) (by omega)
    · refine Or.inr (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = A + (k - A) by omega]; exact hz2 (k - A) (by omega)
  obtain ⟨q, hq_lo, hq_hi, _, _, hprod⟩ :=
    universal_subquadratic_carry_cancellation_zero_run_bound
      hirr β hp hA hAu hW1 hUB hp_lt_shift hzero_Icc
  have hb_ge1 : ∀ n, 1 ≤ b n := by dsimp [b]; rw [hconst]; intro _; exact hc
  have hQA_le_Qu : cfDen b A ≤ cfDen b u := cfDen_mono_pl hb_ge1 hAu
  have hQuW_le_QAL : cfDen b (u + W) ≤ cfDen b (A + L) :=
    cfDen_mono_pl hb_ge1 (by omega : u + W ≤ A + L)
  have hQu_pos : (0 : ℝ) < (cfDen b u : ℝ) := (cfDen_pos_pl hb_ge1 u).2
  have hQB1_pos : (0 : ℝ) < (cfDen b (B + 1) : ℝ) := (cfDen_pos_pl hb_ge1 (B + 1)).2
  have hbc : b = fun _ => c := hconst
  have hrat1 : (cfDen b (u + W) : ℝ) / (cfDen b u : ℝ) ≤ 4 * ((c : ℝ) + 1) * (p : ℝ) := by
    rw [div_le_iff₀ hQu_pos, hbc]
    have hhi := (cfDen_const_metallic_geometric_sandwich hc (u + W)).2
    have hlo := (cfDen_const_metallic_geometric_sandwich hc u).1
    have hlamu_pos : 0 < lam ^ u := by positivity
    calc (cfDen (fun _ => c) (u + W) : ℝ)
        ≤ lam ^ (u + W) := hhi
      _ = lam ^ u * lam ^ W := pow_add lam u W
      _ ≤ lam ^ u * (2 * ((c : ℝ) + 1) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hlamW_le (le_of_lt hlamu_pos)
      _ = 4 * ((c : ℝ) + 1) * (p : ℝ) * (lam ^ u / 2) := by ring
      _ ≤ 4 * ((c : ℝ) + 1) * (p : ℝ) * (cfDen (fun _ => c) u : ℝ) :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
  have hrat2 : (cfDen b A : ℝ) / (cfDen b u : ℝ) ≤ 2 / lam ^ M := by
    rw [hbc, div_le_div_iff₀ (by rw [← hbc]; exact hQu_pos) (by positivity)]
    have hhi := (cfDen_const_metallic_geometric_sandwich hc A).2
    have hlo := (cfDen_const_metallic_geometric_sandwich hc u).1
    have hlamM_pos : 0 < lam ^ M := by positivity
    calc (cfDen (fun _ => c) A : ℝ) * lam ^ M
        ≤ lam ^ A * lam ^ M := mul_le_mul_of_nonneg_right hhi (le_of_lt hlamM_pos)
      _ = 2 * (lam ^ u / 2) := by rw [← pow_add lam A M]; ring
      _ ≤ 2 * (cfDen (fun _ => c) u : ℝ) := mul_le_mul_of_nonneg_left hlo two_pos.le
  have hrat3 : (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ) ≤ 2 / lam ^ M := by
    rw [hB1, hbc, div_le_div_iff₀ (by rw [← hbc, ← hB1]; exact hQB1_pos) (by positivity)]
    have hhi := (cfDen_const_metallic_geometric_sandwich hc (u + W)).2
    have hlo := (cfDen_const_metallic_geometric_sandwich hc (A + L)).1
    have hpow_le : lam ^ (u + W) * lam ^ M ≤ lam ^ (A + L) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (le_of_lt hlam_gt1) (by omega : u + W + M ≤ A + L)
    have hlamM_pos : 0 < lam ^ M := by positivity
    calc (cfDen (fun _ => c) (u + W) : ℝ) * lam ^ M
        ≤ lam ^ (u + W) * lam ^ M := mul_le_mul_of_nonneg_right hhi (le_of_lt hlamM_pos)
      _ ≤ lam ^ (A + L) := hpow_le
      _ = 2 * (lam ^ (A + L) / 2) := by ring
      _ ≤ 2 * (cfDen (fun _ => c) (A + L) : ℝ) := mul_le_mul_of_nonneg_left hlo two_pos.le
  -- Bound `1 / lam^M < 2 * (c + 1) * √p / √(lam^L)` via `lam * lam^W ≤ 2 (c + 1)² p < 4 (c + 1)² p`
  have hinv_lamM :
      1 / lam ^ M < 2 * ((c : ℝ) + 1) * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L) := by
    have hlamM_pos : 0 < lam ^ M := by positivity
    have hsqrtL_pos : 0 < Real.sqrt (lam ^ L) := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_div_iff₀ hlamM_pos hsqrtL_pos, one_mul]
    have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hc1_pos : (0 : ℝ) < (c : ℝ) + 1 := by positivity
    have hpow_L_le : lam ^ L ≤ lam ^ (W + 2 * M + 1) :=
      pow_le_pow_right₀ (le_of_lt hlam_gt1) (by omega : L ≤ W + 2 * M + 1)
    have hsq_lt : lam ^ L < (2 * ((c : ℝ) + 1) * Real.sqrt (p : ℝ) * lam ^ M) ^ 2 := by
      have h1 : lam * lam ^ W ≤ 2 * ((c : ℝ) + 1) ^ 2 * (p : ℝ) := by
        calc lam * lam ^ W ≤ ((c : ℝ) + 1) * (2 * ((c : ℝ) + 1) * (p : ℝ)) :=
              mul_le_mul (le_of_lt hlam_lt_c1) hlamW_le (by positivity) (le_of_lt hc1_pos)
          _ = 2 * ((c : ℝ) + 1) ^ 2 * (p : ℝ) := by ring
      have h2 : 2 * ((c : ℝ) + 1) ^ 2 * (p : ℝ) < 4 * ((c : ℝ) + 1) ^ 2 * (p : ℝ) := by
        have : 0 < ((c : ℝ) + 1) ^ 2 * (p : ℝ) := by positivity
        linarith
      have h3 :
          (2 * ((c : ℝ) + 1) * Real.sqrt (p : ℝ) * lam ^ M) ^ 2 =
            (4 * ((c : ℝ) + 1) ^ 2 * (p : ℝ)) * (lam ^ M) ^ 2 := by
        calc (2 * ((c : ℝ) + 1) * Real.sqrt (p : ℝ) * lam ^ M) ^ 2
            = 4 * ((c : ℝ) + 1) ^ 2 * Real.sqrt (p : ℝ) ^ 2 * (lam ^ M) ^ 2 := by ring
          _ = (4 * ((c : ℝ) + 1) ^ 2 * (p : ℝ)) * (lam ^ M) ^ 2 := by
              rw [Real.sq_sqrt (le_of_lt hp_pos_r)]
      rw [h3]
      have hlamM2_pos : 0 < (lam ^ M) ^ 2 := by positivity
      calc lam ^ L ≤ lam ^ (W + 2 * M + 1) := hpow_L_le
        _ = (lam * lam ^ W) * (lam ^ M) ^ 2 := by ring
        _ ≤ (2 * ((c : ℝ) + 1) ^ 2 * (p : ℝ)) * (lam ^ M) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hlamM2_pos)
        _ < (4 * ((c : ℝ) + 1) ^ 2 * (p : ℝ)) * (lam ^ M) ^ 2 :=
            mul_lt_mul_of_pos_right h2 hlamM2_pos
    have hrhs_pos : 0 < 2 * ((c : ℝ) + 1) * Real.sqrt (p : ℝ) * lam ^ M := by positivity
    calc Real.sqrt (lam ^ L)
        < Real.sqrt ((2 * ((c : ℝ) + 1) * Real.sqrt (p : ℝ) * lam ^ M) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq_lt
      _ = 2 * ((c : ℝ) + 1) * Real.sqrt (p : ℝ) * lam ^ M :=
          Real.sqrt_sq (le_of_lt hrhs_pos)
  refine ⟨q, le_trans hQA_le_Qu hq_lo, lt_of_lt_of_le hq_hi hQuW_le_QAL, ?_⟩
  have hsum_rat :
      (cfDen b A : ℝ) / (cfDen b u : ℝ) +
          (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ) <
        8 * ((c : ℝ) + 1) * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L) := by
    have hlt4 : 4 * (1 / lam ^ M) <
        4 * (2 * ((c : ℝ) + 1) * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L)) :=
      mul_lt_mul_of_pos_left hinv_lamM (by norm_num)
    linarith [show 2 / lam ^ M + 2 / lam ^ M = 4 * (1 / lam ^ M) by ring,
      show 4 * (2 * ((c : ℝ) + 1) * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L)) =
        8 * ((c : ℝ) + 1) * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L) by ring]
  have h12_rat1 : 12 * (cfDen b (u + W) : ℝ) / (cfDen b u : ℝ) ≤
      48 * ((c : ℝ) + 1) * (p : ℝ) := by
    linarith [show 12 * (cfDen b (u + W) : ℝ) / (cfDen b u : ℝ) =
      12 * ((cfDen b (u + W) : ℝ) / (cfDen b u : ℝ)) by ring]
  have h48_pos : 0 < 48 * ((c : ℝ) + 1) * (p : ℝ) := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    positivity
  have hsum_pos :
      0 < (cfDen b A : ℝ) / (cfDen b u : ℝ) +
        (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ) := by
    have := (cfDen_pos_pl hb_ge1 A).2
    have := (cfDen_pos_pl hb_ge1 (u + W)).2
    positivity
  calc (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)
      < (12 * (cfDen b (u + W) : ℝ) / (cfDen b u : ℝ)) *
          ((cfDen b A : ℝ) / (cfDen b u : ℝ) +
            (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ)) := hprod
    _ ≤ (48 * ((c : ℝ) + 1) * (p : ℝ)) *
          ((cfDen b A : ℝ) / (cfDen b u : ℝ) +
            (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_right h12_rat1 (le_of_lt hsum_pos)
    _ < (48 * ((c : ℝ) + 1) * (p : ℝ)) *
          (8 * ((c : ℝ) + 1) * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L)) :=
        mul_lt_mul_of_pos_left hsum_rat h48_pos
    _ = 384 * ((c : ℝ) + 1) ^ 2 * (p : ℝ) * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L) := by ring

/-- **Unconditional Cubic Zero-Run Ceiling `η₀² λ_c^L < 147456 (c + 1)⁴ p³` Across All Metallic
Irrationals (`φ = (1 + √5)/2`, `√2`, and Every `√(a² + 1)`)**:
under any uniform lower bound `∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q α‖ ‖q β‖` (`η₀ > 0`), for **every**
`p ≥ 1`, `A ≥ max 1 N₀`, and `L ≥ 1` (with **zero** side condition on `p` vs `L`), if `±p β`
vanishes on `[A, A + L)` in base `α` (`gaussPQ (fract α) = fun _ => c`, `c ≥ 1`), then
`η₀ ^ 2 * (metallicRoot c) ^ L < 147456 * ((c : ℝ) + 1) ^ 4 * (p : ℝ) ^ 3`! -/
theorem metallic_cubic_ostrowski_zero_run_ceiling_of_lower_bound
    {α β η₀ : ℝ} {c N₀ : ℕ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (hc : 1 ≤ c)
    (hconst : gaussPQ (Int.fract α) = fun _ => c) (hη₀ : 0 < η₀)
    (hlb : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β))
    {p A L : ℕ} (hp : 1 ≤ p) (hA1 : 1 ≤ A) (hAN₀ : N₀ ≤ A) (hL : 1 ≤ L)
    (hzero :
      (∀ j < L, inhomOstrowskiDigitReal α ((p : ℝ) * β) (A + j) = 0) ∨
        (∀ j < L, inhomOstrowskiDigitReal α (-((p : ℝ) * β)) (A + j) = 0)) :
    η₀ ^ 2 * metallicRoot c ^ L < 147456 * ((c : ℝ) + 1) ^ 4 * (p : ℝ) ^ 3 := by
  let lam := metallicRoot c
  have hlam_pos : 0 < lam := lt_trans zero_lt_one (metallicRoot_spec hc).1
  let b := gaussPQ (Int.fract α)
  have hb_ge1 : ∀ n, 1 ≤ b n := by dsimp [b]; rw [hconst]; intro _; exact hc
  have hQA_ge_A : A ≤ gaussConvDen α A := cfDen_ge_index_pl hb_ge1 A
  by_cases hpL : 2 * ((c : ℝ) + 1) * (p : ℝ) ≤ lam ^ L
  · obtain ⟨q, hq_ge_QA, _, hprod⟩ :=
      metallic_subquadratic_p_three_halves_zero_run_bound hirr hc hconst β hp hA1 hL hpL hzero
    have hq_ge_N0 : N₀ ≤ q := le_trans hAN₀ (le_trans hQA_ge_A hq_ge_QA)
    have hq_ge_1 : 1 ≤ q := le_trans hA1 (le_trans hQA_ge_A hq_ge_QA)
    have hη_lt := lt_of_le_of_lt (hlb q hq_ge_N0 hq_ge_1) hprod
    have hsqrtL_pos : 0 < Real.sqrt (lam ^ L) := Real.sqrt_pos.mpr (by positivity)
    have hmul_lt := (lt_div_iff₀ hsqrtL_pos).mp hη_lt
    have hsq_lt := pow_lt_pow_left₀ hmul_lt (by positivity) (by norm_num : 2 ≠ 0)
    have hlhs_sq : (η₀ * Real.sqrt (lam ^ L)) ^ 2 = η₀ ^ 2 * lam ^ L := by
      calc (η₀ * Real.sqrt (lam ^ L)) ^ 2 = η₀ ^ 2 * Real.sqrt (lam ^ L) ^ 2 := by ring
        _ = η₀ ^ 2 * lam ^ L := by rw [Real.sq_sqrt (by positivity)]
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hrhs_sq :
        (384 * ((c : ℝ) + 1) ^ 2 * (p : ℝ) * Real.sqrt (p : ℝ)) ^ 2 =
          147456 * ((c : ℝ) + 1) ^ 4 * (p : ℝ) ^ 3 := by
      calc (384 * ((c : ℝ) + 1) ^ 2 * (p : ℝ) * Real.sqrt (p : ℝ)) ^ 2
          = 147456 * ((c : ℝ) + 1) ^ 4 * (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) ^ 2 := by ring
        _ = 147456 * ((c : ℝ) + 1) ^ 4 * (p : ℝ) ^ 3 := by rw [Real.sq_sqrt hp_nn]; ring
    rw [hlhs_sq, hrhs_sq] at hsq_lt
    exact hsq_lt
  · push Not at hpL
    let Q_A : ℕ := gaussConvDen α A
    have hQA_ndα : (Q_A : ℝ) * nearestIntDist ((Q_A : ℝ) * α) < 1 :=
      convergent_alpha_product_lt_one_pl hirr A
    have hndβ_le1 : nearestIntDist ((Q_A : ℝ) * β) ≤ 1 := by
      have h1 := nearestIntDist_le_abs_sub_int ((Q_A : ℝ) * β) ⌊(Q_A : ℝ) * β⌋
      have hfl1 := Int.floor_le ((Q_A : ℝ) * β)
      have hfl2 := Int.lt_floor_add_one ((Q_A : ℝ) * β)
      rw [abs_of_nonneg (by linarith)] at h1
      linarith
    have hη_le1 : η₀ ≤ 1 := by
      have hge := hlb Q_A (le_trans hAN₀ hQA_ge_A) (le_trans hA1 hQA_ge_A)
      have hndβ_nn : 0 ≤ nearestIntDist ((Q_A : ℝ) * β) := by
        dsimp [nearestIntDist]; exact abs_nonneg _
      have h1 : (Q_A : ℝ) * nearestIntDist ((Q_A : ℝ) * α) * nearestIntDist ((Q_A : ℝ) * β) ≤ 1 := by
        nlinarith
      linarith
    have hη2_le1 : η₀ ^ 2 ≤ 1 := by nlinarith
    have hp1_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hc1_ge1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      linarith
    have hp_le_p3 : (p : ℝ) ≤ (p : ℝ) ^ 3 := le_self_pow₀ hp1_r (by norm_num)
    have hc1_le_pow4 : (c : ℝ) + 1 ≤ ((c : ℝ) + 1) ^ 4 := le_self_pow₀ hc1_ge1 (by norm_num)
    have hlamL_pos : 0 < lam ^ L := by positivity
    calc η₀ ^ 2 * lam ^ L ≤ 1 * lam ^ L :=
          mul_le_mul_of_nonneg_right hη2_le1 (le_of_lt hlamL_pos)
      _ < 2 * ((c : ℝ) + 1) * (p : ℝ) := by rw [one_mul]; exact hpL
      _ ≤ 2 * ((c : ℝ) + 1) ^ 4 * (p : ℝ) ^ 3 := by
          have : ((c : ℝ) + 1) * (p : ℝ) ≤ ((c : ℝ) + 1) ^ 4 * (p : ℝ) ^ 3 :=
            mul_le_mul hc1_le_pow4 hp_le_p3 (by positivity) (by positivity)
          linarith
      _ ≤ 147456 * ((c : ℝ) + 1) ^ 4 * (p : ℝ) ^ 3 := by
          have : 0 ≤ ((c : ℝ) + 1) ^ 4 * (p : ℝ) ^ 3 := by positivity
          linarith

/-- **Subcubic Zero-Run Littlewood Criterion for the Entire `√(a² + 1)` Quadratic Family**:
for **every** integer `a ≥ 1` (`√(a² + 1)` with fundamental unit `a + √(a² + 1)`) and **every**
`β ∈ ℝ`, if for every `δ > 0` and `N₀ : ℕ` there exist `p ≥ 1`, `A ≥ max 1 N₀`, and `L ≥ 1` with
`(p : ℝ) ^ 3 < δ * (a + √(a² + 1)) ^ L` such that `±p β` vanishes on `[A, A + L)` in base
`√(a² + 1)`, then `LittlewoodPair (Real.sqrt ((a : ℝ) ^ 2 + 1)) β` holds unconditionally! -/
theorem littlewoodPair_sqrt_sq_add_one_of_subcubic_ostrowski_zero_runs
    {a : ℕ} (ha : 1 ≤ a) {β : ℝ}
    (hsub : ∀ δ > (0 : ℝ), ∀ N₀ : ℕ,
      ∃ (p A L : ℕ), 1 ≤ p ∧ 1 ≤ A ∧ N₀ ≤ A ∧ 1 ≤ L ∧
        (p : ℝ) ^ 3 < δ * ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 1)) ^ L ∧
        ((∀ j < L, inhomOstrowskiDigitReal (Real.sqrt ((a : ℝ) ^ 2 + 1))
            ((p : ℝ) * β) (A + j) = 0) ∨
          (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt ((a : ℝ) ^ 2 + 1))
            (-((p : ℝ) * β)) (A + j) = 0))) :
    LittlewoodPair (Real.sqrt ((a : ℝ) ^ 2 + 1)) β := by
  let α : ℝ := Real.sqrt ((a : ℝ) ^ 2 + 1)
  have hconst : gaussPQ (Int.fract α) = fun _ => 2 * a := by
    funext n
    have h1 := gaussPQ_fract_sqrt_sq_add_one ha n
    simpa [α, show ((a ^ 2 + 1 : ℕ) : ℝ) = (a : ℝ) ^ 2 + 1 by push_cast; ring] using h1
  -- Irrationality of `√(a² + 1)` (`a < √(a² + 1) < a + 1`, so no integer/rational square equals `a² + 1`)
  have hirr : ∀ r : ℚ, (r : ℝ) ≠ α := by
    intro r hr
    have hsq : (r : ℝ) ^ 2 = (a : ℝ) ^ 2 + 1 := by
      rw [hr]; exact Real.sq_sqrt (by positivity)
    have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
    rw [Rat.cast_def r, div_pow] at hsq
    have hmul : (r.num : ℝ) ^ 2 = ((a : ℝ) ^ 2 + 1) * (r.den : ℝ) ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 (ne_of_gt hden_pos))).mp hsq
    have hz : r.num ^ 2 = ((a : ℤ) ^ 2 + 1) * (r.den : ℤ) ^ 2 := by exact_mod_cast hmul
    have hnat : r.num.natAbs ^ 2 = (a ^ 2 + 1) * r.den ^ 2 := by
      have h1 : ((r.num.natAbs ^ 2 : ℕ) : ℤ) = r.num ^ 2 := by push_cast; exact sq_abs r.num
      have h2 : (((a ^ 2 + 1) * r.den ^ 2 : ℕ) : ℤ) = ((a : ℤ) ^ 2 + 1) * (r.den : ℤ) ^ 2 := by
        push_cast; ring
      omega
    -- `r.den ∣ r.num.natAbs` since `gcd(r.num.natAbs, r.den) = 1` and `r.den^2 ∣ r.num.natAbs^2`
    have hcop_sq : Nat.Coprime (r.num.natAbs ^ 2) (r.den ^ 2) := r.reduced.pow 2 2
    have hdvd_sq : r.den ^ 2 ∣ r.num.natAbs ^ 2 := ⟨a ^ 2 + 1, by linarith⟩
    have hden_sq_eq1 : r.den ^ 2 = 1 := by
      have hg := Nat.dvd_gcd hdvd_sq (dvd_refl (r.den ^ 2))
      rw [hcop_sq.gcd_eq_one] at hg
      exact Nat.eq_one_of_dvd_one hg
    rw [hden_sq_eq1, mul_one] at hnat
    -- Now `r.num.natAbs ^ 2 = a ^ 2 + 1`, impossible for `a ≥ 1` (`a < r.num.natAbs < a + 1`)!
    have hgt : a < r.num.natAbs := by
      by_contra hle; push Not at hle
      have := Nat.mul_le_mul hle hle
      nlinarith
    have hlt : r.num.natAbs < a + 1 := by
      by_contra hge; push Not at hge
      have := Nat.mul_le_mul hge hge
      nlinarith
    omega
  have hroot_eq : metallicRoot (2 * a) = (a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 1) := by
    dsimp [metallicRoot]
    push_cast
    have h4 : (2 * (a : ℝ)) ^ 2 + 4 = (2 : ℝ) ^ 2 * ((a : ℝ) ^ 2 + 1) := by ring
    rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  by_contra hnot
  dsimp [LittlewoodPair] at hnot
  push Not at hnot
  obtain ⟨η₀, hη₀, N₀, hlb⟩ := hnot
  let C_a : ℝ := 147456 * (((2 * a : ℕ) : ℝ) + 1) ^ 4
  have hCa_pos : 0 < C_a := by dsimp [C_a]; positivity
  obtain ⟨p, A, L, hp, hA1, hAN₀, hL, hp3_lt, hzero⟩ :=
    hsub (η₀ ^ 2 / C_a) (div_pos (pow_pos hη₀ 2) hCa_pos) N₀
  have hceil := metallic_cubic_ostrowski_zero_run_ceiling_of_lower_bound
    hirr (by omega : 1 ≤ 2 * a) hconst hη₀ hlb hp hA1 hAN₀ hL hzero
  rw [hroot_eq] at hceil
  have hmul : C_a * (p : ℝ) ^ 3 < η₀ ^ 2 * ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 1)) ^ L := by
    have h1 := (lt_div_iff₀ hCa_pos).mp (by
      calc (p : ℝ) ^ 3 < (η₀ ^ 2 / C_a) * ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 1)) ^ L := hp3_lt
        _ = (η₀ ^ 2 * ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 1)) ^ L) / C_a := by ring)
    linarith
  dsimp [C_a] at hmul
  linarith

/-- **`O(1)` Critical-Threshold Consecutive Pell-Unit `(2 + √3)^r` Criterion for `(√2, √3)`**:
if for every `L₀, N₀ : ℕ` there exist `L ≥ L₀`, `m : ℕ` (`N₀ ≤ m + L`), and `r ≥ 1` satisfying the
**`δ`-independent `O(1)` base-`(1 + √2)` threshold** `8 * (2 + √3)^{r + 1} ≤ (1 + √2)^L` such that
consecutive `ℤ[√3]×` Pell-unit powers `±(2 + √3)^r` and `±(2 + √3)^{r + 1}` both exhibit base-`√2`
zero runs on `[m, m + 2 L + 2)`, then **both**
`GaussWindowOriginCluster (Real.sqrt 2) (Real.sqrt 3)` **and**
`LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)` hold unconditionally! -/
theorem sqrt2_sqrt3_critical_O1_pell3_consecutive_zero_run_criterion
    (hcoinc : ∀ L₀ N₀ : ℕ,
      ∃ (L m r : ℕ), L₀ ≤ L ∧ N₀ ≤ m + L ∧ 1 ≤ r ∧
        8 * (2 + Real.sqrt 3) ^ (r + 1) ≤ (1 + Real.sqrt 2) ^ L ∧
        ((∀ j < 2 * L + 2,
            inhomOstrowskiDigitReal (Real.sqrt 2) ((2 + Real.sqrt 3) ^ r) (m + j) = 0) ∨
          (∀ j < 2 * L + 2,
            inhomOstrowskiDigitReal (Real.sqrt 2) (-((2 + Real.sqrt 3) ^ r)) (m + j) = 0)) ∧
        ((∀ j < 2 * L + 2,
            inhomOstrowskiDigitReal (Real.sqrt 2) ((2 + Real.sqrt 3) ^ (r + 1)) (m + j) = 0) ∨
          (∀ j < 2 * L + 2,
            inhomOstrowskiDigitReal (Real.sqrt 2) (-((2 + Real.sqrt 3) ^ (r + 1))) (m + j) = 0))) :
    GaussWindowOriginCluster (Real.sqrt 2) (Real.sqrt 3) ∧
      LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) := by
  have hirr2 : ∀ q : ℚ, (q : ℝ) ≠ Real.sqrt 2 := by
    intro q hq
    have hsq : (q : ℝ) ^ 2 = 2 := by rw [hq]; exact Real.sq_sqrt (by norm_num)
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
    rw [Rat.cast_def q, div_pow] at hsq
    have hmul : (q.num : ℝ) ^ 2 = 2 * (q.den : ℝ) ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 (ne_of_gt hden_pos))).mp hsq
    have hz : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
    have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
      have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = q.num ^ 2 := by push_cast; exact sq_abs q.num
      have h2 : ((2 * q.den ^ 2 : ℕ) : ℤ) = 2 * (q.den : ℤ) ^ 2 := by push_cast; rfl
      omega
    have hcop_sq : Nat.Coprime (q.num.natAbs ^ 2) (q.den ^ 2) := q.reduced.pow 2 2
    have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨2, by rw [hnat, mul_comm]⟩
    have hg := Nat.dvd_gcd hdvd (dvd_refl (q.den ^ 2))
    rw [hcop_sq.gcd_eq_one] at hg
    have h1 := Nat.eq_one_of_dvd_one hg
    rw [h1, mul_one] at hnat
    have hcase : q.num.natAbs ≤ 1 ∨ 2 ≤ q.num.natAbs := by omega
    rcases hcase with hc1 | hc2
    · have := Nat.mul_le_mul hc1 hc1; nlinarith
    · have := Nat.mul_le_mul hc2 hc2; nlinarith
  let b₂ : ℕ → ℕ := gaussPQ (Int.fract (Real.sqrt 2))
  have hb₂_eq : b₂ = fun _ => 2 := by
    funext n
    have h1 := gaussPQ_fract_sqrt_sq_add_one (a := 1) le_rfl n
    norm_num at h1; exact h1
  have hb₂ : ∀ n, 1 ≤ b₂ n := by rw [hb₂_eq]; intro _; norm_num
  have hroot2 : metallicRoot 2 = 1 + Real.sqrt 2 := by
    dsimp [metallicRoot]
    push_cast
    have h8 : (2 : ℝ) ^ 2 + 4 = (2 : ℝ) ^ 2 * 2 := by norm_num
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hsandwich2 :
      ∀ k : ℕ,
        (1 + Real.sqrt 2) ^ k / 2 ≤ (cfDen b₂ k : ℝ) ∧
          (cfDen b₂ k : ℝ) ≤ (1 + Real.sqrt 2) ^ k := by
    intro k
    have hs := cfDen_const_metallic_geometric_sandwich (c := 2) (by norm_num) k
    rw [hroot2, ← hb₂_eq] at hs
    exact hs
  have hlam_gt2 : (2 : ℝ) < 1 + Real.sqrt 2 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hT_sqrt2 :
      ∀ m L : ℕ,
        ((cfDen b₂ m : ℝ) / (cfDen b₂ (m + L + 1) : ℝ) +
            (cfDen b₂ (m + L) : ℝ) / (cfDen b₂ (m + 2 * L + 2) : ℝ) ≤
          4 / (1 + Real.sqrt 2) ^ L) ∧
          ((cfDen b₂ m : ℝ) / (cfDen b₂ (m + L + 2) : ℝ) +
            (cfDen b₂ (m + L + 1) : ℝ) / (cfDen b₂ (m + 2 * L + 2) : ℝ) ≤
          4 / (1 + Real.sqrt 2) ^ L) := by
    intro m L
    have hrat :
        ∀ a c : ℕ, L ≤ c - a → a ≤ c →
          (cfDen b₂ a : ℝ) / (cfDen b₂ c : ℝ) ≤ 2 / (1 + Real.sqrt 2) ^ L := by
      intro a c hLc _
      have hQc_pos : (0 : ℝ) < (cfDen b₂ c : ℝ) := (cfDen_pos_pl hb₂ c).2
      have hpow_pos : (0 : ℝ) < (1 + Real.sqrt 2) ^ L := by positivity
      rw [div_le_div_iff₀ hQc_pos hpow_pos]
      have hhi := (hsandwich2 a).2
      have hlo := (hsandwich2 c).1
      have hpow_le : (1 + Real.sqrt 2) ^ a * (1 + Real.sqrt 2) ^ L ≤ (1 + Real.sqrt 2) ^ c := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by linarith) (by omega : a + L ≤ c)
      calc (cfDen b₂ a : ℝ) * (1 + Real.sqrt 2) ^ L
          ≤ (1 + Real.sqrt 2) ^ a * (1 + Real.sqrt 2) ^ L :=
            mul_le_mul_of_nonneg_right hhi (by positivity)
        _ ≤ (1 + Real.sqrt 2) ^ c := hpow_le
        _ = 2 * ((1 + Real.sqrt 2) ^ c / 2) := by ring
        _ ≤ 2 * (cfDen b₂ c : ℝ) := mul_le_mul_of_nonneg_left hlo two_pos.le
    refine ⟨?_, ?_⟩
    · have r1 := hrat m (m + L + 1) (by omega) (by omega)
      have r2 := hrat (m + L) (m + 2 * L + 2) (by omega) (by omega)
      linarith [show 2 / (1 + Real.sqrt 2) ^ L + 2 / (1 + Real.sqrt 2) ^ L =
        4 / (1 + Real.sqrt 2) ^ L by ring]
    · have r1 := hrat m (m + L + 2) (by omega) (by omega)
      have r2 := hrat (m + L + 1) (m + 2 * L + 2) (by omega) (by omega)
      linarith [show 2 / (1 + Real.sqrt 2) ^ L + 2 / (1 + Real.sqrt 2) ^ L =
        4 / (1 + Real.sqrt 2) ^ L by ring]
  have hpell3 : (2 : ℤ) ^ 2 - (3 : ℤ) * (1 : ℤ) ^ 2 = 1 := by norm_num
  have hsqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hε3_eq : ((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * Real.sqrt ((3 : ℕ) : ℝ) = 2 + Real.sqrt 3 := by
    norm_num
  have hc3 : Real.sqrt ((3 : ℕ) : ℝ) = Real.sqrt 3 := by norm_num
  have hex_L₀ : ∀ δ > (0 : ℝ), ∃ L₀ : ℕ, 4 / (1 + Real.sqrt 2) ^ L₀ ≤ δ := by
    intro δ hδ
    let K : ℕ := Nat.ceil (4 / δ) + 1
    refine ⟨K, ?_⟩
    have hK_le : (K : ℝ) ≤ (1 + Real.sqrt 2) ^ K := by
      have h2K : (K : ℝ) ≤ (2 : ℝ) ^ K := by
        induction K with
        | zero => norm_num
        | succ s ih =>
            push_cast
            have : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
            rw [pow_succ']; linarith
      exact le_trans h2K (pow_le_pow_left₀ (by norm_num) (le_of_lt hlam_gt2) K)
    have hltK : 4 / δ < (K : ℝ) := by dsimp [K]; push_cast; linarith [Nat.le_ceil (4 / δ)]
    have hpow_pos : (0 : ℝ) < (1 + Real.sqrt 2) ^ K := by positivity
    rw [div_le_iff₀ hpow_pos]
    have hmul := (div_lt_iff₀ hδ).mp hltK
    nlinarith
  -- Extract coprime `(Y_r, Y_{r+1})` with `Y_r + Y_{r+1} ≤ 2 (2 + √3)^{r+1}` from each orbit witness
  have hextract :
      ∀ (L m r : ℕ), 1 ≤ r →
        8 * (2 + Real.sqrt 3) ^ (r + 1) ≤ (1 + Real.sqrt 2) ^ L →
        ((∀ j < 2 * L + 2,
            inhomOstrowskiDigitReal (Real.sqrt 2) ((2 + Real.sqrt 3) ^ r) (m + j) = 0) ∨
          (∀ j < 2 * L + 2,
            inhomOstrowskiDigitReal (Real.sqrt 2) (-((2 + Real.sqrt 3) ^ r)) (m + j) = 0)) →
        ((∀ j < 2 * L + 2,
            inhomOstrowskiDigitReal (Real.sqrt 2) ((2 + Real.sqrt 3) ^ (r + 1)) (m + j) = 0) ∨
          (∀ j < 2 * L + 2,
            inhomOstrowskiDigitReal (Real.sqrt 2) (-((2 + Real.sqrt 3) ^ (r + 1))) (m + j) = 0)) →
        nearestIntDist ((gaussConvDen (Real.sqrt 2) (m + L) : ℝ) * Real.sqrt 3) <
            4 / (1 + Real.sqrt 2) ^ L ∧
          nearestIntDist ((gaussConvDen (Real.sqrt 2) (m + L + 1) : ℝ) * Real.sqrt 3) <
            4 / (1 + Real.sqrt 2) ^ L ∧
          (gaussConvDen (Real.sqrt 2) (m + L) : ℝ) *
              nearestIntDist ((gaussConvDen (Real.sqrt 2) (m + L) : ℝ) * Real.sqrt 2) *
              nearestIntDist ((gaussConvDen (Real.sqrt 2) (m + L) : ℝ) * Real.sqrt 3) <
            4 / (1 + Real.sqrt 2) ^ L := by
    intro L m r hr1 h8_le hzr hzr1
    have hiso_r := pellUnitOrbit_ostrowski_digit_isomorphism
      (x₁ := 2) (y₁ := 1) (d := 3) (by norm_num) (by norm_num) hpell3 b₂ r
    have hiso_r1 := pellUnitOrbit_ostrowski_digit_isomorphism
      (x₁ := 2) (y₁ := 1) (d := 3) (by norm_num) (by norm_num) hpell3 b₂ (r + 1)
    dsimp only at hiso_r hiso_r1
    rw [hε3_eq, hc3] at hiso_r hiso_r1
    let p₁ : ℕ := (pellUnitCoord 2 1 3 r).2
    let p₂ : ℕ := (pellUnitCoord 2 1 3 (r + 1)).2
    have hp₁ : 1 ≤ p₁ := hiso_r.1.2.2.2.1 hr1
    have hp₂ : 1 ≤ p₂ := hiso_r1.1.2.2.2.1 (by omega)
    have hcop : Nat.Coprime p₁ p₂ := hiso_r.1.2.2.2.2.2 rfl
    have hp₁_le : (p₁ : ℝ) ≤ (2 + Real.sqrt 3) ^ r := by
      have := hiso_r.1.1
      have : (0 : ℝ) ≤ ((pellUnitCoord 2 1 3 r).1 : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (p₁ : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hp₂_le : (p₂ : ℝ) ≤ (2 + Real.sqrt 3) ^ (r + 1) := by
      have := hiso_r1.1.1
      have : (0 : ℝ) ≤ ((pellUnitCoord 2 1 3 (r + 1)).1 : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (p₂ : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpow_mono : (2 + Real.sqrt 3) ^ r ≤ (2 + Real.sqrt 3) ^ (r + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ r)
    have hsum_le : 4 * ((p₁ : ℝ) + (p₂ : ℝ)) ≤ (1 + Real.sqrt 2) ^ L := by linarith
    let B : ℕ := m + 2 * L + 1
    have hB1 : B + 1 = m + 2 * L + 2 := by omega
    have hz₁_Icc :
        (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal (Real.sqrt 2) ((p₁ : ℝ) * Real.sqrt 3) k = 0) ∨
          (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal (Real.sqrt 2) (-((p₁ : ℝ) * Real.sqrt 3)) k = 0) := by
      rcases hzr with h1 | h2
      · refine Or.inl (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        exact ((hiso_r.2 k).1).symm.trans
          (by rw [show k = m + (k - m) by omega]; exact h1 (k - m) (by omega))
      · refine Or.inr (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        exact ((hiso_r.2 k).2.1).symm.trans
          (by rw [show k = m + (k - m) by omega]; exact h2 (k - m) (by omega))
    have hz₂_Icc :
        (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal (Real.sqrt 2) ((p₂ : ℝ) * Real.sqrt 3) k = 0) ∨
          (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal (Real.sqrt 2) (-((p₂ : ℝ) * Real.sqrt 3)) k = 0) := by
      rcases hzr1 with h1 | h2
      · refine Or.inl (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        exact ((hiso_r1.2 k).1).symm.trans
          (by rw [show k = m + (k - m) by omega]; exact h1 (k - m) (by omega))
      · refine Or.inr (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        exact ((hiso_r1.2 k).2.1).symm.trans
          (by rw [show k = m + (k - m) by omega]; exact h2 (k - m) (by omega))
    obtain ⟨hT0, hT1⟩ := hT_sqrt2 m L
    have hpow_pos : (0 : ℝ) < (1 + Real.sqrt 2) ^ L := by positivity
    have hsum_inv : (p₁ : ℝ) + (p₂ : ℝ) ≤ (1 + Real.sqrt 2) ^ L / 4 := by linarith
    have hthr0 :
        ((p₁ : ℝ) + (p₂ : ℝ)) *
          ((gaussConvDen (Real.sqrt 2) m : ℝ) / (gaussConvDen (Real.sqrt 2) (m + L + 1) : ℝ) +
            (gaussConvDen (Real.sqrt 2) (m + L) : ℝ) / (gaussConvDen (Real.sqrt 2) (B + 1) : ℝ)) ≤ 1 := by
      rw [hB1]
      calc ((p₁ : ℝ) + (p₂ : ℝ)) *
              ((cfDen b₂ m : ℝ) / (cfDen b₂ (m + L + 1) : ℝ) +
                (cfDen b₂ (m + L) : ℝ) / (cfDen b₂ (m + 2 * L + 2) : ℝ))
          ≤ ((p₁ : ℝ) + (p₂ : ℝ)) * (4 / (1 + Real.sqrt 2) ^ L) :=
            mul_le_mul_of_nonneg_left hT0 (by positivity)
        _ ≤ ((1 + Real.sqrt 2) ^ L / 4) * (4 / (1 + Real.sqrt 2) ^ L) :=
            mul_le_mul_of_nonneg_right hsum_inv (by positivity)
        _ = 1 := by field_simp [ne_of_gt hpow_pos]
    have hthr1 :
        ((p₁ : ℝ) + (p₂ : ℝ)) *
          ((gaussConvDen (Real.sqrt 2) m : ℝ) / (gaussConvDen (Real.sqrt 2) (m + L + 1 + 1) : ℝ) +
            (gaussConvDen (Real.sqrt 2) (m + L + 1) : ℝ) / (gaussConvDen (Real.sqrt 2) (B + 1) : ℝ)) ≤ 1 := by
      rw [hB1, show m + L + 1 + 1 = m + L + 2 by omega]
      calc ((p₁ : ℝ) + (p₂ : ℝ)) *
              ((cfDen b₂ m : ℝ) / (cfDen b₂ (m + L + 2) : ℝ) +
                (cfDen b₂ (m + L + 1) : ℝ) / (cfDen b₂ (m + 2 * L + 2) : ℝ))
          ≤ ((p₁ : ℝ) + (p₂ : ℝ)) * (4 / (1 + Real.sqrt 2) ^ L) :=
            mul_le_mul_of_nonneg_left hT1 (by positivity)
        _ ≤ ((1 + Real.sqrt 2) ^ L / 4) * (4 / (1 + Real.sqrt 2) ^ L) :=
            mul_le_mul_of_nonneg_right hsum_inv (by positivity)
        _ = 1 := by field_simp [ne_of_gt hpow_pos]
    have hpl0 := coprime_zero_run_carry_phase_locking_and_hyperbolic_collapse
      hirr2 (Real.sqrt 3) hp₁ hp₂ hcop (Nat.le_add_right m L) (by omega : m + L ≤ B) hthr0
      hz₁_Icc hz₂_Icc
    have hpl1 := coprime_zero_run_carry_phase_locking_and_hyperbolic_collapse
      hirr2 (Real.sqrt 3) hp₁ hp₂ hcop (by omega : m ≤ m + L + 1) (by omega : m + L + 1 ≤ B) hthr1
      hz₁_Icc hz₂_Icc
    dsimp only at hpl0 hpl1
    have hmax_ge1 : (1 : ℝ) ≤ (max p₁ p₂ : ℝ) := by
      exact_mod_cast le_trans hp₁ (le_max_left p₁ p₂)
    have hcap0 :
        ((gaussConvDen (Real.sqrt 2) m : ℝ) / (gaussConvDen (Real.sqrt 2) (m + L + 1) : ℝ) +
            (gaussConvDen (Real.sqrt 2) (m + L) : ℝ) / (gaussConvDen (Real.sqrt 2) (B + 1) : ℝ)) /
          (max p₁ p₂ : ℝ) ≤ 4 / (1 + Real.sqrt 2) ^ L := by
      rw [hB1]
      calc ((cfDen b₂ m : ℝ) / (cfDen b₂ (m + L + 1) : ℝ) +
              (cfDen b₂ (m + L) : ℝ) / (cfDen b₂ (m + 2 * L + 2) : ℝ)) / (max p₁ p₂ : ℝ)
          ≤ ((cfDen b₂ m : ℝ) / (cfDen b₂ (m + L + 1) : ℝ) +
              (cfDen b₂ (m + L) : ℝ) / (cfDen b₂ (m + 2 * L + 2) : ℝ)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos hmax_ge1
        _ ≤ 4 / (1 + Real.sqrt 2) ^ L := by rw [div_one]; exact hT0
    have hcap1 :
        ((gaussConvDen (Real.sqrt 2) m : ℝ) / (gaussConvDen (Real.sqrt 2) (m + L + 1 + 1) : ℝ) +
            (gaussConvDen (Real.sqrt 2) (m + L + 1) : ℝ) / (gaussConvDen (Real.sqrt 2) (B + 1) : ℝ)) /
          (max p₁ p₂ : ℝ) ≤ 4 / (1 + Real.sqrt 2) ^ L := by
      rw [hB1, show m + L + 1 + 1 = m + L + 2 by omega]
      calc ((cfDen b₂ m : ℝ) / (cfDen b₂ (m + L + 2) : ℝ) +
              (cfDen b₂ (m + L + 1) : ℝ) / (cfDen b₂ (m + 2 * L + 2) : ℝ)) / (max p₁ p₂ : ℝ)
          ≤ ((cfDen b₂ m : ℝ) / (cfDen b₂ (m + L + 2) : ℝ) +
              (cfDen b₂ (m + L + 1) : ℝ) / (cfDen b₂ (m + 2 * L + 2) : ℝ)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos hmax_ge1
        _ ≤ 4 / (1 + Real.sqrt 2) ^ L := by rw [div_one]; exact hT1
    exact ⟨lt_of_lt_of_le hpl0.2.1 hcap0, lt_of_lt_of_le hpl1.2.1 hcap1,
      lt_of_lt_of_le hpl0.2.2.2 hcap0⟩
  refine ⟨?_, ?_⟩
  · intro δ hδ K₀
    obtain ⟨L₀, hL₀_δ⟩ := hex_L₀ δ hδ
    obtain ⟨L, m, r, hLL₀, hmL, hr1, h8_le, hzr, hzr1⟩ := hcoinc L₀ K₀
    obtain ⟨hb0, hb1, _⟩ := hextract L m r hr1 h8_le hzr hzr1
    have hpow_mono : (1 + Real.sqrt 2) ^ L₀ ≤ (1 + Real.sqrt 2) ^ L :=
      pow_le_pow_right₀ (by linarith) hLL₀
    have hle_δ : 4 / (1 + Real.sqrt 2) ^ L ≤ δ :=
      le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_mono) hL₀_δ
    exact ⟨m + L, hmL, max_lt (lt_of_lt_of_le hb0 hle_δ) (lt_of_lt_of_le hb1 hle_δ)⟩
  · intro ε hε N₀
    obtain ⟨L₀, hL₀_ε⟩ := hex_L₀ ε hε
    obtain ⟨L, m, r, hLL₀, hmL, hr1, h8_le, hzr, hzr1⟩ := hcoinc L₀ N₀
    obtain ⟨_, _, hprod⟩ := hextract L m r hr1 h8_le hzr hzr1
    have hpow_mono : (1 + Real.sqrt 2) ^ L₀ ≤ (1 + Real.sqrt 2) ^ L :=
      pow_le_pow_right₀ (by linarith) hLL₀
    have hle_ε : 4 / (1 + Real.sqrt 2) ^ L ≤ ε :=
      le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_mono) hL₀_ε
    exact ⟨gaussConvDen (Real.sqrt 2) (m + L),
      le_trans hmL (cfDen_ge_index_pl hb₂ (m + L)),
      (cfDen_pos_pl hb₂ (m + L)).1,
      lt_of_lt_of_le hprod hle_ε⟩

end TruthMines.LittlewoodConjecture
