import TruthMines.LittlewoodConjecture.QuadraticFieldCantorAndParryEntropy

/-!
# Complete Continued-Fraction Characterization of `Bad(ℝ)`, Legendre's Convergent Theorem, and Primal Split-Pell Quartic Equivalence

This module completes the bidirectional simple continued-fraction and primal split-Pell foundations
for the 1930 real Littlewood conjecture:

1. **Converse Convergent Upper Bound & Gauss Continued-Fraction Completeness on `ℝ \ ℚ`
   (`cfDen_mul_nearestIntDist_lt_inv_pq`, `gaussStep`, `gaussPQ`, `cfReal_gaussPQ_eq`)**:
   - Proves that for every simple continued fraction `cfReal b` (`∀ n, 1 ≤ b n`) and every `n ∈ ℕ`,
     `(cfDen b n : ℝ) · ‖(cfDen b n) · cfReal b‖ < 1 / (b n : ℝ)`.
   - Constructs the Gauss continued-fraction expansion `gaussPQ θ : ℕ → ℕ` on irrational
     `θ ∈ (0, 1)` and proves `1 ≤ gaussPQ θ n` for all `n` together with the exact completeness
     identity `θ = cfReal (gaussPQ θ)`.

2. **Complete Classical Continued-Fraction Characterization of `Bad(ℝ)` & Symbolic Bounded-PQ
   Equivalence for the 1930 Littlewood Conjecture (`isBadlyApproxReal_iff_bounded_gaussPQ`,
   `littlewoodPair_of_unbounded_gaussPQ_left`, `littlewoodStatement_iff_bounded_cfReal`)**:
   - Proves that `x ∈ Bad(ℝ)` if and only if `x ∉ ℚ` and the Gauss partial quotients of
     `Int.fract x` are uniformly bounded (`∃ M ≥ 1, ∀ n, gaussPQ (Int.fract x) n ≤ M`).
   - Deduces that every irrational `x` with unbounded partial quotients satisfies
     `LittlewoodPair x y` for all `y ∈ ℝ`, and proves that the 1930 Littlewood conjecture
     (`LittlewoodStatement`) is equivalent to `LittlewoodPair (cfReal a) (cfReal b)` across all
     uniformly bounded partial-quotient pairs `1 ≤ a_n, b_n ≤ M`.

3. **Legendre's Continued-Fraction Convergent Recognition Theorem
   (`exists_cf_convergent_of_lt_inv_two_mul`, `coprime_eq_cfNum_cfDen_of_lt_inv_two_mul`)**:
   - Proves that for any `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`), `q ≥ 1`, and `p ∈ ℤ`,
     `|(q : ℝ) · cfReal b - (p : ℝ)| < 1 / (2 q)` forces `p / q` to equal a convergent
     `cfNum b n / cfDen b n` (and `(p, q) = (cfNum b n, cfDen b n)` when `0 ≤ p` and
     `Nat.Coprime p.natAbs q`).

4. **Primal Split-Pell Quartic Diophantine Equivalence for `(√a, √b)` & `(√2, √3)`
   (`littlewoodPair_sqrt_iff_primal_pell_product`,
   `littlewoodPair_sqrt2_sqrt3_iff_primal_pell_product`,
   `primal_pell_factors_pos_and_min_lt_sqrt`)**:
   - Proves that for all `a, b ≥ 1`, `LittlewoodPair √a √b` is equivalent to the purely integer
     factored Pell-norm inequality
     `∀ ε > 0, ∀ N : ℕ, ∃ q ≥ N, ∃ p₁ ≥ 1, ∃ p₂ ≥ 1, |(p₁² - a q²)(p₂² - b q²)| < ε q`
     (in particular `|(p₁² - 2 q²)(p₂² - 3 q²)| < ε q` for `(√2, √3)`), with both factors `≥ 1` in
     absolute value and `min(|p₁² - a q²|, |p₂² - b q²|) < √(ε q)` whenever `¬ IsSquare a` and
     `¬ IsSquare b`.
-/

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Converse Convergent Upper Bound & Gauss Continued-Fraction Completeness -/

/-- **Universal Convergent Partial-Quotient Upper Bound**:
for every `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`) and every `n : ℕ`, the `n`-th convergent denominator
`q_n = cfDen b n ≥ 1` satisfies `q_n · ‖q_n · cfReal b‖ < 1 / b_n`. -/
theorem cfDen_mul_nearestIntDist_lt_inv_pq {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    (cfDen b n : ℝ) * nearestIntDist ((cfDen b n : ℝ) * cfReal b) < 1 / (b n : ℝ) := by
  cases n with
  | zero =>
      dsimp [cfDen]
      simp only [Nat.cast_one, one_mul]
      have hshift := cfReal_shift_one hb
      have hφ_pos : 0 < cfReal (cfShift b 1) :=
        (cfReal_pos_and_lt_one (fun k => hb (1 + k))).1
      have hb0_pos : (0 : ℝ) < (b 0 : ℝ) := by exact_mod_cast hb 0
      have hlt : cfReal b < 1 / (b 0 : ℝ) := by
        rw [hshift]
        exact one_div_lt_one_div_of_lt hb0_pos (by linarith)
      have hcf_nn : 0 ≤ cfReal b := le_of_lt (cfReal_pos_and_lt_one hb).1
      have hdist_le : nearestIntDist (cfReal b) ≤ cfReal b := by
        calc nearestIntDist (cfReal b) ≤ |cfReal b - ((0 : ℤ) : ℝ)| :=
              nearestIntDist_le_abs_sub_int (cfReal b) 0
          _ = cfReal b := by simp [abs_of_nonneg hcf_nn]
      exact lt_of_le_of_lt hdist_le hlt
  | succ m =>
      let q : ℕ := cfDen b (m + 1)
      let p : ℤ := (cfNum b (m + 1) : ℤ)
      have hq1 : 1 ≤ q := (cfDen_pos hb (m + 1)).1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hbn_pos : (0 : ℝ) < (b (m + 1) : ℝ) := by exact_mod_cast hb (m + 1)
      have hmob := cfReal_mobius hb (m + 1)
      let φ : ℝ := cfReal (cfShift b ((m + 1) + 1))
      have hφ_pos : 0 < φ := (cfReal_pos_and_lt_one (fun k => hb ((m + 1) + 1 + k))).1
      let D_den : ℝ := (cfDen b (m + 2) : ℝ) + φ * (q : ℝ)
      have hqn2_pos : (0 : ℝ) < (cfDen b (m + 2) : ℝ) := by
        exact_mod_cast (cfDen_pos hb (m + 2)).1
      have hD_pos : 0 < D_den := add_pos hqn2_pos (mul_pos hφ_pos hq_pos)
      have herr_eq :
          |(q : ℝ) * cfReal b - (p : ℝ)| = 1 / D_den := by
        have hsub :
            (q : ℝ) * cfReal b - (p : ℝ) =
              (((cfNum b (m + 2) : ℝ) * (q : ℝ) -
                (cfNum b (m + 1) : ℝ) * (cfDen b (m + 2) : ℝ)) / D_den) := by
          have hmob' : cfReal b = ((cfNum b (m + 2) : ℝ) + φ * (cfNum b (m + 1) : ℝ)) / D_den :=
            hmob
          dsimp [q, p]
          rw [hmob']
          field_simp [ne_of_gt hD_pos]
          dsimp [D_den, q]
          push_cast
          ring
        have hdet :
            (cfNum b (m + 2) : ℝ) * (q : ℝ) -
              (cfNum b (m + 1) : ℝ) * (cfDen b (m + 2) : ℝ) = (-1 : ℝ) ^ (m + 1) := by
          dsimp [q]
          exact_mod_cast cf_det_alternating b (m + 1)
        rw [hsub, hdet, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hD_pos]
      have hD_gt : (b (m + 1) : ℝ) * (q : ℝ) < D_den := by
        have hrec : cfDen b (m + 2) = b (m + 1) * q + cfDen b m := rfl
        have hqm_pos : (1 : ℝ) ≤ (cfDen b m : ℝ) := by exact_mod_cast (cfDen_pos hb m).1
        have hcast : (cfDen b (m + 2) : ℝ) = (b (m + 1) : ℝ) * (q : ℝ) + (cfDen b m : ℝ) := by
          exact_mod_cast hrec
        have hφq_pos : 0 < φ * (q : ℝ) := mul_pos hφ_pos hq_pos
        dsimp [D_den]
        linarith
      have hdist_le :
          nearestIntDist ((q : ℝ) * cfReal b) ≤ 1 / D_den := by
        rw [← herr_eq]
        exact nearestIntDist_le_abs_sub_int _ p
      calc (q : ℝ) * nearestIntDist ((q : ℝ) * cfReal b)
          ≤ (q : ℝ) * (1 / D_den) := mul_le_mul_of_nonneg_left hdist_le (le_of_lt hq_pos)
        _ = (q : ℝ) / D_den := mul_one_div _ _
        _ < (q : ℝ) / ((b (m + 1) : ℝ) * (q : ℝ)) := by
            rw [div_lt_div_iff₀ hD_pos (mul_pos hbn_pos hq_pos)]
            exact mul_lt_mul_of_pos_left hD_gt hq_pos
        _ = 1 / (b (m + 1) : ℝ) := by
            field_simp [ne_of_gt hq_pos, ne_of_gt hbn_pos]

/-- Gauss continued-fraction map `T(θ) = 1 / θ - ⌊1 / θ⌋₊` on `(0, 1)`. -/
noncomputable def gaussStep (θ : ℝ) : ℝ :=
  1 / θ - (⌊1 / θ⌋₊ : ℝ)

/-- `n`-th Gauss iterate `T^n(θ)`. -/
noncomputable def gaussIter (θ : ℝ) : ℕ → ℝ
  | 0 => θ
  | n + 1 => gaussStep (gaussIter θ n)

/-- `n`-th Gauss partial quotient `a_n(θ) = ⌊1 / T^n(θ)⌋₊`. -/
noncomputable def gaussPQ (θ : ℝ) (n : ℕ) : ℕ :=
  ⌊1 / gaussIter θ n⌋₊

private lemma gaussStep_irrational_and_mem_Ioo {θ : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    1 ≤ ⌊1 / θ⌋₊ ∧
    0 < gaussStep θ ∧
    gaussStep θ < 1 ∧
    (∀ r : ℚ, (r : ℝ) ≠ gaussStep θ) ∧
    θ = 1 / ((⌊1 / θ⌋₊ : ℝ) + gaussStep θ) := by
  have hinv_gt1 : 1 < 1 / θ := one_lt_one_div hθ0 hθ1
  have ha1 : 1 ≤ ⌊1 / θ⌋₊ := Nat.le_floor (by simpa using le_of_lt hinv_gt1)
  have hnn : 0 ≤ gaussStep θ := by
    dsimp [gaussStep]
    linarith [Nat.floor_le (le_of_lt (lt_trans zero_lt_one hinv_gt1))]
  have hlt1 : gaussStep θ < 1 := by
    dsimp [gaussStep]
    have h := Nat.lt_floor_add_one (1 / θ)
    linarith
  have hne0 : gaussStep θ ≠ 0 := by
    intro h0
    have hinv_eq : 1 / θ = (⌊1 / θ⌋₊ : ℝ) := by
      dsimp [gaussStep] at h0; linarith
    have ha_ne : (⌊1 / θ⌋₊ : ℝ) ≠ 0 := by
      exact_mod_cast (show ⌊1 / θ⌋₊ ≠ 0 by omega)
    have hθ_rat : ((1 / (⌊1 / θ⌋₊ : ℚ) : ℚ) : ℝ) = θ := by
      push_cast
      rw [div_eq_iff ha_ne]
      have hmul : (1 / θ) * θ = 1 := one_div_mul_cancel (ne_of_gt hθ0)
      rw [hinv_eq] at hmul
      linarith
    exact hirr (1 / (⌊1 / θ⌋₊ : ℚ)) hθ_rat
  have hpos : 0 < gaussStep θ := lt_of_le_of_ne hnn hne0.symm
  have hirr' : ∀ r : ℚ, (r : ℝ) ≠ gaussStep θ := by
    intro r hr
    have hinv_eq : 1 / θ = ((r + (⌊1 / θ⌋₊ : ℚ) : ℚ) : ℝ) := by
      dsimp [gaussStep] at hr
      push_cast
      linarith
    have hsum_pos : (0 : ℝ) < ((r + (⌊1 / θ⌋₊ : ℚ) : ℚ) : ℝ) := by
      rw [← hinv_eq]; positivity
    have hθ_rat : ((1 / (r + (⌊1 / θ⌋₊ : ℚ)) : ℚ) : ℝ) = θ := by
      push_cast
      have hmul : (1 / θ) * θ = 1 := one_div_mul_cancel (ne_of_gt hθ0)
      rw [hinv_eq] at hmul
      push_cast at hsum_pos hmul
      rw [div_eq_iff (ne_of_gt hsum_pos)]
      linarith
    exact hirr (1 / (r + (⌊1 / θ⌋₊ : ℚ))) hθ_rat
  have hrec : θ = 1 / ((⌊1 / θ⌋₊ : ℝ) + gaussStep θ) := by
    have hsum : (⌊1 / θ⌋₊ : ℝ) + gaussStep θ = 1 / θ := by dsimp [gaussStep]; ring
    rw [hsum, one_div_one_div]
  exact ⟨ha1, hpos, hlt1, hirr', hrec⟩

private lemma gaussIter_spec {θ : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (n : ℕ) :
    1 ≤ gaussPQ θ n ∧
    0 < gaussIter θ n ∧
    gaussIter θ n < 1 ∧
    (∀ r : ℚ, (r : ℝ) ≠ gaussIter θ n) ∧
    gaussIter θ n = 1 / ((gaussPQ θ n : ℝ) + gaussIter θ (n + 1)) := by
  induction n with
  | zero =>
      have h := gaussStep_irrational_and_mem_Ioo hirr hθ0 hθ1
      exact ⟨h.1, hθ0, hθ1, hirr, h.2.2.2.2⟩
  | succ m ih =>
      have hnext := gaussStep_irrational_and_mem_Ioo ih.2.2.2.1 ih.2.1 ih.2.2.1
      have h2 := gaussStep_irrational_and_mem_Ioo hnext.2.2.2.1 hnext.2.1 hnext.2.2.1
      exact ⟨h2.1, hnext.2.1, hnext.2.2.1, hnext.2.2.2.1, h2.2.2.2.2⟩

theorem gaussPQ_ge_one {θ : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (n : ℕ) :
    1 ≤ gaussPQ θ n :=
  (gaussIter_spec hirr hθ0 hθ1 n).1

private lemma gauss_mobius_eq {θ : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    let b := gaussPQ θ
    θ = ((cfNum b (k + 1) : ℝ) + gaussIter θ (k + 1) * (cfNum b k : ℝ)) /
          ((cfDen b (k + 1) : ℝ) + gaussIter θ (k + 1) * (cfDen b k : ℝ)) := by
  induction k with
  | zero =>
      have h0 := (gaussIter_spec hirr hθ0 hθ1 0).2.2.2.2
      dsimp [cfNum, cfDen, gaussIter] at *
      simpa using h0
  | succ m ih =>
      let b := gaussPQ θ
      have hb1 : ∀ n, 1 ≤ b n := gaussPQ_ge_one hirr hθ0 hθ1
      have hspec1 := gaussIter_spec hirr hθ0 hθ1 (m + 1)
      have hspec2 := gaussIter_spec hirr hθ0 hθ1 (m + 2)
      let φ₁ : ℝ := gaussIter θ (m + 1)
      let φ₂ : ℝ := gaussIter θ (m + 2)
      have hφ₁_eq : φ₁ = 1 / ((b (m + 1) : ℝ) + φ₂) := hspec1.2.2.2.2
      have hφ₁_pos : 0 < φ₁ := hspec1.2.1
      have hφ₂_pos : 0 < φ₂ := hspec2.2.1
      have hbm1_pos : (0 : ℝ) < (b (m + 1) : ℝ) := by exact_mod_cast hb1 (m + 1)
      have hden_sub_pos : 0 < (b (m + 1) : ℝ) + φ₂ := add_pos hbm1_pos hφ₂_pos
      have hqm1_pos : (0 : ℝ) < (cfDen b (m + 1) : ℝ) := by
        exact_mod_cast (cfDen_pos hb1 (m + 1)).1
      have hqm_pos : (0 : ℝ) < (cfDen b m : ℝ) := by
        exact_mod_cast (cfDen_pos hb1 m).1
      have hqm2_pos : (0 : ℝ) < (cfDen b (m + 2) : ℝ) := by
        exact_mod_cast (cfDen_pos hb1 (m + 2)).1
      have hD1_pos : 0 < (cfDen b (m + 1) : ℝ) + φ₁ * (cfDen b m : ℝ) :=
        add_pos hqm1_pos (mul_pos hφ₁_pos hqm_pos)
      have hD2_pos : 0 < (cfDen b (m + 2) : ℝ) + φ₂ * (cfDen b (m + 1) : ℝ) :=
        add_pos hqm2_pos (mul_pos hφ₂_pos hqm1_pos)
      have hnum_rec :
          (cfNum b (m + 2) : ℝ) =
            (b (m + 1) : ℝ) * (cfNum b (m + 1) : ℝ) + (cfNum b m : ℝ) := by
        dsimp [cfNum]; push_cast; ring
      have hden_rec :
          (cfDen b (m + 2) : ℝ) =
            (b (m + 1) : ℝ) * (cfDen b (m + 1) : ℝ) + (cfDen b m : ℝ) := by
        dsimp [cfDen]; push_cast; ring
      change θ = ((cfNum b (m + 1) : ℝ) + φ₁ * (cfNum b m : ℝ)) /
        ((cfDen b (m + 1) : ℝ) + φ₁ * (cfDen b m : ℝ)) at ih
      change θ = ((cfNum b (m + 2) : ℝ) + φ₂ * (cfNum b (m + 1) : ℝ)) /
        ((cfDen b (m + 2) : ℝ) + φ₂ * (cfDen b (m + 1) : ℝ))
      rw [ih, hnum_rec, hden_rec, hφ₁_eq]
      field_simp [ne_of_gt hden_sub_pos, ne_of_gt hD1_pos, ne_of_gt hD2_pos]
      ring

/-- **Fundamental Completeness Theorem of Gauss Simple Continued Fractions**:
every irrational `θ ∈ (0, 1)` equals the value `cfReal (gaussPQ θ)` of its Gauss continued
fraction `[0; a₀(θ), a₁(θ), …]`. -/
theorem cfReal_gaussPQ_eq {θ : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    cfReal (gaussPQ θ) = θ := by
  let b := gaussPQ θ
  have hb1 : ∀ n, 1 ≤ b n := gaussPQ_ge_one hirr hθ0 hθ1
  symm
  refine cfReal_eq_of_forall_bounds hb1 (fun k => ?_)
  have hdiff : ∀ n : ℕ,
      θ - (cfNum b n : ℝ) / (cfDen b n : ℝ) =
        ((-1 : ℝ) ^ n) /
          ((cfDen b n : ℝ) *
            ((cfDen b (n + 1) : ℝ) + gaussIter θ (n + 1) * (cfDen b n : ℝ))) := by
    intro n
    have hm := gauss_mobius_eq hirr hθ0 hθ1 n
    have hqn_pos : (0 : ℝ) < (cfDen b n : ℝ) := by exact_mod_cast (cfDen_pos hb1 n).1
    have hqn1_pos : (0 : ℝ) < (cfDen b (n + 1) : ℝ) := by
      exact_mod_cast (cfDen_pos hb1 (n + 1)).1
    have hφ_pos : 0 < gaussIter θ (n + 1) := (gaussIter_spec hirr hθ0 hθ1 (n + 1)).2.1
    have hD_pos : 0 < (cfDen b (n + 1) : ℝ) + gaussIter θ (n + 1) * (cfDen b n : ℝ) :=
      add_pos hqn1_pos (mul_pos hφ_pos hqn_pos)
    have hdet :
        (cfNum b (n + 1) : ℝ) * (cfDen b n : ℝ) -
          (cfNum b n : ℝ) * (cfDen b (n + 1) : ℝ) = (-1 : ℝ) ^ n := by
      exact_mod_cast cf_det_alternating b n
    change θ = ((cfNum b (n + 1) : ℝ) + gaussIter θ (n + 1) * (cfNum b n : ℝ)) /
      ((cfDen b (n + 1) : ℝ) + gaussIter θ (n + 1) * (cfDen b n : ℝ)) at hm
    conv_lhs => rw [hm]
    field_simp [ne_of_gt hqn_pos, ne_of_gt hD_pos]
    linarith
  constructor
  · have hev := hdiff (2 * k)
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
    rw [hpow] at hev
    have hqn_pos : (0 : ℝ) < (cfDen b (2 * k) : ℝ) := by
      exact_mod_cast (cfDen_pos hb1 (2 * k)).1
    have hqn1_pos : (0 : ℝ) < (cfDen b (2 * k + 1) : ℝ) := by
      exact_mod_cast (cfDen_pos hb1 (2 * k + 1)).1
    have hφ_pos : 0 < gaussIter θ (2 * k + 1) :=
      (gaussIter_spec hirr hθ0 hθ1 (2 * k + 1)).2.1
    have hpos :
        0 < 1 / ((cfDen b (2 * k) : ℝ) *
          ((cfDen b (2 * k + 1) : ℝ) + gaussIter θ (2 * k + 1) * (cfDen b (2 * k) : ℝ))) := by
      positivity
    linarith
  · have hod := hdiff (2 * k + 1)
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow] at hod
    have hqn_pos : (0 : ℝ) < (cfDen b (2 * k + 1) : ℝ) := by
      exact_mod_cast (cfDen_pos hb1 (2 * k + 1)).1
    have hqn1_pos : (0 : ℝ) < (cfDen b ((2 * k + 1) + 1) : ℝ) := by
      exact_mod_cast (cfDen_pos hb1 ((2 * k + 1) + 1)).1
    have hφ_pos : 0 < gaussIter θ ((2 * k + 1) + 1) :=
      (gaussIter_spec hirr hθ0 hθ1 ((2 * k + 1) + 1)).2.1
    have hpos :
        0 < 1 / ((cfDen b (2 * k + 1) : ℝ) *
          ((cfDen b ((2 * k + 1) + 1) : ℝ) +
            gaussIter θ ((2 * k + 1) + 1) * (cfDen b (2 * k + 1) : ℝ))) := by
      positivity
    have hneg :
        (-1 : ℝ) / ((cfDen b (2 * k + 1) : ℝ) *
          ((cfDen b ((2 * k + 1) + 1) : ℝ) +
            gaussIter θ ((2 * k + 1) + 1) * (cfDen b (2 * k + 1) : ℝ))) < 0 := by
      rw [neg_div]; linarith
    linarith

/-! ## Section 2: Complete Classical Characterization of `Bad(ℝ)` & Symbolic Littlewood Equivalence -/

private lemma isBadlyApproxReal_fract_iff (x : ℝ) :
    IsBadlyApproxReal (Int.fract x) ↔ IsBadlyApproxReal x := by
  have hdist : ∀ q : ℕ,
      nearestIntDist ((q : ℝ) * Int.fract x) = nearestIntDist ((q : ℝ) * x) := by
    intro q
    have hsplit : (q : ℝ) * Int.fract x = (q : ℝ) * x + ((-(q : ℤ) * ⌊x⌋ : ℤ) : ℝ) := by
      have hf := Int.floor_add_fract x
      have hcast : ((-(q : ℤ) * ⌊x⌋ : ℤ) : ℝ) = -(q : ℝ) * (⌊x⌋ : ℝ) := by
        rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
      rw [hcast]
      have hmul : (q : ℝ) * ((⌊x⌋ : ℝ) + Int.fract x) = (q : ℝ) * x := congrArg ((q : ℝ) * ·) hf
      linarith
    rw [hsplit, nearestIntDist_add_int]
  constructor <;> (rintro ⟨c, hc, hb⟩; exact ⟨c, hc, fun q hq => by simpa [hdist q] using hb q hq⟩)

private lemma fract_irrational_and_pos_of_irrational {x : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ x) :
    0 < Int.fract x ∧ Int.fract x < 1 ∧ (∀ r : ℚ, (r : ℝ) ≠ Int.fract x) := by
  have hnn : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hlt1 : Int.fract x < 1 := Int.fract_lt_one x
  have hirr_f : ∀ r : ℚ, (r : ℝ) ≠ Int.fract x := by
    intro r hr
    apply hirr (r + (⌊x⌋ : ℚ))
    have hf := Int.floor_add_fract x
    push_cast
    linarith
  have hne0 : Int.fract x ≠ 0 := by
    intro h0
    exact hirr_f 0 (by simpa using h0.symm)
  exact ⟨lt_of_le_of_ne hnn hne0.symm, hlt1, hirr_f⟩

/-- **Complete Classical Continued-Fraction Characterization of `Bad(ℝ)`**:
a real number `x` is badly approximable if and only if `x` is irrational and the Gauss partial
quotients of `Int.fract x` are uniformly bounded. -/
theorem isBadlyApproxReal_iff_bounded_gaussPQ (x : ℝ) :
    IsBadlyApproxReal x ↔
      (∀ r : ℚ, (r : ℝ) ≠ x) ∧
      (∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ, gaussPQ (Int.fract x) n ≤ M) := by
  constructor
  · intro hbad
    have hirr : ∀ r : ℚ, (r : ℝ) ≠ x := irrational_of_isBadlyApproxReal hbad
    rcases fract_irrational_and_pos_of_irrational hirr with ⟨hf0, hf1, hfirr⟩
    have hbad_f : IsBadlyApproxReal (Int.fract x) :=
      (isBadlyApproxReal_fract_iff x).mpr hbad
    rcases hbad_f with ⟨c, hc_pos, hc_bound⟩
    have hcf_eq : cfReal (gaussPQ (Int.fract x)) = Int.fract x :=
      cfReal_gaussPQ_eq hfirr hf0 hf1
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / c)
    have hM1 : 1 ≤ M := by
      have hpos : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos one_pos hc_pos) hM_gt
      have : 0 < M := by exact_mod_cast hpos
      omega
    refine ⟨hirr, M, hM1, fun n => ?_⟩
    let b := gaussPQ (Int.fract x)
    have hb1 : ∀ k, 1 ≤ b k := gaussPQ_ge_one hfirr hf0 hf1
    have hq1 : 1 ≤ cfDen b n := (cfDen_pos hb1 n).1
    have hlo := hc_bound (cfDen b n) hq1
    rw [← hcf_eq] at hlo
    have hhi := cfDen_mul_nearestIntDist_lt_inv_pq hb1 n
    have hbn_pos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb1 n
    have hc_lt : c < 1 / (b n : ℝ) := lt_of_le_of_lt hlo hhi
    have hbn_lt : (b n : ℝ) < 1 / c := (lt_one_div hc_pos hbn_pos).mp hc_lt
    have hbn_lt_M : (b n : ℝ) < (M : ℝ) := lt_trans hbn_lt hM_gt
    exact le_of_lt (by exact_mod_cast hbn_lt_M)
  · rintro ⟨hirr, M, _, hM⟩
    rcases fract_irrational_and_pos_of_irrational hirr with ⟨hf0, hf1, hfirr⟩
    have hcf_eq : cfReal (gaussPQ (Int.fract x)) = Int.fract x :=
      cfReal_gaussPQ_eq hfirr hf0 hf1
    have hb1 : ∀ k, 1 ≤ gaussPQ (Int.fract x) k := gaussPQ_ge_one hfirr hf0 hf1
    have hbad_cf : IsBadlyApproxReal (cfReal (gaussPQ (Int.fract x))) :=
      (isBadlyApproxReal_cfReal hb1 hM).2
    rw [hcf_eq] at hbad_cf
    exact (isBadlyApproxReal_fract_iff x).mp hbad_cf

/-- Unbounded Gauss partial quotients imply `LittlewoodPair x y` unconditionally for all `y ∈ ℝ`. -/
theorem littlewoodPair_of_unbounded_gaussPQ_left {x : ℝ}
    (hunb : ∀ M : ℕ, 1 ≤ M → ∃ n : ℕ, M < gaussPQ (Int.fract x) n) (y : ℝ) :
    LittlewoodPair x y := by
  refine littlewoodPair_of_not_isBadlyApproxReal_left (fun hbad => ?_) y
  rcases (isBadlyApproxReal_iff_bounded_gaussPQ x).mp hbad with ⟨_, M, hM1, hle⟩
  rcases hunb M hM1 with ⟨n, hgt⟩
  exact absurd (hle n) (not_le_of_gt hgt)

/-- **Symbolic Bounded-Continued-Fraction Equivalence for the 1930 Real Littlewood Conjecture**:
`LittlewoodStatement` holds for all `(x, y) ∈ ℝ²` if and only if `LittlewoodPair (cfReal a) (cfReal b)`
holds for all partial-quotient pairs `a, b : ℕ → ℕ` with `1 ≤ a_n, b_n ≤ M`. -/
theorem littlewoodStatement_iff_bounded_cfReal :
    LittlewoodStatement ↔
      ∀ (M : ℕ) (a b : ℕ → ℕ),
        (∀ n, 1 ≤ a n ∧ a n ≤ M) →
        (∀ n, 1 ≤ b n ∧ b n ≤ M) →
        LittlewoodPair (cfReal a) (cfReal b) := by
  rw [littlewoodStatement_iff_badlyApprox]
  constructor
  · intro hall M a b ha hb
    exact hall (cfReal a) (cfReal b)
      (isBadlyApproxReal_cfReal (fun n => (ha n).1) (fun n => (ha n).2)).2
      (isBadlyApproxReal_cfReal (fun n => (hb n).1) (fun n => (hb n).2)).2
  · intro hcf x y hx hy
    rcases (isBadlyApproxReal_iff_bounded_gaussPQ x).mp hx with ⟨hx_irr, Mx, hMx1, hMx⟩
    rcases (isBadlyApproxReal_iff_bounded_gaussPQ y).mp hy with ⟨hy_irr, My, hMy1, hMy⟩
    rcases fract_irrational_and_pos_of_irrational hx_irr with ⟨hfx0, hfx1, hfx_irr⟩
    rcases fract_irrational_and_pos_of_irrational hy_irr with ⟨hfy0, hfy1, hfy_irr⟩
    let M : ℕ := max Mx My
    let a := gaussPQ (Int.fract x)
    let b := gaussPQ (Int.fract y)
    have ha : ∀ n, 1 ≤ a n ∧ a n ≤ M := fun n =>
      ⟨gaussPQ_ge_one hfx_irr hfx0 hfx1 n, le_trans (hMx n) (le_max_left Mx My)⟩
    have hb : ∀ n, 1 ≤ b n ∧ b n ≤ M := fun n =>
      ⟨gaussPQ_ge_one hfy_irr hfy0 hfy1 n, le_trans (hMy n) (le_max_right Mx My)⟩
    have hlw_cf : LittlewoodPair (cfReal a) (cfReal b) := hcf M a b ha hb
    rw [cfReal_gaussPQ_eq hfx_irr hfx0 hfx1, cfReal_gaussPQ_eq hfy_irr hfy0 hfy1] at hlw_cf
    have hfx_eq : x = (1 : ℚ) * Int.fract x + ((⌊x⌋ : ℚ) : ℝ) := by
      have hf := Int.floor_add_fract x; push_cast; linarith
    have hfy_eq : y = (1 : ℚ) * Int.fract y + ((⌊y⌋ : ℚ) : ℝ) := by
      have hf := Int.floor_add_fract y; push_cast; linarith
    rw [hfx_eq, hfy_eq]
    exact (littlewoodPair_rat_affine_iff (by norm_num : (1 : ℚ) ≠ 0)
      (by norm_num : (1 : ℚ) ≠ 0) (⌊x⌋ : ℚ) (⌊y⌋ : ℚ)).mpr hlw_cf

/-! ## Section 3: Legendre's Continued-Fraction Convergent Recognition Theorem -/

/-- **Legendre's Continued-Fraction Convergent Theorem (`1798`)**:
for any `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`), `q ≥ 1`, and `p ∈ ℤ`, if
`|(q : ℝ) · cfReal b - (p : ℝ)| < 1 / (2 q)`, then `p / q` equals a convergent
`cfNum b n / cfDen b n`. -/
theorem exists_cf_convergent_of_lt_inv_two_mul {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {q : ℕ} (hq : 1 ≤ q) {p : ℤ}
    (herr : |(q : ℝ) * cfReal b - (p : ℝ)| < 1 / (2 * (q : ℝ))) :
    ∃ n : ℕ, p * (cfDen b n : ℤ) = (q : ℤ) * (cfNum b n : ℤ) := by
  classical
  have hex : ∃ m : ℕ, q < cfDen b m :=
    ⟨q + 1, lt_of_lt_of_le (Nat.lt_succ_self q) (cfDen_pos hb (q + 1)).2⟩
  let n₀ : ℕ := Nat.find hex
  have hn₀_gt : q < cfDen b n₀ := Nat.find_spec hex
  have hn₀_pos : 1 ≤ n₀ := by
    by_contra h0
    have : n₀ = 0 := by omega
    rw [this] at hn₀_gt
    dsimp [cfDen] at hn₀_gt
    omega
  let n : ℕ := n₀ - 1
  have hn_succ : n + 1 = n₀ := by omega
  have hq_hi : q < cfDen b (n + 1) := by rwa [hn_succ]
  have hq_lo : cfDen b n ≤ q := by
    by_contra hnot
    exact Nat.find_min hex (show n < n₀ by omega) (lt_of_not_ge hnot)
  let q₀ : ℤ := (cfDen b n : ℤ)
  let p₀ : ℤ := (cfNum b n : ℤ)
  let q₁ : ℤ := (cfDen b (n + 1) : ℤ)
  let p₁ : ℤ := (cfNum b (n + 1) : ℤ)
  let D₀ : ℤ := p * q₀ - (q : ℤ) * p₀
  let D₁ : ℤ := p * q₁ - (q : ℤ) * p₁
  by_cases hD₀ : D₀ = 0
  · exact ⟨n, sub_eq_zero.mp hD₀⟩
  · by_cases hD₁ : D₁ = 0
    · exact ⟨n + 1, sub_eq_zero.mp hD₁⟩
    · exfalso
      have hcf_det : p₁ * q₀ - p₀ * q₁ = (-1 : ℤ) ^ n := cf_det_alternating b n
      have hq_det : (-1 : ℤ) ^ n * (q : ℤ) = D₀ * q₁ - D₁ * q₀ := by
        dsimp [D₀, D₁]
        linear_combination -(q : ℤ) * hcf_det
      have hp_det : (-1 : ℤ) ^ n * p = D₀ * p₁ - D₁ * p₀ := by
        dsimp [D₀, D₁]
        linear_combination -p * hcf_det
      have hq_abs_det : |D₀ * q₁ - D₁ * q₀| = (q : ℤ) := by
        rw [← hq_det, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg q)]
      have hq₀_ge1 : 1 ≤ q₀ := by dsimp [q₀]; exact_mod_cast (cfDen_pos hb n).1
      have hq₁_gt_q : (q : ℤ) < q₁ := by dsimp [q₁]; exact_mod_cast hq_hi
      have hq₀_le_q : q₀ ≤ (q : ℤ) := by dsimp [q₀]; exact_mod_cast hq_lo
      have hD₀_abs1 : 1 ≤ |D₀| := Int.one_le_abs hD₀
      have hD₁_abs1 : 1 ≤ |D₁| := Int.one_le_abs hD₁
      have hsame_sign : 0 < D₀ * D₁ := by
        rcases lt_trichotomy D₀ 0 with h0_neg | h0_zero | h0_pos
        · rcases lt_trichotomy D₁ 0 with h1_neg | h1_zero | h1_pos
          · exact mul_pos_of_neg_of_neg h0_neg h1_neg
          · exact False.elim (hD₁ h1_zero)
          · exfalso
            have hneg1 : D₀ * q₁ ≤ -q₁ := by
              have : D₀ ≤ -1 := by omega
              have hq₁_nn : 0 ≤ q₁ := by omega
              have := mul_le_mul_of_nonneg_right this hq₁_nn
              linarith
            have hpos1 : q₀ ≤ D₁ * q₀ :=
              le_mul_of_one_le_left (by omega) (by omega : 1 ≤ D₁)
            have : q₁ + q₀ ≤ |D₀ * q₁ - D₁ * q₀| := by
              rw [abs_of_neg (by omega)]
              linarith
            omega
        · exact False.elim (hD₀ h0_zero)
        · rcases lt_trichotomy D₁ 0 with h1_neg | h1_zero | h1_pos
          · exfalso
            have hpos1 : q₁ ≤ D₀ * q₁ :=
              le_mul_of_one_le_left (by omega) (by omega : 1 ≤ D₀)
            have hneg1 : D₁ * q₀ ≤ -q₀ := by
              have : D₁ ≤ -1 := by omega
              have := mul_le_mul_of_nonneg_right this (by omega : 0 ≤ q₀)
              linarith
            have : q₁ + q₀ ≤ |D₀ * q₁ - D₁ * q₀| := by
              rw [abs_of_pos (by omega)]
              linarith
            omega
          · exact False.elim (hD₁ h1_zero)
          · exact mul_pos h0_pos h1_pos
      let φ : ℝ := cfReal (cfShift b (n + 1))
      have hφ_pos : 0 < φ := (cfReal_pos_and_lt_one (fun k => hb (n + 1 + k))).1
      have hmob : cfReal b = ((p₁ : ℝ) + φ * (p₀ : ℝ)) / ((q₁ : ℝ) + φ * (q₀ : ℝ)) := by
        simpa [p₁, p₀, q₁, q₀, φ] using cfReal_mobius hb n
      have hq₁_pos_r : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (show 0 < q₁ by omega)
      have hq₀_pos_r : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (show 0 < q₀ by omega)
      have hden_pos : 0 < (q₁ : ℝ) + φ * (q₀ : ℝ) :=
        add_pos hq₁_pos_r (mul_pos hφ_pos hq₀_pos_r)
      have herr_formula :
          |(q : ℝ) * cfReal b - (p : ℝ)| =
            (|(D₀ : ℝ)| * φ + |(D₁ : ℝ)|) / ((q₁ : ℝ) + φ * (q₀ : ℝ)) := by
        have hq_det_r : (-1 : ℝ) ^ n * (q : ℝ) = (D₀ : ℝ) * (q₁ : ℝ) - (D₁ : ℝ) * (q₀ : ℝ) := by
          exact_mod_cast hq_det
        have hp_det_r : (-1 : ℝ) ^ n * (p : ℝ) = (D₀ : ℝ) * (p₁ : ℝ) - (D₁ : ℝ) * (p₀ : ℝ) := by
          exact_mod_cast hp_det
        have hpow_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        have hcf_det_r : (p₁ : ℝ) * (q₀ : ℝ) - (p₀ : ℝ) * (q₁ : ℝ) = (-1 : ℝ) ^ n := by
          exact_mod_cast hcf_det
        have hmul_pow :
            (-1 : ℝ) ^ n * ((q : ℝ) * cfReal b - (p : ℝ)) =
              (-((-1 : ℝ) ^ n) * ((D₀ : ℝ) * φ + (D₁ : ℝ))) / ((q₁ : ℝ) + φ * (q₀ : ℝ)) := by
          rw [hmob, eq_div_iff (ne_of_gt hden_pos)]
          have hclear :
              ((q : ℝ) * (((p₁ : ℝ) + φ * (p₀ : ℝ)) / ((q₁ : ℝ) + φ * (q₀ : ℝ))) - (p : ℝ)) *
                ((q₁ : ℝ) + φ * (q₀ : ℝ)) =
                (q : ℝ) * ((p₁ : ℝ) + φ * (p₀ : ℝ)) -
                  (p : ℝ) * ((q₁ : ℝ) + φ * (q₀ : ℝ)) := by
            rw [sub_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hden_pos)]
          rw [mul_assoc, hclear]
          calc (-1 : ℝ) ^ n *
                ((q : ℝ) * ((p₁ : ℝ) + φ * (p₀ : ℝ)) -
                  (p : ℝ) * ((q₁ : ℝ) + φ * (q₀ : ℝ)))
              = ((-1 : ℝ) ^ n * (q : ℝ)) * ((p₁ : ℝ) + φ * (p₀ : ℝ)) -
                  ((-1 : ℝ) ^ n * (p : ℝ)) * ((q₁ : ℝ) + φ * (q₀ : ℝ)) := by ring
            _ = -((-1 : ℝ) ^ n) * ((D₀ : ℝ) * φ + (D₁ : ℝ)) := by
                rw [hq_det_r, hp_det_r, ← hcf_det_r]; ring
        have habs_lhs :
            |(-1 : ℝ) ^ n * ((q : ℝ) * cfReal b - (p : ℝ))| =
              |(q : ℝ) * cfReal b - (p : ℝ)| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have habs_rhs_pow :
            |-((-1 : ℝ) ^ n) * ((D₀ : ℝ) * φ + (D₁ : ℝ))| =
              |(D₀ : ℝ) * φ + (D₁ : ℝ)| := by
          rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have habs_num :
            |(D₀ : ℝ) * φ + (D₁ : ℝ)| = |(D₀ : ℝ)| * φ + |(D₁ : ℝ)| := by
          have hprod_r : 0 < (D₀ : ℝ) * (D₁ : ℝ) := by exact_mod_cast hsame_sign
          rcases lt_or_gt_of_ne (show (D₀ : ℝ) ≠ 0 by exact_mod_cast hD₀) with h0neg | h0pos
          · have h1neg : (D₁ : ℝ) < 0 := by nlinarith
            rw [abs_of_neg (by nlinarith), abs_of_neg h0neg, abs_of_neg h1neg]
            ring
          · have h1pos : 0 < (D₁ : ℝ) := by nlinarith
            rw [abs_of_pos (by positivity), abs_of_pos h0pos, abs_of_pos h1pos]
        rw [← habs_lhs, hmul_pow, abs_div, habs_rhs_pow, habs_num, abs_of_pos hden_pos]
      have hq₁_le_2D₁q : q₁ ≤ 2 * |D₁| * (q : ℤ) := by
        have htri : |D₀ * q₁| - |D₁ * q₀| ≤ |D₀ * q₁ - D₁ * q₀| :=
          abs_sub_abs_le_abs_sub (D₀ * q₁) (D₁ * q₀)
        rw [hq_abs_det, abs_mul, abs_mul, abs_of_pos (by omega : 0 < q₁),
          abs_of_pos (by omega : 0 < q₀)] at htri
        have h1 : q₁ ≤ |D₀| * q₁ := le_mul_of_one_le_left (by omega) hD₀_abs1
        have h2 : |D₁| * q₀ ≤ |D₁| * (q : ℤ) :=
          mul_le_mul_of_nonneg_left hq₀_le_q (abs_nonneg D₁)
        have h3 : (q : ℤ) ≤ |D₁| * (q : ℤ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg q) hD₁_abs1
        linarith
      have hq₁_le_r : (q₁ : ℝ) ≤ 2 * |(D₁ : ℝ)| * (q : ℝ) := by
        have hcast : (q₁ : ℝ) ≤ ((2 * |D₁| * (q : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hq₁_le_2D₁q
        simpa [Int.cast_mul, Int.cast_abs] using hcast
      have hφq₀_lt_r : φ * (q₀ : ℝ) < 2 * |(D₀ : ℝ)| * φ * (q : ℝ) := by
        have hq₀_le_r : (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq₀_le_q
        have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        have hD₀_ge1_r : (1 : ℝ) ≤ |(D₀ : ℝ)| := by
          have : ((1 : ℤ) : ℝ) ≤ ((|D₀| : ℤ) : ℝ) := by exact_mod_cast hD₀_abs1
          simpa [Int.cast_abs] using this
        have hlt2 : (1 : ℝ) < 2 * |(D₀ : ℝ)| := by linarith
        calc φ * (q₀ : ℝ) ≤ φ * (q : ℝ) := mul_le_mul_of_nonneg_left hq₀_le_r (le_of_lt hφ_pos)
          _ = 1 * (φ * (q : ℝ)) := (one_mul _).symm
          _ < (2 * |(D₀ : ℝ)|) * (φ * (q : ℝ)) :=
              mul_lt_mul_of_pos_right hlt2 (mul_pos hφ_pos hq_pos_r)
          _ = 2 * |(D₀ : ℝ)| * φ * (q : ℝ) := by ring
      have hden_lt :
          (q₁ : ℝ) + φ * (q₀ : ℝ) <
            (2 * (q : ℝ)) * (|(D₀ : ℝ)| * φ + |(D₁ : ℝ)|) := by
        linarith
      have hq_pos_r : (0 : ℝ) < 2 * (q : ℝ) := by
        have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        linarith
      have hge_inv :
          1 / (2 * (q : ℝ)) < |(q : ℝ) * cfReal b - (p : ℝ)| := by
        rw [herr_formula, div_lt_div_iff₀ hq_pos_r hden_pos]
        linarith
      linarith

/-- Coprime formulation of Legendre's theorem: if `0 ≤ p`, `q ≥ 1`, `Nat.Coprime p.natAbs q`,
and `|(q : ℝ) · cfReal b - (p : ℝ)| < 1 / (2 q)`, then `(p.natAbs, q) = (cfNum b n, cfDen b n)`. -/
theorem coprime_eq_cfNum_cfDen_of_lt_inv_two_mul {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {q : ℕ} (hq : 1 ≤ q) {p : ℕ} (hcop : Nat.Coprime p q)
    (herr : |(q : ℝ) * cfReal b - (p : ℝ)| < 1 / (2 * (q : ℝ))) :
    ∃ n : ℕ, p = cfNum b n ∧ q = cfDen b n := by
  obtain ⟨n, heq_int⟩ := exists_cf_convergent_of_lt_inv_two_mul hb hq (p := (p : ℤ))
    (by simpa using herr)
  have heq_nat : p * cfDen b n = q * cfNum b n := by exact_mod_cast heq_int
  have hcf_cop : Nat.Coprime (cfNum b n) (cfDen b n) := by
    have hdet := cf_det_alternating b n
    have hbez :
        ((cfNum b (n + 1) : ℤ) * (-1 : ℤ) ^ n) * (cfDen b n : ℤ) +
          (-(cfDen b (n + 1) : ℤ) * (-1 : ℤ) ^ n) * (cfNum b n : ℤ) = 1 := by
      calc ((cfNum b (n + 1) : ℤ) * (-1 : ℤ) ^ n) * (cfDen b n : ℤ) +
            (-(cfDen b (n + 1) : ℤ) * (-1 : ℤ) ^ n) * (cfNum b n : ℤ)
          = (-1 : ℤ) ^ n *
              ((cfNum b (n + 1) : ℤ) * (cfDen b n : ℤ) -
                (cfNum b n : ℤ) * (cfDen b (n + 1) : ℤ)) := by ring
        _ = (-1 : ℤ) ^ n * (-1 : ℤ) ^ n := by rw [hdet]
        _ = ((-1 : ℤ) * (-1 : ℤ)) ^ n := (mul_pow _ _ _).symm
        _ = 1 := by norm_num
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    have hdvd1 : ((Nat.gcd (cfNum b n) (cfDen b n) : ℕ) : ℤ) ∣ (1 : ℤ) := by
      rw [← hbez]
      have hd1 : ((Nat.gcd (cfNum b n) (cfDen b n) : ℕ) : ℤ) ∣ (cfNum b n : ℤ) := by
        exact_mod_cast Nat.gcd_dvd_left (cfNum b n) (cfDen b n)
      have hd2 : ((Nat.gcd (cfNum b n) (cfDen b n) : ℕ) : ℤ) ∣ (cfDen b n : ℤ) := by
        exact_mod_cast Nat.gcd_dvd_right (cfNum b n) (cfDen b n)
      exact dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _)
    have hnat_dvd : Nat.gcd (cfNum b n) (cfDen b n) ∣ 1 := by exact_mod_cast hdvd1
    exact Nat.dvd_one.mp hnat_dvd
  have hq_dvd : q ∣ cfDen b n := by
    refine hcop.symm.dvd_of_dvd_mul_left ?_
    exact ⟨cfNum b n, heq_nat⟩
  have hden_dvd : cfDen b n ∣ q := by
    refine hcf_cop.symm.dvd_of_dvd_mul_right ?_
    exact ⟨p, by rw [← heq_nat, mul_comm]⟩
  have hq_eq : q = cfDen b n := Nat.dvd_antisymm hq_dvd hden_dvd
  have hqn_pos : 0 < cfDen b n := by linarith [(cfDen_pos hb n).1]
  have hp_eq : p = cfNum b n := by
    rw [hq_eq, mul_comm (cfDen b n) (cfNum b n)] at heq_nat
    exact Nat.eq_of_mul_eq_mul_right hqn_pos heq_nat
  exact ⟨n, hp_eq, hq_eq⟩

/-! ## Section 4: Primal Split-Pell Quartic Diophantine Equivalence for `(√a, √b)` & `(√2, √3)` -/

/-- **Primal Split-Pell Quartic Diophantine Equivalence for `(√a, √b)`**:
for any `a ≥ 2`, `b ≥ 2`, `LittlewoodPair √a √b` holds if and only if
`|(p₁² - a q²)(p₂² - b q²)| < ε q` has solutions with arbitrarily large `q ≥ N` and `p₁, p₂ ≥ 1`. -/
theorem littlewoodPair_sqrt_iff_primal_pell_product {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) :
    LittlewoodPair (Real.sqrt (a : ℝ)) (Real.sqrt (b : ℝ)) ↔
      ∀ ε > 0, ∀ N : ℕ, ∃ q p₁ p₂ : ℕ,
        N ≤ q ∧ 1 ≤ q ∧ 1 ≤ p₁ ∧ 1 ≤ p₂ ∧
        |((((p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2) *
            ((p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2) : ℤ) : ℝ)| < ε * (q : ℝ) := by
  have ha_gt1 : (1 : ℝ) < Real.sqrt (a : ℝ) := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg a), Real.sqrt_nonneg (a : ℝ)]
  have hb_gt1 : (1 : ℝ) < Real.sqrt (b : ℝ) := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg b), Real.sqrt_nonneg (b : ℝ)]
  constructor
  · intro hlw ε hε N
    let C : ℝ := (2 * Real.sqrt (a : ℝ) + 1) * (2 * Real.sqrt (b : ℝ) + 1)
    have hC_pos : 0 < C := by dsimp [C]; positivity
    obtain ⟨q, hqN, hq1, hprod⟩ := hlw (ε / C) (div_pos hε hC_pos) (max N 1)
    have hq_ge_N : N ≤ q := le_trans (le_max_left N 1) hqN
    let p₁_int : ℤ := round ((q : ℝ) * Real.sqrt (a : ℝ))
    let p₂_int : ℤ := round ((q : ℝ) * Real.sqrt (b : ℝ))
    have herr₁ : |(p₁_int : ℝ) - (q : ℝ) * Real.sqrt (a : ℝ)| =
        nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) := by
      dsimp [nearestIntDist, p₁_int]; rw [abs_sub_comm]
    have herr₂ : |(p₂_int : ℝ) - (q : ℝ) * Real.sqrt (b : ℝ)| =
        nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)) := by
      dsimp [nearestIntDist, p₂_int]; rw [abs_sub_comm]
    have hd₁_le1 : nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) ≤ 1 :=
      le_trans (nearestIntDist_le_half _) (by norm_num)
    have hd₂_le1 : nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)) ≤ 1 :=
      le_trans (nearestIntDist_le_half _) (by norm_num)
    have hq_ge1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hp₁_pos_int : 1 ≤ p₁_int := by
      have hlo : -1 ≤ (p₁_int : ℝ) - (q : ℝ) * Real.sqrt (a : ℝ) := by
        have := (abs_le.mp (herr₁.trans_le hd₁_le1)).1; linarith
      have hgt : (0 : ℝ) < (p₁_int : ℝ) := by nlinarith
      have : (0 : ℤ) < p₁_int := by exact_mod_cast hgt
      omega
    have hp₂_pos_int : 1 ≤ p₂_int := by
      have hlo : -1 ≤ (p₂_int : ℝ) - (q : ℝ) * Real.sqrt (b : ℝ) := by
        have := (abs_le.mp (herr₂.trans_le hd₂_le1)).1; linarith
      have hgt : (0 : ℝ) < (p₂_int : ℝ) := by nlinarith
      have : (0 : ℤ) < p₂_int := by exact_mod_cast hgt
      omega
    let p₁ : ℕ := p₁_int.toNat
    let p₂ : ℕ := p₂_int.toNat
    have hp₁_cast : (p₁ : ℤ) = p₁_int := Int.toNat_of_nonneg (by omega)
    have hp₂_cast : (p₂ : ℤ) = p₂_int := Int.toNat_of_nonneg (by omega)
    refine ⟨q, p₁, p₂, hq_ge_N, hq1, by omega, by omega, ?_⟩
    rw [hp₁_cast, hp₂_cast]
    have hsum₁ :
        |(p₁_int : ℝ) + (q : ℝ) * Real.sqrt (a : ℝ)| ≤
          (2 * Real.sqrt (a : ℝ) + 1) * (q : ℝ) := by
      have hhi := (abs_le.mp (herr₁.trans_le hd₁_le1)).2
      have hpos : 0 < (p₁_int : ℝ) + (q : ℝ) * Real.sqrt (a : ℝ) := by
        have : (0 : ℝ) < (p₁_int : ℝ) := by exact_mod_cast (show (0 : ℤ) < p₁_int by omega)
        positivity
      rw [abs_of_pos hpos]
      nlinarith
    have hsum₂ :
        |(p₂_int : ℝ) + (q : ℝ) * Real.sqrt (b : ℝ)| ≤
          (2 * Real.sqrt (b : ℝ) + 1) * (q : ℝ) := by
      have hhi := (abs_le.mp (herr₂.trans_le hd₂_le1)).2
      have hpos : 0 < (p₂_int : ℝ) + (q : ℝ) * Real.sqrt (b : ℝ) := by
        have : (0 : ℝ) < (p₂_int : ℝ) := by exact_mod_cast (show (0 : ℤ) < p₂_int by omega)
        positivity
      rw [abs_of_pos hpos]
      nlinarith
    have hfac₁ :
        ((p₁_int ^ 2 - (a : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ) =
          ((p₁_int : ℝ) - (q : ℝ) * Real.sqrt (a : ℝ)) *
            ((p₁_int : ℝ) + (q : ℝ) * Real.sqrt (a : ℝ)) := by
      have hsq : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
      push_cast
      linear_combination (q : ℝ) ^ 2 * hsq
    have hfac₂ :
        ((p₂_int ^ 2 - (b : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ) =
          ((p₂_int : ℝ) - (q : ℝ) * Real.sqrt (b : ℝ)) *
            ((p₂_int : ℝ) + (q : ℝ) * Real.sqrt (b : ℝ)) := by
      have hsq : Real.sqrt (b : ℝ) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
      push_cast
      linear_combination (q : ℝ) ^ 2 * hsq
    have habs_cast :
        |(((p₁_int ^ 2 - (a : ℤ) * (q : ℤ) ^ 2) *
            (p₂_int ^ 2 - (b : ℤ) * (q : ℤ) ^ 2) : ℤ) : ℝ)| =
          |((p₁_int ^ 2 - (a : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| *
            |((p₂_int ^ 2 - (b : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| := by
      rw [Int.cast_mul, abs_mul]
    rw [habs_cast, hfac₁, hfac₂, abs_mul, abs_mul, herr₁, herr₂]
    have hb₁ :
        nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) *
            |(p₁_int : ℝ) + (q : ℝ) * Real.sqrt (a : ℝ)| ≤
          nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) *
            ((2 * Real.sqrt (a : ℝ) + 1) * (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum₁ (nearestIntDist_nonneg _)
    have hb₂ :
        nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)) *
            |(p₂_int : ℝ) + (q : ℝ) * Real.sqrt (b : ℝ)| ≤
          nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)) *
            ((2 * Real.sqrt (b : ℝ) + 1) * (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum₂ (nearestIntDist_nonneg _)
    calc (nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) *
            |(p₁_int : ℝ) + (q : ℝ) * Real.sqrt (a : ℝ)|) *
          (nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)) *
            |(p₂_int : ℝ) + (q : ℝ) * Real.sqrt (b : ℝ)|)
        ≤ (nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) *
            ((2 * Real.sqrt (a : ℝ) + 1) * (q : ℝ))) *
          (nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)) *
            ((2 * Real.sqrt (b : ℝ) + 1) * (q : ℝ))) :=
          mul_le_mul hb₁ hb₂ (mul_nonneg (nearestIntDist_nonneg _) (abs_nonneg _))
            (mul_nonneg (nearestIntDist_nonneg _) (mul_nonneg (by positivity) (Nat.cast_nonneg q)))
      _ = C * (q : ℝ) *
            ((q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) *
              nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ))) := by
          dsimp [C]; ring
      _ < C * (q : ℝ) * (ε / C) :=
          mul_lt_mul_of_pos_left hprod (by positivity)
      _ = ε * (q : ℝ) := by
          field_simp [ne_of_gt hC_pos]
  · intro hpell ε hε N
    have hsqrt_pos : 0 < Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) := by positivity
    obtain ⟨q, p₁, p₂, hqN, hq1, _, _, hlt⟩ :=
      hpell (ε * (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))) (mul_pos hε hsqrt_pos) N
    refine ⟨q, hqN, hq1, ?_⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hd₁ :
        nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) ≤
          |(((p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| /
            ((q : ℝ) * Real.sqrt (a : ℝ)) := by
      have hfac :
          (((p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ) =
            ((p₁ : ℝ) - (q : ℝ) * Real.sqrt (a : ℝ)) *
              ((p₁ : ℝ) + (q : ℝ) * Real.sqrt (a : ℝ)) := by
        have hsq : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
        push_cast
        linear_combination (q : ℝ) ^ 2 * hsq
      have hsum_ge : (q : ℝ) * Real.sqrt (a : ℝ) ≤ (p₁ : ℝ) + (q : ℝ) * Real.sqrt (a : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) p₁]
      have hden_pos : 0 < (q : ℝ) * Real.sqrt (a : ℝ) := by positivity
      calc nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ))
          ≤ |(q : ℝ) * Real.sqrt (a : ℝ) - ((p₁ : ℤ) : ℝ)| :=
            nearestIntDist_le_abs_sub_int _ (p₁ : ℤ)
        _ = |(p₁ : ℝ) - (q : ℝ) * Real.sqrt (a : ℝ)| := by push_cast; rw [abs_sub_comm]
        _ = |(((p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| /
              ((p₁ : ℝ) + (q : ℝ) * Real.sqrt (a : ℝ)) := by
            rw [hfac, abs_mul, abs_of_pos (lt_of_lt_of_le hden_pos hsum_ge),
              mul_div_cancel_right₀ _ (ne_of_gt (lt_of_lt_of_le hden_pos hsum_ge))]
        _ ≤ |(((p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| /
              ((q : ℝ) * Real.sqrt (a : ℝ)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hsum_ge
    have hd₂ :
        nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)) ≤
          |(((p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| /
            ((q : ℝ) * Real.sqrt (b : ℝ)) := by
      have hfac :
          (((p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ) =
            ((p₂ : ℝ) - (q : ℝ) * Real.sqrt (b : ℝ)) *
              ((p₂ : ℝ) + (q : ℝ) * Real.sqrt (b : ℝ)) := by
        have hsq : Real.sqrt (b : ℝ) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
        push_cast
        linear_combination (q : ℝ) ^ 2 * hsq
      have hsum_ge : (q : ℝ) * Real.sqrt (b : ℝ) ≤ (p₂ : ℝ) + (q : ℝ) * Real.sqrt (b : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) p₂]
      have hden_pos : 0 < (q : ℝ) * Real.sqrt (b : ℝ) := by positivity
      calc nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ))
          ≤ |(q : ℝ) * Real.sqrt (b : ℝ) - ((p₂ : ℤ) : ℝ)| :=
            nearestIntDist_le_abs_sub_int _ (p₂ : ℤ)
        _ = |(p₂ : ℝ) - (q : ℝ) * Real.sqrt (b : ℝ)| := by push_cast; rw [abs_sub_comm]
        _ = |(((p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| /
              ((p₂ : ℝ) + (q : ℝ) * Real.sqrt (b : ℝ)) := by
            rw [hfac, abs_mul, abs_of_pos (lt_of_lt_of_le hden_pos hsum_ge),
              mul_div_cancel_right₀ _ (ne_of_gt (lt_of_lt_of_le hden_pos hsum_ge))]
        _ ≤ |(((p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| /
              ((q : ℝ) * Real.sqrt (b : ℝ)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hsum_ge
    have habs_cast :
        |(((p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| *
            |(((p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| =
          |((((p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2) *
              ((p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2) : ℤ) : ℝ)| := by
      rw [Int.cast_mul, abs_mul]
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) *
          nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ))
        = (q : ℝ) * (nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) *
            nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ))) := by ring
      _ ≤ (q : ℝ) *
            ((|(((p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| /
                ((q : ℝ) * Real.sqrt (a : ℝ))) *
              (|(((p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| /
                ((q : ℝ) * Real.sqrt (b : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hd₁ hd₂ (nearestIntDist_nonneg _) (by positivity))
            (le_of_lt hq_pos)
      _ = |((((p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2) *
              ((p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2) : ℤ) : ℝ)| /
            ((Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) * (q : ℝ)) := by
          rw [← habs_cast]
          have hqa : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
          have hsa : Real.sqrt (a : ℝ) ≠ 0 := by linarith
          have hsb : Real.sqrt (b : ℝ) ≠ 0 := by linarith
          field_simp [hqa, hsa, hsb]
      _ < (ε * (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) * (q : ℝ)) /
            ((Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) * (q : ℝ)) :=
          div_lt_div_of_pos_right hlt (mul_pos hsqrt_pos hq_pos)
      _ = ε := by
          have hden_ne : (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) * (q : ℝ) ≠ 0 :=
            ne_of_gt (mul_pos hsqrt_pos hq_pos)
          field_simp [hden_ne]

/-- **Concrete Primal Split-Pell Quartic Equivalence for `(√2, √3)`**:
`LittlewoodPair √2 √3` holds iff `|(p₁² - 2 q²)(p₂² - 3 q²)| < ε q` has positive integer solutions
with arbitrarily large `q`. -/
theorem littlewoodPair_sqrt2_sqrt3_iff_primal_pell_product :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) ↔
      ∀ ε > 0, ∀ N : ℕ, ∃ q p₁ p₂ : ℕ,
        N ≤ q ∧ 1 ≤ q ∧ 1 ≤ p₁ ∧ 1 ≤ p₂ ∧
        |((((p₁ : ℤ) ^ 2 - 2 * (q : ℤ) ^ 2) *
            ((p₂ : ℤ) ^ 2 - 3 * (q : ℤ) ^ 2) : ℤ) : ℝ)| < ε * (q : ℝ) := by
  simpa using littlewoodPair_sqrt_iff_primal_pell_product (a := 2) (b := 3)
    (by norm_num) (by norm_num)

/-- Along every primal split-Pell witness `(q, p₁, p₂)` for non-square `(a, b)`, both quadratic
norms have absolute value `≥ 1` and their minimum is strictly `< √(ε q)`. -/
theorem primal_pell_factors_pos_and_min_lt_sqrt {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b)
    {q p₁ p₂ : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε)
    (hprod :
      |((((p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2) *
          ((p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2) : ℤ) : ℝ)| < ε * (q : ℝ)) :
    1 ≤ |(p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2| ∧
    1 ≤ |(p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2| ∧
    min (|(((p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)|)
        (|(((p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)|) <
      Real.sqrt (ε * (q : ℝ)) := by
  have h1_nz : (p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2 ≠ 0 :=
    int_sq_sub_mul_sq_ne_zero ha (p₁ : ℤ) hq
  have h2_nz : (p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2 ≠ 0 :=
    int_sq_sub_mul_sq_ne_zero hb (p₂ : ℤ) hq
  have h1_ge1 : 1 ≤ |(p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2| := Int.one_le_abs h1_nz
  have h2_ge1 : 1 ≤ |(p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2| := Int.one_le_abs h2_nz
  refine ⟨h1_ge1, h2_ge1, ?_⟩
  let A : ℝ := |(((p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)|
  let B : ℝ := |(((p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)|
  have hAB_lt : A * B < ε * (q : ℝ) := by
    have heq :
        |((((p₁ : ℤ) ^ 2 - (a : ℤ) * (q : ℤ) ^ 2) *
            ((p₂ : ℤ) ^ 2 - (b : ℤ) * (q : ℤ) ^ 2) : ℤ) : ℝ)| = A * B := by
      dsimp [A, B]; rw [Int.cast_mul, abs_mul]
    rwa [← heq]
  have hmin_nn : 0 ≤ min A B := le_min (abs_nonneg _) (abs_nonneg _)
  have hmin_sq : (min A B) ^ 2 ≤ A * B := by
    rw [sq]
    exact mul_le_mul (min_le_left A B) (min_le_right A B) hmin_nn (abs_nonneg _)
  have hεq_pos : 0 < ε * (q : ℝ) := mul_pos hε (by exact_mod_cast hq)
  have hsq_lt : (min A B) ^ 2 < Real.sqrt (ε * (q : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt hεq_pos)]
    exact lt_of_le_of_lt hmin_sq hAB_lt
  by_contra hnot
  have hge : Real.sqrt (ε * (q : ℝ)) ≤ min A B := le_of_not_gt hnot
  have : Real.sqrt (ε * (q : ℝ)) ^ 2 ≤ (min A B) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
  linarith

end TruthMines.LittlewoodConjecture
