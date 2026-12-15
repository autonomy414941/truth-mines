import TruthMines.LittlewoodConjecture.InhomogeneousOstrowskiZeroRunsAndDualPrefixMixing

/-!
# Non-Periodic Gauss-Convergent Inhomogeneous Duality, Field-Wide Biquadratic Ostrowski Transfer, and Asymmetric Dual Valuation Splitting

This module removes the quadratic-field / Pell-equation restriction from Phase 20 across all
`α ∈ Bad(ℝ)`, extends inhomogeneous Ostrowski zero-run forcing across the entire degree-4
biquadratic number field `ℚ(√a, √b)`, and establishes universal asymmetric dual Ostrowski
trailing-zero scale splitting across all `(α, β) ∈ (ℝ \ ℚ)²`:

1. **Non-Periodic `GL₂(ℤ)` Gauss-Convergent Inhomogeneous Duality & Log-Free Balancing
   (`gauss_convergent_forward_inhomogeneous_identity`,
   `gauss_convergent_inverse_inhomogeneous_identity`,
   `gauss_convergent_balancing_step`)**:
   - Proves for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, no quadratic field
     or periodicity required) the exact forward identity
     `Q_k β - (P_k M - Q_k K) = (-1)^k M θ_k - Q_k ((M θ - β) - K)`
     and its `GL₂(ℤ)` inverse (`M_k = (-1)^k (Q_k R₁ - Q_{k+1} R₀)`,
     `K_k = (-1)^k (P_k R₁ - P_{k+1} R₀)`):
     `M_k = (-1)^k (Q_{k+1} e₀ - Q_k e₁)`, `(M_k θ - β) - K_k = -(θ_{k+1} e₀ + θ_k e₁)`, and the
     `Bad(ℝ)`-free product bound `|M_k| · ‖M_k θ - β‖ ≤ 4 max(|e₀|, |e₁|)²`.
   - Proves log-free non-periodic Gauss balancing for any bounded sequence `b n ≤ B`: any hit
     `m ‖m θ ∓ β‖ < ε` (`0 < ε ≤ 1`, `m ≥ 1`) yields `k : ℕ` with `m / √ε ≤ Q_{k+1}`,
     `‖Q_k β‖ < 2 √ε`, `‖Q_{k+1} β‖ < (B + 2) √ε`, and `Q_k ‖Q_k θ‖ ‖Q_k β‖ < 2 √ε`.

2. **Non-Periodic Three-Way Equivalence on `Bad(ℝ)` & Rational-Affine Orbit Syndeticity
   (`GaussWindowOriginCluster`, `twistedInhomogeneousDecayReal_of_gaussWindowOriginCluster`,
   `bad_gaussWindow_inhomogeneous_ostrowski_three_way_equivalence`,
   `littlewoodPair_bad_of_rat_affine_ostrowski_zero_runs`)**:
   - Proves for **every** `α ∈ Bad(ℝ)` and `β ∉ ℤα + ℤ` that 2D consecutive Gauss-convergent window
     origin clustering `liminf_{k → ∞} max(‖Q_k(α) β‖, ‖Q_{k+1}(α) β‖) = 0`, 1D twisted
     inhomogeneous decay `TwistedInhomogeneousDecayReal α β`, and signed inhomogeneous Ostrowski
     unbounded zero runs are mutually equivalent and each unconditionally implies
     `LittlewoodPair α β`—extending further to **every** rational-affine transform
     `γ = (p β + s) / n` (`p ≠ 0`, `n ≥ 1`) with no `β ∉ ℤα + ℤ` side condition.

3. **Quadratic Subfield Exclusion `ℚ(√d) ⊆ Bad_{√d}` & Field-Wide Biquadratic Ostrowski Transfer
   (`not_twistedInhomogeneousDecay_of_mem_quadratic_field`,
   `littlewoodPair_biquadratic_of_field_element_twisted_decay`,
   `littlewoodPair_biquadratic_of_field_element_ostrowski_zero_runs`,
   `sqrt2_sqrt3_biquadratic_field_badness_of_not_littlewoodPair`)**:
   - Proves `ℚ(√d) ⊆ Bad_{√d}` unconditionally (`¬ TwistedInhomogeneousDecay d (r₀ + r₁ √d)`), and
     combines 2D Pell clustering with algebraic Pell multiplication `q_k = |a₂ Q_k + a₃ P_k|` to
     prove that for **any** element `γ ∈ ℚ(√a, √b)` whatsoever, unbounded consecutive zero runs in
     the inhomogeneous Ostrowski expansion of `γ` in base `√a` or base `√b` unconditionally prove
     `LittlewoodPair √a √b` (contrapositively forcing the entire degree-4 number field
     `ℚ(√2, √3) ⊆ Bad_{√2} ∩ Bad_{√3}` under `¬ LittlewoodPair √2 √3`).

4. **Universal Asymmetric Dual Ostrowski Valuation Splitting Across `(ℝ \ ℚ)²`
   (`universal_asymmetric_dual_ostrowski_valuation_exceeds_q`)**:
   - Proves with zero `Bad(ℝ)` hypothesis that for **every** `(α, β) ∈ (ℝ \ ℚ)²` and **every**
     prescribed scale split `2 ≤ u ≤ U`, circle pigeonhole on `ostrowskiSuffixFinset a u U` yields
     `Q_{u-1}(α) ≤ q < Q_{U+1}(α)` satisfying `u - 4 ≤ v_α(q)`,
     `q < Q_{U+1}(α) < Q_u(α) · Q'_{v_β(q)+3}(β) ≤ Q_{v_α(q)+4}(α) · Q'_{v_β(q)+3}(β)`, and
     `q ‖q α‖ ‖q β‖ < 2`.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Non-Periodic `GL₂(ℤ)` Gauss-Convergent Inhomogeneous Duality & Log-Free Balancing -/

private lemma cfAbsErr_signed_and_bounds_np {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    (cfDen b n : ℝ) * cfReal b - (cfNum b n : ℝ) = (-1 : ℝ) ^ n * cfAbsErr b n ∧
      0 < cfAbsErr b n ∧
      1 / (cfDen b (n + 2) : ℝ) < cfAbsErr b n ∧
      cfAbsErr b n < 1 / (cfDen b (n + 1) : ℝ) := by
  have hsign : (cfDen b n : ℝ) * cfReal b - (cfNum b n : ℝ) = (-1 : ℝ) ^ n * cfAbsErr b n := by
    dsimp [cfAbsErr, cfSignedErr]
    rw [← mul_assoc, ← pow_add, show n + n = 2 * n by omega, pow_mul]
    norm_num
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
      _ = 1 := by rw [← pow_add, show n + n = 2 * n by omega, pow_mul]; norm_num
  have hD_gt : (cfDen b (n + 1) : ℝ) < D := by dsimp [D]; linarith [mul_pos hθ.1 hQn_pos]
  have hD_lt_Qn2 : D < (cfDen b (n + 2) : ℝ) := by
    have hsum_le : cfDen b (n + 1) + cfDen b n ≤ cfDen b (n + 2) := by
      have hrec : cfDen b (n + 2) = b (n + 1) * cfDen b (n + 1) + cfDen b n := rfl
      have hmul : cfDen b (n + 1) ≤ b (n + 1) * cfDen b (n + 1) :=
        Nat.le_mul_of_pos_left _ (hb (n + 1))
      omega
    have hsum_real : (cfDen b (n + 1) : ℝ) + (cfDen b n : ℝ) ≤ (cfDen b (n + 2) : ℝ) := by
      exact_mod_cast hsum_le
    have hθQ : θ * (cfDen b n : ℝ) < (cfDen b n : ℝ) := by
      calc θ * (cfDen b n : ℝ) < 1 * (cfDen b n : ℝ) := mul_lt_mul_of_pos_right hθ.2 hQn_pos
        _ = (cfDen b n : ℝ) := one_mul _
    dsimp [D]; linarith
  refine ⟨hsign, ?_, ?_, ?_⟩
  · rw [hexact]; exact div_pos one_pos hD_pos
  · rw [hexact]; exact one_div_lt_one_div_of_lt hD_pos hD_lt_Qn2
  · rw [hexact]; exact one_div_lt_one_div_of_lt hQn1_pos hD_gt

private lemma cfDen_ge_add_two_np {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ n : ℕ, n + 2 ≤ cfDen b (n + 2)
  | 0 => by
      dsimp [cfDen]
      have : 1 ≤ b 1 * b 0 := Nat.mul_pos (hb 1) (hb 0)
      omega
  | n + 1 => by
      have ih := cfDen_ge_add_two_np hb n
      have hpos : 1 ≤ cfDen b (n + 1) := (cfDen_pos hb (n + 1)).1
      have hrec : cfDen b (n + 1 + 2) = b (n + 2) * cfDen b (n + 2) + cfDen b (n + 1) := rfl
      have hmul : n + 2 ≤ b (n + 2) * cfDen b (n + 2) :=
        le_trans ih (Nat.le_mul_of_pos_left _ (hb (n + 2)))
      rw [hrec]; omega

private lemma cfDen_le_succ_np {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (k : ℕ) :
    cfDen b k ≤ cfDen b (k + 1) := by
  rcases k with _ | m
  · dsimp [cfDen]; exact hb 0
  · have hrec : cfDen b (m + 1 + 1) = b (m + 1) * cfDen b (m + 1) + cfDen b m := rfl
    have hmul : cfDen b (m + 1) ≤ b (m + 1) * cfDen b (m + 1) :=
      Nat.le_mul_of_pos_left _ (hb (m + 1))
    rw [hrec]; omega

private lemma cfDen_mono_np {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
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
      · exact le_trans (ih (by omega)) (cfDen_le_succ_np hb j)

/-- **Forward Non-Periodic Gauss-Convergent Inhomogeneous Identity**:
for every partial-quotient sequence `b : ℕ → ℕ`, convergent index `k : ℕ`, integers `M, K : ℤ`,
and real `β : ℝ`, setting `R_k = P_k M - Q_k K`,
`Q_k β - R_k = (-1)^k M θ_k - Q_k ((M θ - β) - K)`. -/
theorem gauss_convergent_forward_inhomogeneous_identity (b : ℕ → ℕ) (k : ℕ) (M K : ℤ) (β : ℝ) :
    let R_k : ℤ := (cfNum b k : ℤ) * M - (cfDen b k : ℤ) * K
    (cfDen b k : ℝ) * β - (R_k : ℝ) =
      (-1 : ℝ) ^ k * (M : ℝ) * cfAbsErr b k -
        (cfDen b k : ℝ) * (((M : ℝ) * cfReal b - β) - (K : ℝ)) := by
  dsimp only [cfAbsErr, cfSignedErr]
  have heven : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, show k + k = 2 * k by omega, pow_mul]; norm_num
  push_cast
  calc (cfDen b k : ℝ) * β - ((cfNum b k : ℝ) * (M : ℝ) - (cfDen b k : ℝ) * (K : ℝ))
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (M : ℝ) *
          ((cfDen b k : ℝ) * cfReal b - (cfNum b k : ℝ)) -
        (cfDen b k : ℝ) * (((M : ℝ) * cfReal b - β) - (K : ℝ)) := by
          rw [heven]; ring
    _ = (-1 : ℝ) ^ k * (M : ℝ) *
          ((-1 : ℝ) ^ k * ((cfDen b k : ℝ) * cfReal b - (cfNum b k : ℝ))) -
        (cfDen b k : ℝ) * (((M : ℝ) * cfReal b - β) - (K : ℝ)) := by ring

/-- **Inverse Non-Periodic `GL₂(ℤ)` Gauss-Convergent Inhomogeneous Duality & Universal Product
Bound**:
for every partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`), convergent index `k : ℕ`,
integers `R₀, R₁ : ℤ`, and real `β : ℝ`, setting `e₀ = Q_k β - R₀`, `e₁ = Q_{k+1} β - R₁`,
`M_k = (-1)^k (Q_k R₁ - Q_{k+1} R₀)`, and `K_k = (-1)^k (P_k R₁ - P_{k+1} R₀)`:
1. `(M_k : ℝ) = (-1)^k (Q_{k+1} e₀ - Q_k e₁)`,
2. `((M_k : ℝ) · cfReal b - β) - (K_k : ℝ) = -(θ_{k+1} e₀ + θ_k e₁)`, and
3. `(M_k.natAbs : ℝ) · ‖(M_k : ℝ) · cfReal b - β‖ ≤ 4 · max(|e₀|, |e₁|)²` (zero `Bad(ℝ)` hypothesis). -/
theorem gauss_convergent_inverse_inhomogeneous_identity {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (k : ℕ) (R₀ R₁ : ℤ) (β : ℝ) :
    let e₀ : ℝ := (cfDen b k : ℝ) * β - (R₀ : ℝ)
    let e₁ : ℝ := (cfDen b (k + 1) : ℝ) * β - (R₁ : ℝ)
    let M_k : ℤ := (-1 : ℤ) ^ k * ((cfDen b k : ℤ) * R₁ - (cfDen b (k + 1) : ℤ) * R₀)
    let K_k : ℤ := (-1 : ℤ) ^ k * ((cfNum b k : ℤ) * R₁ - (cfNum b (k + 1) : ℤ) * R₀)
    (M_k : ℝ) = (-1 : ℝ) ^ k * ((cfDen b (k + 1) : ℝ) * e₀ - (cfDen b k : ℝ) * e₁) ∧
      (((M_k : ℝ) * cfReal b - β) - (K_k : ℝ) =
        -(cfAbsErr b (k + 1) * e₀ + cfAbsErr b k * e₁)) ∧
      (M_k.natAbs : ℝ) * nearestIntDist ((M_k : ℝ) * cfReal b - β) ≤
        4 * (max |e₀| |e₁|) ^ 2 := by
  dsimp only
  let e₀ : ℝ := (cfDen b k : ℝ) * β - (R₀ : ℝ)
  let e₁ : ℝ := (cfDen b (k + 1) : ℝ) * β - (R₁ : ℝ)
  let M_k : ℤ := (-1 : ℤ) ^ k * ((cfDen b k : ℤ) * R₁ - (cfDen b (k + 1) : ℤ) * R₀)
  let K_k : ℤ := (-1 : ℤ) ^ k * ((cfNum b k : ℤ) * R₁ - (cfNum b (k + 1) : ℤ) * R₀)
  have hM_eq : (M_k : ℝ) = (-1 : ℝ) ^ k * ((cfDen b (k + 1) : ℝ) * e₀ - (cfDen b k : ℝ) * e₁) := by
    dsimp [M_k, e₀, e₁]; push_cast; ring
  have hdet : (cfNum b (k + 1) : ℝ) * (cfDen b k : ℝ) -
      (cfNum b k : ℝ) * (cfDen b (k + 1) : ℝ) = (-1 : ℝ) ^ k := by
    exact_mod_cast cf_det_alternating b k
  have heven : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, show k + k = 2 * k by omega, pow_mul]; norm_num
  have herr_k := (cfAbsErr_signed_and_bounds_np hb k).1
  have herr_k1 := (cfAbsErr_signed_and_bounds_np hb (k + 1)).1
  have hR0 : (R₀ : ℝ) = (cfDen b k : ℝ) * β - e₀ := by dsimp [e₀]; ring
  have hR1 : (R₁ : ℝ) = (cfDen b (k + 1) : ℝ) * β - e₁ := by dsimp [e₁]; ring
  have hK_eq :
      ((M_k : ℝ) * cfReal b - β) - (K_k : ℝ) =
        -(cfAbsErr b (k + 1) * e₀ + cfAbsErr b k * e₁) := by
    have hcast :
        ((M_k : ℝ) * cfReal b - (K_k : ℝ)) =
          (-1 : ℝ) ^ k *
            (((cfDen b k : ℝ) * cfReal b - (cfNum b k : ℝ)) * (R₁ : ℝ) -
              ((cfDen b (k + 1) : ℝ) * cfReal b - (cfNum b (k + 1) : ℝ)) * (R₀ : ℝ)) := by
      dsimp [M_k, K_k]; push_cast; ring
    have hbeta_part :
        (-1 : ℝ) ^ k *
          (((cfDen b k : ℝ) * cfReal b - (cfNum b k : ℝ)) * ((cfDen b (k + 1) : ℝ) * β) -
            ((cfDen b (k + 1) : ℝ) * cfReal b - (cfNum b (k + 1) : ℝ)) * ((cfDen b k : ℝ) * β)) =
          β := by
      calc (-1 : ℝ) ^ k *
            (((cfDen b k : ℝ) * cfReal b - (cfNum b k : ℝ)) * ((cfDen b (k + 1) : ℝ) * β) -
              ((cfDen b (k + 1) : ℝ) * cfReal b - (cfNum b (k + 1) : ℝ)) * ((cfDen b k : ℝ) * β))
          = (-1 : ℝ) ^ k *
              ((cfNum b (k + 1) : ℝ) * (cfDen b k : ℝ) -
                (cfNum b k : ℝ) * (cfDen b (k + 1) : ℝ)) * β := by ring
        _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * β := by rw [hdet]
        _ = β := by rw [heven, one_mul]
    have herr_part :
        (-1 : ℝ) ^ k *
          (-((cfDen b k : ℝ) * cfReal b - (cfNum b k : ℝ)) * e₁ +
            ((cfDen b (k + 1) : ℝ) * cfReal b - (cfNum b (k + 1) : ℝ)) * e₀) =
          -(cfAbsErr b (k + 1) * e₀ + cfAbsErr b k * e₁) := by
      rw [herr_k, herr_k1, pow_succ (-1 : ℝ) k]
      calc (-1 : ℝ) ^ k *
            (-((-1 : ℝ) ^ k * cfAbsErr b k) * e₁ +
              ((-1 : ℝ) ^ k * (-1 : ℝ) * cfAbsErr b (k + 1)) * e₀)
          = -((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (cfAbsErr b (k + 1) * e₀ + cfAbsErr b k * e₁) := by
              ring
        _ = -(cfAbsErr b (k + 1) * e₀ + cfAbsErr b k * e₁) := by rw [heven]; linarith
    calc ((M_k : ℝ) * cfReal b - β) - (K_k : ℝ)
        = ((M_k : ℝ) * cfReal b - (K_k : ℝ)) - β := by ring
      _ = (-1 : ℝ) ^ k *
            (((cfDen b k : ℝ) * cfReal b - (cfNum b k : ℝ)) * ((cfDen b (k + 1) : ℝ) * β - e₁) -
              ((cfDen b (k + 1) : ℝ) * cfReal b - (cfNum b (k + 1) : ℝ)) *
                ((cfDen b k : ℝ) * β - e₀)) - β := by
            rw [hcast, hR0, hR1]
      _ = (-1 : ℝ) ^ k *
            (((cfDen b k : ℝ) * cfReal b - (cfNum b k : ℝ)) * ((cfDen b (k + 1) : ℝ) * β) -
              ((cfDen b (k + 1) : ℝ) * cfReal b - (cfNum b (k + 1) : ℝ)) *
                ((cfDen b k : ℝ) * β)) +
          (-1 : ℝ) ^ k *
            (-((cfDen b k : ℝ) * cfReal b - (cfNum b k : ℝ)) * e₁ +
              ((cfDen b (k + 1) : ℝ) * cfReal b - (cfNum b (k + 1) : ℝ)) * e₀) - β := by ring
      _ = -(cfAbsErr b (k + 1) * e₀ + cfAbsErr b k * e₁) := by
            rw [hbeta_part, herr_part]; ring
  refine ⟨hM_eq, hK_eq, ?_⟩
  let E : ℝ := max |e₀| |e₁|
  have hE_nonneg : 0 ≤ E := le_trans (abs_nonneg e₀) (le_max_left _ _)
  have he0_le : |e₀| ≤ E := le_max_left _ _
  have he1_le : |e₁| ≤ E := le_max_right _ _
  have hQk_pos : (0 : ℝ) < (cfDen b k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb k).1
  have hQk1_pos : (0 : ℝ) < (cfDen b (k + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (k + 1)).1
  have hQk2_pos : (0 : ℝ) < (cfDen b (k + 2) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (k + 2)).1
  have hQk_le : (cfDen b k : ℝ) ≤ (cfDen b (k + 1) : ℝ) := by
    exact_mod_cast cfDen_le_succ_np hb k
  have hQk1_le : (cfDen b (k + 1) : ℝ) ≤ (cfDen b (k + 2) : ℝ) := by
    exact_mod_cast cfDen_le_succ_np hb (k + 1)
  have hM_abs : (M_k.natAbs : ℝ) ≤ 2 * (cfDen b (k + 1) : ℝ) * E := by
    have hnat_abs : (M_k.natAbs : ℝ) = |(M_k : ℝ)| := by simp
    rw [hnat_abs, hM_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc |(cfDen b (k + 1) : ℝ) * e₀ - (cfDen b k : ℝ) * e₁|
        ≤ |(cfDen b (k + 1) : ℝ) * e₀| + |(cfDen b k : ℝ) * e₁| := abs_sub _ _
      _ = (cfDen b (k + 1) : ℝ) * |e₀| + (cfDen b k : ℝ) * |e₁| := by
          rw [abs_mul, abs_mul, abs_of_pos hQk1_pos, abs_of_pos hQk_pos]
      _ ≤ (cfDen b (k + 1) : ℝ) * E + (cfDen b (k + 1) : ℝ) * E :=
          add_le_add (mul_le_mul_of_nonneg_left he0_le (le_of_lt hQk1_pos))
            (mul_le_mul hQk_le he1_le (abs_nonneg _) (le_of_lt hQk1_pos))
      _ = 2 * (cfDen b (k + 1) : ℝ) * E := by ring
  have hθ_sum_le : cfAbsErr b (k + 1) + cfAbsErr b k ≤ 2 / (cfDen b (k + 1) : ℝ) := by
    have h1 : cfAbsErr b (k + 1) ≤ 1 / (cfDen b (k + 2) : ℝ) :=
      le_of_lt (cfAbsErr_signed_and_bounds_np hb (k + 1)).2.2.2
    have h2 : cfAbsErr b k ≤ 1 / (cfDen b (k + 1) : ℝ) :=
      le_of_lt (cfAbsErr_signed_and_bounds_np hb k).2.2.2
    have h3 : 1 / (cfDen b (k + 2) : ℝ) ≤ 1 / (cfDen b (k + 1) : ℝ) :=
      one_div_le_one_div_of_le hQk1_pos hQk1_le
    rw [show (2 : ℝ) / (cfDen b (k + 1) : ℝ) =
      1 / (cfDen b (k + 1) : ℝ) + 1 / (cfDen b (k + 1) : ℝ) by ring]
    exact add_le_add (le_trans h1 h3) h2
  have hnd_le : nearestIntDist ((M_k : ℝ) * cfReal b - β) ≤ (2 / (cfDen b (k + 1) : ℝ)) * E := by
    have h1 := nearestIntDist_le_abs_sub_int ((M_k : ℝ) * cfReal b - β) K_k
    rw [hK_eq, abs_neg] at h1
    have hθk_pos := le_of_lt (cfAbsErr_signed_and_bounds_np hb k).2.1
    have hθk1_pos := le_of_lt (cfAbsErr_signed_and_bounds_np hb (k + 1)).2.1
    calc nearestIntDist ((M_k : ℝ) * cfReal b - β)
        ≤ |cfAbsErr b (k + 1) * e₀ + cfAbsErr b k * e₁| := h1
      _ ≤ |cfAbsErr b (k + 1) * e₀| + |cfAbsErr b k * e₁| := abs_add_le _ _
      _ = cfAbsErr b (k + 1) * |e₀| + cfAbsErr b k * |e₁| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hθk1_pos, abs_of_nonneg hθk_pos]
      _ ≤ cfAbsErr b (k + 1) * E + cfAbsErr b k * E :=
          add_le_add (mul_le_mul_of_nonneg_left he0_le hθk1_pos)
            (mul_le_mul_of_nonneg_left he1_le hθk_pos)
      _ = (cfAbsErr b (k + 1) + cfAbsErr b k) * E := by ring
      _ ≤ (2 / (cfDen b (k + 1) : ℝ)) * E :=
          mul_le_mul_of_nonneg_right hθ_sum_le hE_nonneg
  calc (M_k.natAbs : ℝ) * nearestIntDist ((M_k : ℝ) * cfReal b - β)
      ≤ (2 * (cfDen b (k + 1) : ℝ) * E) * ((2 / (cfDen b (k + 1) : ℝ)) * E) :=
        mul_le_mul hM_abs hnd_le (nearestIntDist_nonneg _) (by positivity)
    _ = 4 * ((cfDen b (k + 1) : ℝ) / (cfDen b (k + 1) : ℝ)) * E ^ 2 := by ring
    _ = 4 * E ^ 2 := by rw [div_self (ne_of_gt hQk1_pos), mul_one]

/-- **Quantitative Log-Free Non-Periodic Gauss-Convergent Balancing Step**:
for any partial-quotient sequence `b : ℕ → ℕ` with `1 ≤ b n ≤ B`, any `β : ℝ`, `m ≥ 1`, and
`0 < ε ≤ 1`, if either `m ‖m θ - β‖ < ε` or `m ‖m θ + β‖ < ε` (`θ = cfReal b`), there exists a
convergent index `k : ℕ` satisfying:
1. `(m : ℝ) / √ε ≤ Q_{k+1}` and `(m : ℝ) / ((B + 1) √ε) ≤ Q_k`,
2. `‖Q_k β‖ < 2 √ε`,
3. `‖Q_{k+1} β‖ < (B + 2) √ε`, and
4. `Q_k · ‖Q_k θ‖ · ‖Q_k β‖ < 2 √ε`. -/
theorem gauss_convergent_balancing_step {b : ℕ → ℕ} {B : ℕ}
    (hb : ∀ n, 1 ≤ b n) (hB : ∀ n, b n ≤ B)
    (β : ℝ) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hit : (m : ℝ) * nearestIntDist ((m : ℝ) * cfReal b - β) < ε ∨
      (m : ℝ) * nearestIntDist ((m : ℝ) * cfReal b + β) < ε) :
    ∃ k : ℕ,
      (m : ℝ) / Real.sqrt ε ≤ (cfDen b (k + 1) : ℝ) ∧
      (m : ℝ) / (((B : ℝ) + 1) * Real.sqrt ε) ≤ (cfDen b k : ℝ) ∧
      nearestIntDist ((cfDen b k : ℝ) * β) < 2 * Real.sqrt ε ∧
      nearestIntDist ((cfDen b (k + 1) : ℝ) * β) < ((B : ℝ) + 2) * Real.sqrt ε ∧
      (cfDen b k : ℝ) * nearestIntDist ((cfDen b k : ℝ) * cfReal b) *
        nearestIntDist ((cfDen b k : ℝ) * β) < 2 * Real.sqrt ε := by
  classical
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hsq_le1 : Real.sqrt ε ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε_le1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let T : ℝ := (m : ℝ) / Real.sqrt ε
  have hT_ge1 : 1 ≤ T := by
    dsimp [T]
    rw [one_le_div hsq_pos]
    exact le_trans hsq_le1 hm_ge1
  have hex : ∃ k : ℕ, T ≤ (cfDen b (k + 1) : ℝ) := by
    let c := Nat.ceil T + 1
    refine ⟨c, ?_⟩
    have h1 : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
    have h2 : c + 1 ≤ cfDen b (c + 1) := cfDen_ge_add_two_np hb (Nat.ceil T)
    have h2r : (c : ℝ) + 1 ≤ (cfDen b (c + 1) : ℝ) := by exact_mod_cast h2
    dsimp [c] at h2r; push_cast at h2r; linarith
  let k := Nat.find hex
  have hk_spec : T ≤ (cfDen b (k + 1) : ℝ) := Nat.find_spec hex
  have hQk_le_T : (cfDen b k : ℝ) ≤ T := by
    rcases eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0]; dsimp [cfDen]; push_cast; exact hT_ge1
    · have hmin := Nat.find_min hex (show k - 1 < k by omega)
      push Not at hmin
      rw [show k - 1 + 1 = k by omega] at hmin
      exact le_of_lt hmin
  have hB1_pos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  have hQk1_le_B : cfDen b (k + 1) ≤ (B + 1) * cfDen b k :=
    cfDen_le_mul_succ_of_le hb hB k
  have hQk1_le_BT : (cfDen b (k + 1) : ℝ) ≤ ((B : ℝ) + 1) * T := by
    have hr : (cfDen b (k + 1) : ℝ) ≤ ((B : ℝ) + 1) * (cfDen b k : ℝ) := by
      exact_mod_cast hQk1_le_B
    exact le_trans hr (mul_le_mul_of_nonneg_left hQk_le_T (le_of_lt hB1_pos))
  have hQk_ge : (m : ℝ) / (((B : ℝ) + 1) * Real.sqrt ε) ≤ (cfDen b k : ℝ) := by
    rw [div_le_iff₀ (mul_pos hB1_pos hsq_pos)]
    have h1 : (m : ℝ) ≤ (cfDen b (k + 1) : ℝ) * Real.sqrt ε :=
      (div_le_iff₀ hsq_pos).mp hk_spec
    have hr : (cfDen b (k + 1) : ℝ) ≤ ((B : ℝ) + 1) * (cfDen b k : ℝ) := by
      exact_mod_cast hQk1_le_B
    calc (m : ℝ) ≤ (cfDen b (k + 1) : ℝ) * Real.sqrt ε := h1
      _ ≤ (((B : ℝ) + 1) * (cfDen b k : ℝ)) * Real.sqrt ε :=
          mul_le_mul_of_nonneg_right hr (le_of_lt hsq_pos)
      _ = (cfDen b k : ℝ) * (((B : ℝ) + 1) * Real.sqrt ε) := by ring
  have hfor_gamma :
      ∀ γ : ℝ, (m : ℝ) * nearestIntDist ((m : ℝ) * cfReal b - γ) < ε →
        nearestIntDist ((cfDen b k : ℝ) * γ) < 2 * Real.sqrt ε ∧
          nearestIntDist ((cfDen b (k + 1) : ℝ) * γ) < ((B : ℝ) + 2) * Real.sqrt ε := by
    intro γ hγ
    let K_int : ℤ := round ((m : ℝ) * cfReal b - γ)
    have hδ_lt : |((m : ℝ) * cfReal b - γ) - (K_int : ℝ)| < ε / (m : ℝ) := by
      have hnd : nearestIntDist ((m : ℝ) * cfReal b - γ) =
          |((m : ℝ) * cfReal b - γ) - (K_int : ℝ)| := rfl
      rw [← hnd, lt_div_iff₀ hm_pos, mul_comm]
      exact hγ
    have hQk1_pos : (0 : ℝ) < (cfDen b (k + 1) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (k + 1)).1
    have hQk2_pos : (0 : ℝ) < (cfDen b (k + 2) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (k + 2)).1
    have hQk_pos : (0 : ℝ) < (cfDen b k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb k).1
    have hT_eps : T * (ε / (m : ℝ)) = Real.sqrt ε := by
      dsimp [T]
      have hsq2 : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt (le_of_lt hε_pos)
      calc ((m : ℝ) / Real.sqrt ε) * (ε / (m : ℝ))
          = ((m : ℝ) / (m : ℝ)) * ((Real.sqrt ε * Real.sqrt ε) / Real.sqrt ε) := by
              rw [hsq2]; ring
        _ = 1 * Real.sqrt ε := by
              rw [div_self (ne_of_gt hm_pos), mul_div_cancel_right₀ _ (ne_of_gt hsq_pos)]
        _ = Real.sqrt ε := one_mul _
    have hm_div_Qk1 : (m : ℝ) / (cfDen b (k + 1) : ℝ) ≤ Real.sqrt ε := by
      rw [div_le_iff₀ hQk1_pos]
      have := (div_le_iff₀ hsq_pos).mp hk_spec
      linarith
    have hm_div_Qk2 : (m : ℝ) / (cfDen b (k + 2) : ℝ) ≤ Real.sqrt ε := by
      have hle12 : (cfDen b (k + 1) : ℝ) ≤ (cfDen b (k + 2) : ℝ) := by
        exact_mod_cast cfDen_le_succ_np hb (k + 1)
      exact le_trans (div_le_div_of_nonneg_left (le_of_lt hm_pos) hQk1_pos hle12) hm_div_Qk1
    -- Bound `‖Q_k γ‖`
    have hbd_k : nearestIntDist ((cfDen b k : ℝ) * γ) < 2 * Real.sqrt ε := by
      let R_k : ℤ := (cfNum b k : ℤ) * (m : ℤ) - (cfDen b k : ℤ) * K_int
      have hf := gauss_convergent_forward_inhomogeneous_identity b k (m : ℤ) K_int γ
      dsimp only at hf
      rw [Int.cast_natCast] at hf
      have hnd := nearestIntDist_le_abs_sub_int ((cfDen b k : ℝ) * γ) R_k
      rw [hf] at hnd
      have hθk_lt : cfAbsErr b k < 1 / (cfDen b (k + 1) : ℝ) :=
        (cfAbsErr_signed_and_bounds_np hb k).2.2.2
      have hθk_pos : 0 < cfAbsErr b k := (cfAbsErr_signed_and_bounds_np hb k).2.1
      have hterm1 : |(-1 : ℝ) ^ k * (m : ℝ) * cfAbsErr b k| < Real.sqrt ε := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos hm_pos, abs_of_pos hθk_pos]
        calc (m : ℝ) * cfAbsErr b k < (m : ℝ) * (1 / (cfDen b (k + 1) : ℝ)) :=
              mul_lt_mul_of_pos_left hθk_lt hm_pos
          _ = (m : ℝ) / (cfDen b (k + 1) : ℝ) := mul_one_div _ _
          _ ≤ Real.sqrt ε := hm_div_Qk1
      have hterm2 : |(cfDen b k : ℝ) * (((m : ℝ) * cfReal b - γ) - (K_int : ℝ))| <
          Real.sqrt ε := by
        rw [abs_mul, abs_of_pos hQk_pos]
        calc (cfDen b k : ℝ) * |((m : ℝ) * cfReal b - γ) - (K_int : ℝ)|
            < (cfDen b k : ℝ) * (ε / (m : ℝ)) := mul_lt_mul_of_pos_left hδ_lt hQk_pos
          _ ≤ T * (ε / (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hQk_le_T (le_of_lt (div_pos hε_pos hm_pos))
          _ = Real.sqrt ε := hT_eps
      linarith [abs_sub ((-1 : ℝ) ^ k * (m : ℝ) * cfAbsErr b k)
        ((cfDen b k : ℝ) * (((m : ℝ) * cfReal b - γ) - (K_int : ℝ)))]
    -- Bound `‖Q_{k+1} γ‖`
    have hbd_k1 : nearestIntDist ((cfDen b (k + 1) : ℝ) * γ) < ((B : ℝ) + 2) * Real.sqrt ε := by
      let R_k1 : ℤ := (cfNum b (k + 1) : ℤ) * (m : ℤ) - (cfDen b (k + 1) : ℤ) * K_int
      have hf := gauss_convergent_forward_inhomogeneous_identity b (k + 1) (m : ℤ) K_int γ
      dsimp only at hf
      rw [Int.cast_natCast] at hf
      have hnd := nearestIntDist_le_abs_sub_int ((cfDen b (k + 1) : ℝ) * γ) R_k1
      rw [hf] at hnd
      have hθk1_lt : cfAbsErr b (k + 1) < 1 / (cfDen b (k + 2) : ℝ) :=
        (cfAbsErr_signed_and_bounds_np hb (k + 1)).2.2.2
      have hθk1_pos : 0 < cfAbsErr b (k + 1) := (cfAbsErr_signed_and_bounds_np hb (k + 1)).2.1
      have hterm1 : |(-1 : ℝ) ^ (k + 1) * (m : ℝ) * cfAbsErr b (k + 1)| < Real.sqrt ε := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos hm_pos, abs_of_pos hθk1_pos]
        calc (m : ℝ) * cfAbsErr b (k + 1) < (m : ℝ) * (1 / (cfDen b (k + 2) : ℝ)) :=
              mul_lt_mul_of_pos_left hθk1_lt hm_pos
          _ = (m : ℝ) / (cfDen b (k + 2) : ℝ) := mul_one_div _ _
          _ ≤ Real.sqrt ε := hm_div_Qk2
      have hterm2 : |(cfDen b (k + 1) : ℝ) * (((m : ℝ) * cfReal b - γ) - (K_int : ℝ))| <
          ((B : ℝ) + 1) * Real.sqrt ε := by
        rw [abs_mul, abs_of_pos hQk1_pos]
        calc (cfDen b (k + 1) : ℝ) * |((m : ℝ) * cfReal b - γ) - (K_int : ℝ)|
            < (cfDen b (k + 1) : ℝ) * (ε / (m : ℝ)) := mul_lt_mul_of_pos_left hδ_lt hQk1_pos
          _ ≤ (((B : ℝ) + 1) * T) * (ε / (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hQk1_le_BT (le_of_lt (div_pos hε_pos hm_pos))
          _ = ((B : ℝ) + 1) * (T * (ε / (m : ℝ))) := by ring
          _ = ((B : ℝ) + 1) * Real.sqrt ε := by rw [hT_eps]
      linarith [abs_sub ((-1 : ℝ) ^ (k + 1) * (m : ℝ) * cfAbsErr b (k + 1))
        ((cfDen b (k + 1) : ℝ) * (((m : ℝ) * cfReal b - γ) - (K_int : ℝ)))]
    exact ⟨hbd_k, hbd_k1⟩
  have hboth : nearestIntDist ((cfDen b k : ℝ) * β) < 2 * Real.sqrt ε ∧
      nearestIntDist ((cfDen b (k + 1) : ℝ) * β) < ((B : ℝ) + 2) * Real.sqrt ε := by
    rcases hit with hminus | hplus
    · exact hfor_gamma β hminus
    · have hminus' : (m : ℝ) * nearestIntDist ((m : ℝ) * cfReal b - (-β)) < ε := by
        simpa [sub_neg_eq_add] using hplus
      obtain ⟨h1, h2⟩ := hfor_gamma (-β) hminus'
      rw [mul_neg, nearestIntDist_neg] at h1 h2
      exact ⟨h1, h2⟩
  have hQk_θ_le1 : (cfDen b k : ℝ) * nearestIntDist ((cfDen b k : ℝ) * cfReal b) < 1 := by
    have hQk_pos : (0 : ℝ) < (cfDen b k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb k).1
    have hQk1_pos : (0 : ℝ) < (cfDen b (k + 1) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (k + 1)).1
    have hnd_θ : nearestIntDist ((cfDen b k : ℝ) * cfReal b) ≤ cfAbsErr b k := by
      have h1 := nearestIntDist_le_abs_sub_int ((cfDen b k : ℝ) * cfReal b) (cfNum b k : ℤ)
      rw [Int.cast_natCast, (cfAbsErr_signed_and_bounds_np hb k).1, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (cfAbsErr_signed_and_bounds_np hb k).2.1] at h1
      exact h1
    have hθ_lt : cfAbsErr b k < 1 / (cfDen b (k + 1) : ℝ) :=
      (cfAbsErr_signed_and_bounds_np hb k).2.2.2
    have hle_den : (cfDen b k : ℝ) ≤ (cfDen b (k + 1) : ℝ) := by
      exact_mod_cast cfDen_le_succ_np hb k
    calc (cfDen b k : ℝ) * nearestIntDist ((cfDen b k : ℝ) * cfReal b)
        < (cfDen b k : ℝ) * (1 / (cfDen b (k + 1) : ℝ)) :=
          mul_lt_mul_of_pos_left (lt_of_le_of_lt hnd_θ hθ_lt) hQk_pos
      _ = (cfDen b k : ℝ) / (cfDen b (k + 1) : ℝ) := mul_one_div _ _
      _ ≤ 1 := (div_le_one hQk1_pos).mpr hle_den
  have hprod_lt :
      (cfDen b k : ℝ) * nearestIntDist ((cfDen b k : ℝ) * cfReal b) *
        nearestIntDist ((cfDen b k : ℝ) * β) < 2 * Real.sqrt ε := by
    calc (cfDen b k : ℝ) * nearestIntDist ((cfDen b k : ℝ) * cfReal b) *
          nearestIntDist ((cfDen b k : ℝ) * β)
        ≤ 1 * nearestIntDist ((cfDen b k : ℝ) * β) :=
          mul_le_mul_of_nonneg_right (le_of_lt hQk_θ_le1) (nearestIntDist_nonneg _)
      _ = nearestIntDist ((cfDen b k : ℝ) * β) := one_mul _
      _ < 2 * Real.sqrt ε := hboth.1
  exact ⟨k, hk_spec, hQk_ge, hboth.1, hboth.2, hprod_lt⟩

/-! ## Section 2: Non-Periodic Three-Way Equivalence on `Bad(ℝ)` & Rational-Affine Orbit Syndeticity -/

/-- Simultaneous 2D Gauss-convergent window origin clustering
`liminf_{k → ∞} max(‖Q_k(α) β‖, ‖Q_{k+1}(α) β‖) = 0` (requiring no periodicity or Pell unit). -/
def GaussWindowOriginCluster (α β : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∀ K₀ : ℕ, ∃ k ≥ K₀,
    max (nearestIntDist ((gaussConvDen α k : ℝ) * β))
      (nearestIntDist ((gaussConvDen α (k + 1) : ℝ) * β)) < δ

private lemma fract_irrational_bounds_np {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) :
    (∀ r : ℚ, (r : ℝ) ≠ Int.fract α) ∧ 0 < Int.fract α ∧ Int.fract α < 1 := by
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr
    apply hirr (r + (⌊α⌋ : ℚ))
    push_cast; rw [hr]; exact Int.fract_add_floor α
  have hf_pos : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  exact ⟨hfirr, hf_pos, Int.fract_lt_one α⟩

private lemma nearestIntDist_int_mul_sub_eq_fract_np (α β : ℝ) (M : ℤ) :
    nearestIntDist ((M : ℝ) * α - β) = nearestIntDist ((M : ℝ) * Int.fract α - β) := by
  have hid : (M : ℝ) * α - β = ((M : ℝ) * Int.fract α - β) + ((M * ⌊α⌋ : ℤ) : ℝ) := by
    have h1 := Int.fract_add_floor α
    push_cast
    linarith [congrArg ((M : ℝ) * ·) h1]
  rw [hid, nearestIntDist_add_int]

private lemma nearestIntDist_nat_mul_le_np (n : ℕ) (x : ℝ) :
    nearestIntDist ((n : ℝ) * x) ≤ (n : ℝ) * nearestIntDist x := by
  let k : ℤ := round x
  have hnd : nearestIntDist x = |x - (k : ℝ)| := rfl
  have h1 := nearestIntDist_le_abs_sub_int ((n : ℝ) * x) ((n : ℤ) * k)
  have hid : (n : ℝ) * x - (((n : ℤ) * k : ℤ) : ℝ) = (n : ℝ) * (x - (k : ℝ)) := by
    push_cast; ring
  rw [hid, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), ← hnd] at h1
  exact h1

private lemma nearestIntDist_natAbs_mul_eq (z : ℤ) (x : ℝ) :
    nearestIntDist ((z.natAbs : ℝ) * x) = nearestIntDist ((z : ℝ) * x) := by
  rcases Int.natAbs_eq z with h | h
  · conv_rhs => rw [h]
    rw [Int.cast_natCast]
  · conv_rhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, neg_mul, nearestIntDist_neg]

private lemma exists_pos_lower_bound_int_ball (α β : ℝ)
    (hlin : ∀ m k₀ : ℤ, (m : ℝ) * α - (k₀ : ℝ) ≠ β) (M_cap : ℕ) :
    ∃ μ > (0 : ℝ), ∀ M : ℤ, M.natAbs < M_cap → μ ≤ nearestIntDist ((M : ℝ) * α - β) := by
  let S : Finset ℤ := Finset.Icc (-(M_cap : ℤ)) (M_cap : ℤ)
  have h0_mem : (0 : ℤ) ∈ S := by
    simp only [S, Finset.mem_Icc]
    exact ⟨by omega, by omega⟩
  let f : ℤ → ℝ := fun M => nearestIntDist ((M : ℝ) * α - β)
  let μ : ℝ := S.inf' ⟨0, h0_mem⟩ f
  have hμ_pos : 0 < μ := by
    obtain ⟨M, _, hM_eq⟩ := Finset.exists_mem_eq_inf' ⟨0, h0_mem⟩ f
    change μ = f M at hM_eq
    rw [hM_eq]
    have hne0 : f M ≠ 0 := by
      intro hz
      have hround : |((M : ℝ) * α - β) - (round ((M : ℝ) * α - β) : ℝ)| = 0 := hz
      have heq := sub_eq_zero.mp (abs_eq_zero.mp hround)
      exact hlin M (round ((M : ℝ) * α - β)) (by linarith)
    exact lt_of_le_of_ne (nearestIntDist_nonneg _) (Ne.symm hne0)
  refine ⟨μ, hμ_pos, fun M hM_lt => ?_⟩
  have hM_mem : M ∈ S := by
    simp only [S, Finset.mem_Icc]
    exact ⟨by omega, by omega⟩
  exact Finset.inf'_le f hM_mem

/-- **Universal Inverse Transference from 2D Gauss-Convergent Window Clustering to 1D Twisted
Inhomogeneous Decay on `ℝ \ ℚ`**:
for **every** irrational `α ∈ ℝ \ ℚ` (zero `Bad(ℝ)` hypothesis) and **every** `β ∉ ℤα + ℤ`,
`GaussWindowOriginCluster α β → TwistedInhomogeneousDecayReal α β`. -/
theorem twistedInhomogeneousDecayReal_of_gaussWindowOriginCluster {α β : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α)
    (hlin : ∀ m k₀ : ℤ, (m : ℝ) * α - (k₀ : ℝ) ≠ β)
    (hclust : GaussWindowOriginCluster α β) :
    TwistedInhomogeneousDecayReal α β := by
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds_np hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hcf : cfReal b = Int.fract α := cfReal_gaussPQ_eq hfirr hf0 hf1
  intro ε hε M₀
  let M_cap : ℕ := max M₀ 1
  obtain ⟨μ, hμ_pos, hμ_ball⟩ := exists_pos_lower_bound_int_ball α β hlin M_cap
  let δ : ℝ := min (μ / 4) (Real.sqrt (ε / 8))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨k, _, hmax_lt⟩ := hclust δ hδ_pos 1
  let R₀ : ℤ := round ((cfDen b k : ℝ) * β)
  let R₁ : ℤ := round ((cfDen b (k + 1) : ℝ) * β)
  let e₀ : ℝ := (cfDen b k : ℝ) * β - (R₀ : ℝ)
  let e₁ : ℝ := (cfDen b (k + 1) : ℝ) * β - (R₁ : ℝ)
  have hE_lt : max |e₀| |e₁| < δ := hmax_lt
  let M_k : ℤ := (-1 : ℤ) ^ k * ((cfDen b k : ℤ) * R₁ - (cfDen b (k + 1) : ℤ) * R₀)
  let K_k : ℤ := (-1 : ℤ) ^ k * ((cfNum b k : ℤ) * R₁ - (cfNum b (k + 1) : ℤ) * R₀)
  obtain ⟨_, hK_eq, hprod_le⟩ := gauss_convergent_inverse_inhomogeneous_identity hb k R₀ R₁ β
  have hnd_eq : nearestIntDist ((M_k : ℝ) * α - β) = nearestIntDist ((M_k : ℝ) * cfReal b - β) := by
    rw [nearestIntDist_int_mul_sub_eq_fract_np, hcf]
  have hnd_lt_μ : nearestIntDist ((M_k : ℝ) * α - β) < μ := by
    rw [hnd_eq]
    have h1 := nearestIntDist_le_abs_sub_int ((M_k : ℝ) * cfReal b - β) K_k
    rw [hK_eq, abs_neg] at h1
    have hθk_lt := (cfAbsErr_signed_and_bounds_np hb k).2.2.2
    have hθk1_lt := (cfAbsErr_signed_and_bounds_np hb (k + 1)).2.2.2
    have hθk_pos := (cfAbsErr_signed_and_bounds_np hb k).2.1
    have hθk1_pos := (cfAbsErr_signed_and_bounds_np hb (k + 1)).2.1
    have hQ_ge1 : (1 : ℝ) ≤ (cfDen b (k + 1) : ℝ) := by exact_mod_cast (cfDen_pos hb (k + 1)).1
    have hQ2_ge1 : (1 : ℝ) ≤ (cfDen b (k + 2) : ℝ) := by exact_mod_cast (cfDen_pos hb (k + 2)).1
    have hθk_le1 : cfAbsErr b k ≤ 1 :=
      le_trans (le_of_lt hθk_lt) ((div_le_one (lt_of_lt_of_le zero_lt_one hQ_ge1)).mpr hQ_ge1)
    have hθk1_le1 : cfAbsErr b (k + 1) ≤ 1 :=
      le_trans (le_of_lt hθk1_lt) ((div_le_one (lt_of_lt_of_le zero_lt_one hQ2_ge1)).mpr hQ2_ge1)
    have he0_le : |e₀| ≤ max |e₀| |e₁| := le_max_left _ _
    have he1_le : |e₁| ≤ max |e₀| |e₁| := le_max_right _ _
    have hE_nonneg : 0 ≤ max |e₀| |e₁| := le_trans (abs_nonneg e₀) he0_le
    have hsum_le : |cfAbsErr b (k + 1) * e₀ + cfAbsErr b k * e₁| ≤ 2 * max |e₀| |e₁| := by
      calc |cfAbsErr b (k + 1) * e₀ + cfAbsErr b k * e₁|
          ≤ |cfAbsErr b (k + 1) * e₀| + |cfAbsErr b k * e₁| := abs_add_le _ _
        _ = cfAbsErr b (k + 1) * |e₀| + cfAbsErr b k * |e₁| := by
            rw [abs_mul, abs_mul, abs_of_pos hθk1_pos, abs_of_pos hθk_pos]
        _ ≤ 1 * max |e₀| |e₁| + 1 * max |e₀| |e₁| :=
            add_le_add (mul_le_mul hθk1_le1 he0_le (abs_nonneg _) zero_le_one)
              (mul_le_mul hθk_le1 he1_le (abs_nonneg _) zero_le_one)
        _ = 2 * max |e₀| |e₁| := by ring
    have hδ_le_μ4 : δ ≤ μ / 4 := min_le_left _ _
    linarith
  have hM_ge_cap : M_cap ≤ M_k.natAbs := by
    by_contra hlt; push Not at hlt
    have := hμ_ball M_k hlt
    linarith
  have hδ_le_sq : δ ≤ Real.sqrt (ε / 8) := min_le_right _ _
  have hE2_lt : (max |e₀| |e₁|) ^ 2 < ε / 8 := by
    have hE_lt_sq : max |e₀| |e₁| < Real.sqrt (ε / 8) := lt_of_lt_of_le hE_lt hδ_le_sq
    have hE_nn : 0 ≤ max |e₀| |e₁| := le_trans (abs_nonneg e₀) (le_max_left _ _)
    calc (max |e₀| |e₁|) ^ 2 < (Real.sqrt (ε / 8)) ^ 2 :=
          pow_lt_pow_left₀ hE_lt_sq hE_nn (by decide)
      _ = ε / 8 := Real.sq_sqrt (by positivity)
  refine ⟨M_k, le_trans (le_max_left M₀ 1) hM_ge_cap, le_trans (le_max_right M₀ 1) hM_ge_cap, ?_⟩
  rw [hnd_eq]
  linarith

/-- **Forward Non-Periodic `Bad(ℝ)` Transference from Twisted Inhomogeneous Decay to 2D
Gauss-Convergent Window Clustering & `LittlewoodPair`**:
for **every** `α ∈ Bad(ℝ)` and **every** `β ∈ ℝ`, `TwistedInhomogeneousDecayReal α β`
unconditionally implies both `GaussWindowOriginCluster α β` and `LittlewoodPair α β`. -/
theorem bad_gaussWindow_and_littlewoodPair_of_twistedInhomogeneousDecayReal {α : ℝ}
    (hbad : IsBadlyApproxReal α) {β : ℝ} (htwist : TwistedInhomogeneousDecayReal α β) :
    GaussWindowOriginCluster α β ∧ LittlewoodPair α β := by
  obtain ⟨hirr, B, hB1, hB⟩ := (isBadlyApproxReal_iff_bounded_gaussPQ α).mp hbad
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds_np hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hcf : cfReal b = Int.fract α := cfReal_gaussPQ_eq hfirr hf0 hf1
  have hstep_all :
      ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 → ∀ K_target : ℕ,
        ∃ k : ℕ, K_target ≤ cfDen b k ∧ K_target ≤ k ∧
          nearestIntDist ((cfDen b k : ℝ) * β) < 2 * Real.sqrt ε₀ ∧
          nearestIntDist ((cfDen b (k + 1) : ℝ) * β) < ((B : ℝ) + 2) * Real.sqrt ε₀ ∧
          (cfDen b k : ℝ) * nearestIntDist ((cfDen b k : ℝ) * α) *
            nearestIntDist ((cfDen b k : ℝ) * β) < 2 * Real.sqrt ε₀ := by
    intro ε₀ hε₀_pos hε₀_le1 K_target
    let Q_thr : ℕ := max K_target (cfDen b K_target)
    let M₀ : ℕ := (B + 1) * (Q_thr + 1)
    obtain ⟨M, hM₀, hM1, hlt⟩ := htwist ε₀ hε₀_pos M₀
    let m : ℕ := M.natAbs
    have hit :
        (m : ℝ) * nearestIntDist ((m : ℝ) * cfReal b - β) < ε₀ ∨
          (m : ℝ) * nearestIntDist ((m : ℝ) * cfReal b + β) < ε₀ := by
      rcases Int.natAbs_eq M with hpos | hneg
      · left
        have heq := nearestIntDist_int_mul_sub_eq_fract_np α β (m : ℤ)
        rw [Int.cast_natCast, ← hcf] at heq
        rw [← heq]
        dsimp [m] at hlt ⊢; rw [hpos, Int.cast_natCast] at hlt; exact hlt
      · right
        have hrew : nearestIntDist ((M : ℝ) * α - β) =
            nearestIntDist ((m : ℝ) * cfReal b + β) := by
          conv_lhs => rw [hneg]
          rw [Int.cast_neg, Int.cast_natCast]
          have hid : -(m : ℝ) * α - β = -((m : ℝ) * α + β) := by ring
          have hid1 : (m : ℝ) * α - -β = (m : ℝ) * α + β := by ring
          have heq := nearestIntDist_int_mul_sub_eq_fract_np α (-β) (m : ℤ)
          rw [Int.cast_natCast, ← hcf] at heq
          have hid2 : (m : ℝ) * cfReal b - -β = (m : ℝ) * cfReal b + β := by ring
          rw [hid1, hid2] at heq
          rw [hid, nearestIntDist_neg, heq]
        rwa [← hrew]
    obtain ⟨k, _, hQk_ge, hk_bd, hk1_bd, hprod_bd⟩ :=
      gauss_convergent_balancing_step hb hB β hM1 hε₀_pos hε₀_le1 hit
    have hsq_pos : 0 < Real.sqrt ε₀ := Real.sqrt_pos.mpr hε₀_pos
    have hsq_le1 : Real.sqrt ε₀ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε₀_le1
    have hB1_pos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
    have hQk_gt_thr : Q_thr < cfDen b k := by
      have hm_ge : (((B + 1) * (Q_thr + 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀
      push_cast at hm_ge
      have h1 : (Q_thr : ℝ) + 1 ≤ (m : ℝ) / ((B : ℝ) + 1) := by
        rw [le_div_iff₀ hB1_pos]; linarith
      have h2 : (m : ℝ) / ((B : ℝ) + 1) ≤ (m : ℝ) / (((B : ℝ) + 1) * Real.sqrt ε₀) := by
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg m) (mul_pos hB1_pos hsq_pos)
        calc ((B : ℝ) + 1) * Real.sqrt ε₀ ≤ ((B : ℝ) + 1) * 1 :=
              mul_le_mul_of_nonneg_left hsq_le1 (le_of_lt hB1_pos)
          _ = (B : ℝ) + 1 := mul_one _
      have h3 : (Q_thr : ℝ) + 1 ≤ (cfDen b k : ℝ) := le_trans (le_trans h1 h2) hQk_ge
      have hnat : Q_thr + 1 ≤ cfDen b k := by exact_mod_cast h3
      omega
    have hk_ge_K : K_target ≤ k := by
      by_contra hlt_k; push Not at hlt_k
      have hle_den : cfDen b k ≤ cfDen b K_target := cfDen_mono_np hb (le_of_lt hlt_k)
      have : cfDen b k ≤ Q_thr := le_trans hle_den (le_max_right K_target _)
      omega
    have hnd_α : nearestIntDist ((cfDen b k : ℝ) * α) =
        nearestIntDist ((cfDen b k : ℝ) * cfReal b) := by
      have h := nearestIntDist_int_mul_sub_eq_fract_np α 0 (cfDen b k : ℤ)
      simp only [sub_zero, Int.cast_natCast] at h
      rw [h, hcf]
    rw [← hnd_α] at hprod_bd
    exact ⟨k, le_of_lt (lt_of_le_of_lt (le_max_left _ _) hQk_gt_thr), hk_ge_K,
      hk_bd, hk1_bd, hprod_bd⟩
  refine ⟨?_, ?_⟩
  · intro δ hδ K₀
    let C_B : ℝ := (B : ℝ) + 2
    have hCB_ge2 : (2 : ℝ) ≤ C_B := by dsimp [C_B]; linarith [Nat.cast_nonneg (α := ℝ) B]
    have hCB_pos : 0 < C_B := lt_of_lt_of_le two_pos hCB_ge2
    let ε₀ : ℝ := min 1 ((δ / (2 * C_B)) ^ 2)
    have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (pow_pos (div_pos hδ (mul_pos two_pos hCB_pos)) 2)
    have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
    obtain ⟨k, _, hk_ge, h1, h2, _⟩ := hstep_all ε₀ hε₀_pos hε₀_le1 K₀
    have hsq_le : Real.sqrt ε₀ ≤ δ / (2 * C_B) := by
      calc Real.sqrt ε₀ ≤ Real.sqrt ((δ / (2 * C_B)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = δ / (2 * C_B) := Real.sqrt_sq (le_of_lt (div_pos hδ (mul_pos two_pos hCB_pos)))
    have hCB_sq_lt : C_B * Real.sqrt ε₀ < δ := by
      have hne : C_B ≠ 0 := ne_of_gt hCB_pos
      have hsimp : C_B * (δ / (2 * C_B)) = δ / 2 := by field_simp [hne]
      calc C_B * Real.sqrt ε₀ ≤ C_B * (δ / (2 * C_B)) :=
            mul_le_mul_of_nonneg_left hsq_le (le_of_lt hCB_pos)
        _ = δ / 2 := hsimp
        _ < δ := by linarith
    have h2_sq_lt : 2 * Real.sqrt ε₀ < δ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCB_ge2 (Real.sqrt_nonneg _)) hCB_sq_lt
    exact ⟨k, hk_ge, max_lt (lt_trans h1 h2_sq_lt) (lt_trans h2 hCB_sq_lt)⟩
  · intro ε hε N
    let ε₀ : ℝ := min 1 ((ε / 4) ^ 2)
    have hε4_pos : 0 < ε / 4 := div_pos hε (by norm_num)
    have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (pow_pos hε4_pos 2)
    have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
    obtain ⟨k, hQk_ge, _, _, _, hprod⟩ := hstep_all ε₀ hε₀_pos hε₀_le1 (max N 1)
    have hsq_le : Real.sqrt ε₀ ≤ ε / 4 := by
      calc Real.sqrt ε₀ ≤ Real.sqrt ((ε / 4) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = ε / 4 := Real.sqrt_sq (le_of_lt hε4_pos)
    exact ⟨cfDen b k, le_trans (le_max_left N 1) hQk_ge, le_trans (le_max_right N 1) hQk_ge,
      lt_of_lt_of_le hprod (by linarith)⟩

/-- **Complete Non-Periodic Three-Way Equivalence on `Bad(ℝ)`**:
for **every** `α ∈ Bad(ℝ)` and **every** `β ∉ ℤα + ℤ`, the following three conditions are mutually
equivalent (and each unconditionally implies `LittlewoodPair α β`):
1. `GaussWindowOriginCluster α β` (2D consecutive Gauss-convergent window clustering at `(0, 0)`),
2. `TwistedInhomogeneousDecayReal α β` (`liminf_{|M| → ∞} |M| · ‖M α - β‖ = 0`), and
3. `HasUnboundedInhomOstrowskiZeroRuns α β ∨ HasUnboundedInhomOstrowskiZeroRuns α (-β)` (unbounded
   consecutive zero runs in the base-`α` inhomogeneous Ostrowski expansion of `+β` or `-β`). -/
theorem bad_gaussWindow_inhomogeneous_ostrowski_three_way_equivalence {α : ℝ}
    (hbad : IsBadlyApproxReal α) {β : ℝ}
    (hlin : ∀ m k₀ : ℤ, (m : ℝ) * α - (k₀ : ℝ) ≠ β) :
    (GaussWindowOriginCluster α β ↔ TwistedInhomogeneousDecayReal α β) ∧
      (TwistedInhomogeneousDecayReal α β ↔
        (HasUnboundedInhomOstrowskiZeroRuns α β ∨
          HasUnboundedInhomOstrowskiZeroRuns α (-β))) ∧
      (GaussWindowOriginCluster α β → LittlewoodPair α β) := by
  have hirr : ∀ r : ℚ, (r : ℝ) ≠ α := ((isBadlyApproxReal_iff_bounded_gaussPQ α).mp hbad).1
  refine ⟨⟨twistedInhomogeneousDecayReal_of_gaussWindowOriginCluster hirr hlin,
      fun ht => (bad_gaussWindow_and_littlewoodPair_of_twistedInhomogeneousDecayReal hbad ht).1⟩,
    bad_twisted_inhomogeneous_iff_signed_ostrowski_zero_runs hbad β,
    fun hg => (bad_gaussWindow_and_littlewoodPair_of_twistedInhomogeneousDecayReal hbad
      (twistedInhomogeneousDecayReal_of_gaussWindowOriginCluster hirr hlin hg)).2⟩

/-- **Rational-Affine Orbit Ostrowski Zero-Run Criterion on `Bad(ℝ)`**:
for **every** `α ∈ Bad(ℝ)`, **every** `β ∈ ℝ` (no `β ∉ ℤα + ℤ` side condition), **every** nonzero
integer `p ≠ 0`, integer shift `s : ℤ`, and denominator `n ≥ 1`, setting
`γ = ((p : ℝ) * β + (s : ℝ)) / (n : ℝ)`, if `γ` (or `-γ`) exhibits unbounded consecutive zero runs
in its alternating inhomogeneous Ostrowski expansion in base `α`, then `LittlewoodPair α β` holds
unconditionally. -/
theorem littlewoodPair_bad_of_rat_affine_ostrowski_zero_runs {α : ℝ}
    (hbad : IsBadlyApproxReal α) (β : ℝ) {p : ℤ} (hp : p ≠ 0) (s : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (hruns : HasUnboundedInhomOstrowskiZeroRuns α (((p : ℝ) * β + (s : ℝ)) / (n : ℝ)) ∨
      HasUnboundedInhomOstrowskiZeroRuns α (-(((p : ℝ) * β + (s : ℝ)) / (n : ℝ)))) :
    LittlewoodPair α β := by
  let γ : ℝ := ((p : ℝ) * β + (s : ℝ)) / (n : ℝ)
  have htwist : TwistedInhomogeneousDecayReal α γ :=
    (bad_twisted_inhomogeneous_iff_signed_ostrowski_zero_runs hbad γ).mpr hruns
  obtain ⟨hclust, _⟩ :=
    bad_gaussWindow_and_littlewoodPair_of_twistedInhomogeneousDecayReal hbad htwist
  obtain ⟨hirr, _, _, _⟩ := (isBadlyApproxReal_iff_bounded_gaussPQ α).mp hbad
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds_np hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ k, 1 ≤ b k := gaussPQ_ge_one hfirr hf0 hf1
  have hcf : cfReal b = Int.fract α := cfReal_gaussPQ_eq hfirr hf0 hf1
  have hp_abs_pos : 1 ≤ p.natAbs := Int.natAbs_pos.mpr hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hn)
  intro ε hε N
  let P_real : ℝ := (p.natAbs : ℝ)
  have hP_pos : 0 < P_real := by
    have : (1 : ℝ) ≤ (p.natAbs : ℝ) := by exact_mod_cast hp_abs_pos
    dsimp [P_real]; linarith
  let δ : ℝ := ε / (2 * P_real ^ 2 * (n : ℝ))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨k, hk_ge, hmax_lt⟩ := hclust δ hδ_pos (N + 2)
  let Q_k : ℕ := gaussConvDen α k
  have hQk_ge : max N 1 ≤ Q_k := by
    have h1 : N + 2 ≤ cfDen b (N + 2) := cfDen_ge_add_two_np hb N
    have h2 : cfDen b (N + 2) ≤ cfDen b k := cfDen_mono_np hb hk_ge
    have h3 : cfDen b k = Q_k := rfl
    omega
  let q : ℕ := p.natAbs * Q_k
  have hq_N : N ≤ q := by
    calc N ≤ Q_k := le_trans (le_max_left N 1) hQk_ge
      _ ≤ p.natAbs * Q_k := Nat.le_mul_of_pos_left _ hp_abs_pos
  have hq_1 : 1 ≤ q := Nat.mul_pos hp_abs_pos (le_trans (le_max_right N 1) hQk_ge)
  have hQk_α_lt1 : (Q_k : ℝ) * nearestIntDist ((Q_k : ℝ) * α) < 1 := by
    have hnd_α : nearestIntDist ((Q_k : ℝ) * α) = nearestIntDist ((Q_k : ℝ) * cfReal b) := by
      have h := nearestIntDist_int_mul_sub_eq_fract_np α 0 (Q_k : ℤ)
      simp only [sub_zero, Int.cast_natCast] at h
      rw [h, hcf]
    rw [hnd_α]
    have hQ_pos : (0 : ℝ) < (Q_k : ℝ) :=
      lt_of_lt_of_le zero_lt_one (by exact_mod_cast (le_trans (le_max_right N 1) hQk_ge))
    have hQ1_pos : (0 : ℝ) < (cfDen b (k + 1) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (k + 1)).1
    have hnd_le : nearestIntDist ((Q_k : ℝ) * cfReal b) ≤ cfAbsErr b k := by
      have h1 := nearestIntDist_le_abs_sub_int ((Q_k : ℝ) * cfReal b) (cfNum b k : ℤ)
      dsimp [Q_k, gaussConvDen] at h1 ⊢
      rw [Int.cast_natCast, (cfAbsErr_signed_and_bounds_np hb k).1, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (cfAbsErr_signed_and_bounds_np hb k).2.1] at h1
      exact h1
    have hθ_lt : cfAbsErr b k < 1 / (cfDen b (k + 1) : ℝ) :=
      (cfAbsErr_signed_and_bounds_np hb k).2.2.2
    have hle_den : (Q_k : ℝ) ≤ (cfDen b (k + 1) : ℝ) := by
      dsimp [Q_k, gaussConvDen]; exact_mod_cast cfDen_le_succ_np hb k
    calc (Q_k : ℝ) * nearestIntDist ((Q_k : ℝ) * cfReal b)
        < (Q_k : ℝ) * (1 / (cfDen b (k + 1) : ℝ)) :=
          mul_lt_mul_of_pos_left (lt_of_le_of_lt hnd_le hθ_lt) hQ_pos
      _ = (Q_k : ℝ) / (cfDen b (k + 1) : ℝ) := mul_one_div _ _
      _ ≤ 1 := (div_le_one hQ1_pos).mpr hle_den
  have hnd_qα : nearestIntDist ((q : ℝ) * α) ≤ P_real * nearestIntDist ((Q_k : ℝ) * α) := by
    have h : (q : ℝ) * α = (p.natAbs : ℝ) * ((Q_k : ℝ) * α) := by dsimp [q]; push_cast; ring
    rw [h]
    exact nearestIntDist_nat_mul_le_np p.natAbs ((Q_k : ℝ) * α)
  have hnd_qβ : nearestIntDist ((q : ℝ) * β) < (n : ℝ) * δ := by
    have hp_sign : nearestIntDist ((q : ℝ) * β) = nearestIntDist ((p : ℝ) * (Q_k : ℝ) * β) := by
      have h1 : (q : ℝ) * β = (p.natAbs : ℝ) * ((Q_k : ℝ) * β) := by dsimp [q]; push_cast; ring
      have h2 : (p : ℝ) * (Q_k : ℝ) * β = (p : ℝ) * ((Q_k : ℝ) * β) := by ring
      rw [h1, h2, nearestIntDist_natAbs_mul_eq]
    have hγ_id : (p : ℝ) * (Q_k : ℝ) * β =
        (n : ℝ) * ((Q_k : ℝ) * γ) + ((-s * (Q_k : ℤ) : ℤ) : ℝ) := by
      dsimp [γ]
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      push_cast
      calc (p : ℝ) * (Q_k : ℝ) * β
          = ((n : ℝ) / (n : ℝ)) * ((p : ℝ) * β + (s : ℝ)) * (Q_k : ℝ) - (s : ℝ) * (Q_k : ℝ) := by
              rw [div_self hn_ne]; ring
        _ = (n : ℝ) * ((Q_k : ℝ) * (((p : ℝ) * β + (s : ℝ)) / (n : ℝ))) +
              (-(s : ℝ) * (Q_k : ℝ)) := by ring
    rw [hp_sign, hγ_id, nearestIntDist_add_int]
    have h1 := nearestIntDist_nat_mul_le_np n ((Q_k : ℝ) * γ)
    have h2 : nearestIntDist ((Q_k : ℝ) * γ) < δ := lt_of_le_of_lt (le_max_left _ _) hmax_lt
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left h2 hn_pos)
  refine ⟨q, hq_N, hq_1, ?_⟩
  have hq_qα : (q : ℝ) * nearestIntDist ((q : ℝ) * α) ≤ P_real ^ 2 := by
    have hq_cast : (q : ℝ) = P_real * (Q_k : ℝ) := by dsimp [q, P_real]; push_cast; rfl
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * α)
        = (P_real * (Q_k : ℝ)) * nearestIntDist ((q : ℝ) * α) := by rw [hq_cast]
      _ ≤ (P_real * (Q_k : ℝ)) * (P_real * nearestIntDist ((Q_k : ℝ) * α)) :=
          mul_le_mul_of_nonneg_left hnd_qα (by positivity)
      _ = P_real ^ 2 * ((Q_k : ℝ) * nearestIntDist ((Q_k : ℝ) * α)) := by ring
      _ ≤ P_real ^ 2 * 1 := mul_le_mul_of_nonneg_left (le_of_lt hQk_α_lt1) (by positivity)
      _ = P_real ^ 2 := mul_one _
  calc (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)
      ≤ P_real ^ 2 * ((n : ℝ) * δ) :=
        mul_le_mul hq_qα (le_of_lt hnd_qβ) (nearestIntDist_nonneg _) (by positivity)
    _ = ((P_real ^ 2 * (n : ℝ)) / (P_real ^ 2 * (n : ℝ))) * (ε / 2) := by
        dsimp [δ]; ring
    _ = ε / 2 := by rw [div_self (ne_of_gt (by positivity : 0 < P_real ^ 2 * (n : ℝ))), one_mul]
    _ < ε := by linarith

/-! ## Section 3: Quadratic Subfield Exclusion `ℚ(√d) ⊆ Bad_{√d}` & Field-Wide Biquadratic Ostrowski Transfer -/

private lemma rat_den_mul_cast_eq_num (r : ℚ) :
    (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
  have hne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  rw [Rat.cast_def, mul_div_cancel₀ _ hne]

/-- **Unconditional Quadratic Subfield Exclusion `ℚ(√d) ⊆ Bad_{√d}`**:
for every non-square `d : ℕ` and every rational pair `r₀, r₁ : ℚ`, the quadratic element
`γ = r₀ + r₁ √d ∈ ℚ(√d)` never satisfies `TwistedInhomogeneousDecay d γ` (and its inhomogeneous
Ostrowski expansions `±γ` in base `√d` have bounded consecutive zero runs). -/
theorem not_twistedInhomogeneousDecay_of_mem_quadratic_field {d : ℕ} (hd : ¬ IsSquare d)
    (r₀ r₁ : ℚ) :
    ¬ TwistedInhomogeneousDecay d ((r₀ : ℝ) + (r₁ : ℝ) * Real.sqrt (d : ℝ)) := by
  intro htwist
  have hbad : IsBadlyApproxReal (Real.sqrt (d : ℝ)) := (isBadlyApproxReal_sqrt hd).2
  rcases hbad with ⟨c, hc_pos, hbad_bd⟩
  let s : ℝ := Real.sqrt (d : ℝ)
  let n : ℕ := r₀.den * r₁.den
  have hn1 : 1 ≤ n := Nat.mul_pos r₀.den_pos r₁.den_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hn1)
  let a₀ : ℤ := r₀.num * (r₁.den : ℤ)
  let a₁ : ℤ := r₁.num * (r₀.den : ℤ)
  have hclear : (n : ℝ) * ((r₀ : ℝ) + (r₁ : ℝ) * s) = (a₀ : ℝ) + (a₁ : ℝ) * s := by
    have h0 := rat_den_mul_cast_eq_num r₀
    have h1 := rat_den_mul_cast_eq_num r₁
    dsimp [n, a₀, a₁]
    push_cast
    calc ((r₀.den : ℝ) * (r₁.den : ℝ)) * ((r₀ : ℝ) + (r₁ : ℝ) * s)
        = ((r₀.den : ℝ) * (r₀ : ℝ)) * (r₁.den : ℝ) +
            ((r₁.den : ℝ) * (r₁ : ℝ)) * (r₀.den : ℝ) * s := by ring
      _ = (r₀.num : ℝ) * (r₁.den : ℝ) + (r₁.num : ℝ) * (r₀.den : ℝ) * s := by rw [h0, h1]
  let ε : ℝ := c / (2 * (n : ℝ) ^ 2)
  have hε_pos : 0 < ε := div_pos hc_pos (by positivity)
  let M₀ : ℕ := a₁.natAbs + 1
  obtain ⟨M, hM₀, hM1, hlt⟩ := htwist ε hε_pos M₀
  let M' : ℤ := (n : ℤ) * M - a₁
  have hM'_abs_gt : a₁.natAbs < ((n : ℤ) * M).natAbs := by
    have hmul_abs : ((n : ℤ) * M).natAbs = n * M.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h1 : a₁.natAbs < M.natAbs := by dsimp [M₀] at hM₀; omega
    have h2 : M.natAbs ≤ n * M.natAbs := Nat.le_mul_of_pos_left _ hn1
    omega
  have hM'_ne : M' ≠ 0 := by
    intro h0
    have heq : (n : ℤ) * M = a₁ := sub_eq_zero.mp h0
    rw [heq] at hM'_abs_gt
    omega
  let q' : ℕ := M'.natAbs
  have hq'1 : 1 ≤ q' := Int.natAbs_pos.mpr hM'_ne
  have hq'_le : q' ≤ 2 * n * M.natAbs := by
    have hmul_abs : ((n : ℤ) * M).natAbs = n * M.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have ha1_le : a₁.natAbs ≤ n * M.natAbs := le_of_lt (by rwa [hmul_abs] at hM'_abs_gt)
    have habs_r : |(M' : ℝ)| ≤ ((2 * n * M.natAbs : ℕ) : ℝ) := by
      have h1 : |(M' : ℝ)| ≤ |((n : ℤ) * M : ℝ)| + |(a₁ : ℝ)| := by
        dsimp [M']; push_cast; exact abs_sub _ _
      have h2 : |((n : ℤ) * M : ℝ)| = (n : ℝ) * (M.natAbs : ℝ) := by
        push_cast; rw [abs_mul, abs_of_pos hn_pos]
        have : |(M : ℝ)| = (M.natAbs : ℝ) := by simp
        rw [this]
      have h3 : |(a₁ : ℝ)| = (a₁.natAbs : ℝ) := by simp
      have h4 : (a₁.natAbs : ℝ) ≤ (n : ℝ) * (M.natAbs : ℝ) := by exact_mod_cast ha1_le
      push_cast; linarith
    have hq'_r : (q' : ℝ) = |(M' : ℝ)| := by dsimp [q']; simp
    rw [← hq'_r] at habs_r
    exact_mod_cast habs_r
  have hscale_nd :
      nearestIntDist ((q' : ℝ) * s) ≤
        (n : ℝ) * nearestIntDist ((M : ℝ) * s - ((r₀ : ℝ) + (r₁ : ℝ) * s)) := by
    have hsign : nearestIntDist ((q' : ℝ) * s) = nearestIntDist ((M' : ℝ) * s) :=
      nearestIntDist_natAbs_mul_eq M' s
    have hid_n :
        (n : ℝ) * ((M : ℝ) * s - ((r₀ : ℝ) + (r₁ : ℝ) * s)) =
          (M' : ℝ) * s + ((-a₀ : ℤ) : ℝ) := by
      dsimp [M']
      push_cast
      linarith [hclear]
    have hmul_le := nearestIntDist_nat_mul_le_np n ((M : ℝ) * s - ((r₀ : ℝ) + (r₁ : ℝ) * s))
    rw [hid_n, nearestIntDist_add_int, ← hsign] at hmul_le
    exact hmul_le
  have hbad_q' : c ≤ (q' : ℝ) * nearestIntDist ((q' : ℝ) * s) := hbad_bd q' hq'1
  have hq'_le_r : (q' : ℝ) ≤ 2 * (n : ℝ) * (M.natAbs : ℝ) := by exact_mod_cast hq'_le
  have hlower :
      c ≤ 2 * (n : ℝ) ^ 2 *
        ((M.natAbs : ℝ) * nearestIntDist ((M : ℝ) * s - ((r₀ : ℝ) + (r₁ : ℝ) * s))) := by
    calc c ≤ (q' : ℝ) * nearestIntDist ((q' : ℝ) * s) := hbad_q'
      _ ≤ (2 * (n : ℝ) * (M.natAbs : ℝ)) *
            ((n : ℝ) * nearestIntDist ((M : ℝ) * s - ((r₀ : ℝ) + (r₁ : ℝ) * s))) :=
          mul_le_mul hq'_le_r hscale_nd (nearestIntDist_nonneg _) (by positivity)
      _ = 2 * (n : ℝ) ^ 2 *
            ((M.natAbs : ℝ) * nearestIntDist ((M : ℝ) * s - ((r₀ : ℝ) + (r₁ : ℝ) * s))) := by
          ring
  have hupper :
      2 * (n : ℝ) ^ 2 *
        ((M.natAbs : ℝ) * nearestIntDist ((M : ℝ) * s - ((r₀ : ℝ) + (r₁ : ℝ) * s))) < c := by
    have h2n2_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
    calc 2 * (n : ℝ) ^ 2 *
          ((M.natAbs : ℝ) * nearestIntDist ((M : ℝ) * s - ((r₀ : ℝ) + (r₁ : ℝ) * s)))
        < 2 * (n : ℝ) ^ 2 * ε := mul_lt_mul_of_pos_left hlt h2n2_pos
      _ = c := by
          dsimp [ε]
          rw [mul_div_cancel₀ _ (ne_of_gt h2n2_pos)]
  linarith

/-- **Field-Wide Biquadratic Twisted Inhomogeneous Transfer**:
for every biquadratic pair `(√a, √b)` (`¬ IsSquare a`, `¬ IsSquare b`, `¬ IsSquare (a * b)`) and
**every** element `γ = biquadraticRatEmbed a b 1 1 m ∈ ℚ(√a, √b)` (`m : ℚ × ℚ × ℚ × ℚ`, with zero
side condition on `m`), if `TwistedInhomogeneousDecay a γ` holds, then
`LittlewoodPair (Real.sqrt a) (Real.sqrt b)` holds unconditionally. -/
theorem littlewoodPair_biquadratic_of_field_element_twisted_decay {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    (m : ℚ × ℚ × ℚ × ℚ)
    (htwist : TwistedInhomogeneousDecay a (biquadraticRatEmbed a b 1 1 m)) :
    LittlewoodPair (Real.sqrt (a : ℝ)) (Real.sqrt (b : ℝ)) := by
  have _ := hb
  have _ := hab
  rcases m with ⟨r₀, r₁, r₂, r₃⟩
  let sa : ℝ := Real.sqrt (a : ℝ)
  let sb : ℝ := Real.sqrt (b : ℝ)
  let γ : ℝ := biquadraticRatEmbed a b 1 1 (r₀, r₁, r₂, r₃)
  -- Step 1: Quadratic subfield exclusion forces `(r₂, r₃) ≠ (0, 0)`.
  have hr23_ne : r₂ ≠ 0 ∨ r₃ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hr2, hr3⟩
    have hγ_quad : γ = (r₀ : ℝ) + (r₁ : ℝ) * sa := by
      dsimp [γ, biquadraticRatEmbed, sa]
      rw [hr2, hr3]; push_cast; ring
    have htwist' : TwistedInhomogeneousDecay a ((r₀ : ℝ) + (r₁ : ℝ) * sa) := by
      rwa [← hγ_quad]
    exact not_twistedInhomogeneousDecay_of_mem_quadratic_field ha r₀ r₁ htwist'
  -- Step 2: Clear denominators `n · γ = a₀ + a₁ √a + (a₂ + a₃ √a) √b`.
  let n : ℕ := r₀.den * r₁.den * r₂.den * r₃.den
  have hn1 : 1 ≤ n :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos r₀.den_pos r₁.den_pos) r₂.den_pos) r₃.den_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hn1)
  let a₀ : ℤ := r₀.num * (r₁.den : ℤ) * (r₂.den : ℤ) * (r₃.den : ℤ)
  let a₁ : ℤ := r₁.num * (r₀.den : ℤ) * (r₂.den : ℤ) * (r₃.den : ℤ)
  let a₂ : ℤ := r₂.num * (r₀.den : ℤ) * (r₁.den : ℤ) * (r₃.den : ℤ)
  let a₃ : ℤ := r₃.num * (r₀.den : ℤ) * (r₁.den : ℤ) * (r₂.den : ℤ)
  have hclear :
      (n : ℝ) * γ = (a₀ : ℝ) + (a₁ : ℝ) * sa + ((a₂ : ℝ) + (a₃ : ℝ) * sa) * sb := by
    have h0 := rat_den_mul_cast_eq_num r₀
    have h1 := rat_den_mul_cast_eq_num r₁
    have h2 := rat_den_mul_cast_eq_num r₂
    have h3 := rat_den_mul_cast_eq_num r₃
    dsimp [n, a₀, a₁, a₂, a₃, γ, biquadraticRatEmbed, sa, sb]
    push_cast
    calc ((r₀.den : ℝ) * (r₁.den : ℝ) * (r₂.den : ℝ) * (r₃.den : ℝ)) *
            ((r₀ : ℝ) + 1 * (r₁ : ℝ) * sa + 1 * (r₂ : ℝ) * sb + (1 * 1) * (r₃ : ℝ) * sa * sb)
        = ((r₀.den : ℝ) * (r₀ : ℝ)) * (r₁.den : ℝ) * (r₂.den : ℝ) * (r₃.den : ℝ) +
            ((r₁.den : ℝ) * (r₁ : ℝ)) * (r₀.den : ℝ) * (r₂.den : ℝ) * (r₃.den : ℝ) * sa +
            (((r₂.den : ℝ) * (r₂ : ℝ)) * (r₀.den : ℝ) * (r₁.den : ℝ) * (r₃.den : ℝ) +
              ((r₃.den : ℝ) * (r₃ : ℝ)) * (r₀.den : ℝ) * (r₁.den : ℝ) * (r₂.den : ℝ) * sa) * sb := by
          ring
      _ = (r₀.num : ℝ) * (r₁.den : ℝ) * (r₂.den : ℝ) * (r₃.den : ℝ) +
            (r₁.num : ℝ) * (r₀.den : ℝ) * (r₂.den : ℝ) * (r₃.den : ℝ) * sa +
            ((r₂.num : ℝ) * (r₀.den : ℝ) * (r₁.den : ℝ) * (r₃.den : ℝ) +
              (r₃.num : ℝ) * (r₀.den : ℝ) * (r₁.den : ℝ) * (r₂.den : ℝ) * sa) * sb := by
          rw [h0, h1, h2, h3]
  have ha23_ne : a₂ ≠ 0 ∨ a₃ ≠ 0 := by
    have hd0 : (r₀.den : ℤ) ≠ 0 := by exact_mod_cast r₀.den_pos.ne'
    have hd1 : (r₁.den : ℤ) ≠ 0 := by exact_mod_cast r₁.den_pos.ne'
    have hd2 : (r₂.den : ℤ) ≠ 0 := by exact_mod_cast r₂.den_pos.ne'
    have hd3 : (r₃.den : ℤ) ≠ 0 := by exact_mod_cast r₃.den_pos.ne'
    rcases hr23_ne with hr2 | hr3
    · left
      have hnum : r₂.num ≠ 0 := Rat.num_ne_zero.mpr hr2
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hnum hd0) hd1) hd3
    · right
      have hnum : r₃.num ≠ 0 := Rat.num_ne_zero.mpr hr3
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hnum hd0) hd1) hd2
  have hirr_a : ∀ r : ℚ, (r : ℝ) ≠ sa :=
    ((isBadlyApproxReal_iff_bounded_gaussPQ sa).mp (isBadlyApproxReal_sqrt ha).2).1
  have hcoeff_ne : (a₂ : ℝ) + (a₃ : ℝ) * sa ≠ 0 := by
    intro h0
    by_cases ha3 : a₃ = 0
    · rw [ha3, Int.cast_zero, zero_mul, add_zero] at h0
      have ha2 : a₂ = 0 := by exact_mod_cast h0
      rcases ha23_ne with h | h; exact h ha2; exact h ha3
    · have ha3_r : (a₃ : ℝ) ≠ 0 := by exact_mod_cast ha3
      apply hirr_a ((-a₂ : ℚ) / (a₃ : ℚ))
      push_cast
      rw [div_eq_iff ha3_r]
      linarith
  let μ : ℝ := |(a₂ : ℝ) + (a₃ : ℝ) * sa|
  have hμ_pos : 0 < μ := abs_pos.mpr hcoeff_ne
  -- Step 3: Pell unit & 2D Pell toral origin clustering from Phase 20.
  obtain ⟨u, v, hu, hv, hunit⟩ := exists_pell_unit ha
  have hu1 : (1 : ℤ) ≤ u := le_trans (by decide) hu
  have hclust : PellToralOriginCluster a u v γ :=
    (pellToralOriginCluster_and_littlewoodPair_of_twistedInhomogeneousDecay
      ha hu1 hv hunit htwist).1
  have ha_ge2 : 2 ≤ a := two_le_of_not_isSquare ha
  have ha_ge1_z : (1 : ℤ) ≤ (a : ℤ) := by omega
  have hsa_gt1 : 1 < sa := by
    dsimp [sa]; rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (show 1 < a by omega))
  have hsa_pos : 0 < sa := lt_trans zero_lt_one hsa_gt1
  have hsa2 : sa ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  let C₁ : ℝ := 1 + |(a₂ : ℝ)| + |(a₃ : ℝ)| * (sa + 1)
  let C₂ : ℝ := 1 + |(a₁ : ℝ)| + |(a₃ : ℝ)| * sb
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ sb := Real.sqrt_nonneg _
    dsimp [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by
    have : 0 ≤ sb := Real.sqrt_nonneg _
    dsimp [C₂]; positivity
  intro ε hε N
  let δ : ℝ := ε / (3 * C₁ ^ 2 * (n : ℝ))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let K₀ : ℕ :=
    max (Nat.ceil ((((max N 1 : ℕ) : ℝ) + |(a₃ : ℝ)| + 1) / μ) + 1)
      (Nat.ceil (3 * C₁ ^ 2 * C₂ / ε) + 1)
  obtain ⟨k, hk_ge, hk1, hmax_lt⟩ := hclust δ hδ_pos K₀
  let P_k : ℤ := pellNum (a : ℤ) u v k
  let Q_k : ℤ := pellDen (a : ℤ) u v k
  obtain ⟨hPk_ge1, hQk_ge_k⟩ := pellNum_pos_and_pellDen_ge ha_ge1_z hu1 hv k
  have hQk_ge1 : (1 : ℝ) ≤ (Q_k : ℝ) := by
    have : (1 : ℤ) ≤ Q_k := le_trans (by exact_mod_cast hk1) hQk_ge_k
    exact_mod_cast this
  have hQk_pos : (0 : ℝ) < (Q_k : ℝ) := lt_of_lt_of_le zero_lt_one hQk_ge1
  have hQk_ge_K0 : (K₀ : ℝ) ≤ (Q_k : ℝ) := by
    have : (K₀ : ℤ) ≤ Q_k := le_trans (by exact_mod_cast hk_ge) hQk_ge_k
    exact_mod_cast this
  let e'_k : ℝ := (pellConj a u v) ^ k
  have hminus : (P_k : ℝ) - (Q_k : ℝ) * sa = e'_k := pell_binet_minus a u v k
  have hplus : (P_k : ℝ) + (Q_k : ℝ) * sa = (pellEigen a u v) ^ k := pell_binet_plus a u v k
  have hprod_one : (pellEigen a u v) ^ k * e'_k = 1 := by
    dsimp [e'_k]; rw [← mul_pow, pellEigen_mul_pellConj hunit, one_pow]
  have hlam_gt_Q : (Q_k : ℝ) < (pellEigen a u v) ^ k := by
    rw [← hplus]
    have hPk_r : (1 : ℝ) ≤ (P_k : ℝ) := by exact_mod_cast hPk_ge1
    have hmul_gt : (Q_k : ℝ) < (Q_k : ℝ) * sa := lt_mul_of_one_lt_right hQk_pos hsa_gt1
    linarith
  have he'_pos : 0 < e'_k := by
    have hlam_pos : 0 < (pellEigen a u v) ^ k := lt_trans hQk_pos hlam_gt_Q
    by_contra hle; push Not at hle
    have : (pellEigen a u v) ^ k * e'_k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlam_pos) hle
    linarith
  have he'_le_inv : e'_k ≤ 1 / (Q_k : ℝ) := by
    rw [le_div_iff₀ hQk_pos]
    calc e'_k * (Q_k : ℝ) ≤ e'_k * (pellEigen a u v) ^ k :=
          mul_le_mul_of_nonneg_left (le_of_lt hlam_gt_Q) (le_of_lt he'_pos)
      _ = 1 := by rw [mul_comm, hprod_one]
  have he'_le1 : e'_k ≤ 1 :=
    le_trans he'_le_inv ((div_le_one hQk_pos).mpr hQk_ge1)
  -- Construct `z_k = a₂ Q_k + a₃ P_k` and `q = z_k.natAbs`.
  let z_k : ℤ := a₂ * Q_k + a₃ * P_k
  have hz_decomp : (z_k : ℝ) = ((a₂ : ℝ) + (a₃ : ℝ) * sa) * (Q_k : ℝ) + (a₃ : ℝ) * e'_k := by
    dsimp [z_k]; push_cast
    have hPk_eq : (P_k : ℝ) = (Q_k : ℝ) * sa + e'_k := by linarith [hminus]
    rw [hPk_eq]; ring
  let q : ℕ := z_k.natAbs
  have hq_cast_abs : (q : ℝ) = |(z_k : ℝ)| := by dsimp [q]; simp
  have hQ_gt_thr1 : (((max N 1 : ℕ) : ℝ) + |(a₃ : ℝ)| + 1) / μ < (Q_k : ℝ) := by
    have h1 : (((max N 1 : ℕ) : ℝ) + |(a₃ : ℝ)| + 1) / μ ≤
        (Nat.ceil ((((max N 1 : ℕ) : ℝ) + |(a₃ : ℝ)| + 1) / μ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil ((((max N 1 : ℕ) : ℝ) + |(a₃ : ℝ)| + 1) / μ) + 1 ≤ K₀ :=
      le_max_left _ _
    have h2r : (Nat.ceil ((((max N 1 : ℕ) : ℝ) + |(a₃ : ℝ)| + 1) / μ) : ℝ) + 1 ≤ (K₀ : ℝ) := by
      exact_mod_cast h2
    linarith
  have hq_ge_max : max N 1 ≤ q := by
    have hμQ : ((max N 1 : ℕ) : ℝ) + |(a₃ : ℝ)| + 1 < μ * (Q_k : ℝ) := by
      have := (div_lt_iff₀ hμ_pos).mp hQ_gt_thr1
      linarith
    have ha3_e : |(a₃ : ℝ) * e'_k| ≤ |(a₃ : ℝ)| := by
      rw [abs_mul, abs_of_pos he'_pos]
      exact mul_le_of_le_one_right (abs_nonneg _) he'_le1
    have htri :
        μ * (Q_k : ℝ) ≤ |(z_k : ℝ)| + |(a₃ : ℝ) * e'_k| := by
      have h1 := abs_add_le (z_k : ℝ) (-((a₃ : ℝ) * e'_k))
      have hid : (z_k : ℝ) + (-((a₃ : ℝ) * e'_k)) = ((a₂ : ℝ) + (a₃ : ℝ) * sa) * (Q_k : ℝ) := by
        linarith [hz_decomp]
      rw [hid, abs_mul, abs_of_pos hQk_pos, abs_neg] at h1
      exact h1
    have hqr_gt : ((max N 1 : ℕ) : ℝ) < (q : ℝ) := by
      rw [hq_cast_abs]; linarith
    exact le_of_lt (by exact_mod_cast hqr_gt)
  have hq_le_C1Q : (q : ℝ) ≤ C₁ * (Q_k : ℝ) := by
    rw [hq_cast_abs, hz_decomp]
    have h1 := abs_add_le (((a₂ : ℝ) + (a₃ : ℝ) * sa) * (Q_k : ℝ)) ((a₃ : ℝ) * e'_k)
    rw [abs_mul, abs_of_pos hQk_pos] at h1
    have h2 : |(a₂ : ℝ) + (a₃ : ℝ) * sa| ≤ |(a₂ : ℝ)| + |(a₃ : ℝ)| * sa := by
      calc |(a₂ : ℝ) + (a₃ : ℝ) * sa| ≤ |(a₂ : ℝ)| + |(a₃ : ℝ) * sa| := abs_add_le _ _
        _ = |(a₂ : ℝ)| + |(a₃ : ℝ)| * sa := by rw [abs_mul, abs_of_pos hsa_pos]
    have h3 : |(a₃ : ℝ) * e'_k| ≤ |(a₃ : ℝ)| * (Q_k : ℝ) := by
      rw [abs_mul, abs_of_pos he'_pos]
      calc |(a₃ : ℝ)| * e'_k ≤ |(a₃ : ℝ)| * 1 :=
            mul_le_mul_of_nonneg_left he'_le1 (abs_nonneg _)
        _ ≤ |(a₃ : ℝ)| * (Q_k : ℝ) :=
            mul_le_mul_of_nonneg_left hQk_ge1 (abs_nonneg _)
    have h4 : (|(a₂ : ℝ)| + |(a₃ : ℝ)| * sa) * (Q_k : ℝ) + |(a₃ : ℝ)| * (Q_k : ℝ) ≤
        C₁ * (Q_k : ℝ) := by
      dsimp [C₁]
      nlinarith [hQk_pos]
    exact le_trans h1 (le_trans (add_le_add (mul_le_mul_of_nonneg_right h2 (le_of_lt hQk_pos)) h3) h4)
  -- Bound `‖q √a‖ ≤ C₁ / Q_k`
  have hnd_qa : nearestIntDist ((q : ℝ) * sa) ≤ C₁ / (Q_k : ℝ) := by
    have hsign : nearestIntDist ((q : ℝ) * sa) = nearestIntDist ((z_k : ℝ) * sa) :=
      nearestIntDist_natAbs_mul_eq z_k sa
    let M_a : ℤ := a₂ * P_k + (a : ℤ) * a₃ * Q_k
    have hid_a : (z_k : ℝ) * sa - (M_a : ℝ) = (-(a₂ : ℝ) + (a₃ : ℝ) * sa) * e'_k := by
      dsimp [z_k, M_a]; push_cast
      have hPk_eq : (P_k : ℝ) = (Q_k : ℝ) * sa + e'_k := by linarith [hminus]
      calc ((a₂ : ℝ) * (Q_k : ℝ) + (a₃ : ℝ) * (P_k : ℝ)) * sa -
              ((a₂ : ℝ) * (P_k : ℝ) + (a : ℝ) * (a₃ : ℝ) * (Q_k : ℝ))
          = ((a₂ : ℝ) * (Q_k : ℝ) + (a₃ : ℝ) * ((Q_k : ℝ) * sa + e'_k)) * sa -
              ((a₂ : ℝ) * ((Q_k : ℝ) * sa + e'_k) + sa ^ 2 * (a₃ : ℝ) * (Q_k : ℝ)) := by
            rw [hPk_eq, hsa2]
        _ = (-(a₂ : ℝ) + (a₃ : ℝ) * sa) * e'_k := by ring
    have h1 := nearestIntDist_le_abs_sub_int ((z_k : ℝ) * sa) M_a
    rw [← hsign, hid_a, abs_mul, abs_of_pos he'_pos] at h1
    have hcoeff_le : |-(a₂ : ℝ) + (a₃ : ℝ) * sa| ≤ C₁ := by
      calc |-(a₂ : ℝ) + (a₃ : ℝ) * sa| ≤ |-(a₂ : ℝ)| + |(a₃ : ℝ) * sa| := abs_add_le _ _
        _ = |(a₂ : ℝ)| + |(a₃ : ℝ)| * sa := by rw [abs_neg, abs_mul, abs_of_pos hsa_pos]
        _ ≤ C₁ := by dsimp [C₁]; linarith [abs_nonneg (a₃ : ℝ)]
    calc nearestIntDist ((q : ℝ) * sa)
        ≤ |-(a₂ : ℝ) + (a₃ : ℝ) * sa| * e'_k := h1
      _ ≤ C₁ * (1 / (Q_k : ℝ)) :=
          mul_le_mul hcoeff_le he'_le_inv (le_of_lt he'_pos) (le_of_lt hC₁_pos)
      _ = C₁ / (Q_k : ℝ) := mul_one_div _ _
  -- Bound `‖q √b‖ < n δ + C₂ / Q_k`
  have hnd_qb : nearestIntDist ((q : ℝ) * sb) < (n : ℝ) * δ + C₂ / (Q_k : ℝ) := by
    have hsign : nearestIntDist ((q : ℝ) * sb) = nearestIntDist ((z_k : ℝ) * sb) :=
      nearestIntDist_natAbs_mul_eq z_k sb
    let R_γ : ℤ := round ((Q_k : ℝ) * γ)
    have hnd_Qγ : |(Q_k : ℝ) * γ - (R_γ : ℝ)| < δ :=
      lt_of_le_of_lt (le_max_left _ _) hmax_lt
    let M_b : ℤ := (n : ℤ) * R_γ - (a₀ * Q_k + a₁ * P_k)
    have hid_b :
        (z_k : ℝ) * sb - (M_b : ℝ) =
          (n : ℝ) * ((Q_k : ℝ) * γ - (R_γ : ℝ)) + ((a₁ : ℝ) + (a₃ : ℝ) * sb) * e'_k := by
      have hnQγ : (n : ℝ) * ((Q_k : ℝ) * γ) =
          (Q_k : ℝ) * ((n : ℝ) * γ) := by ring
      have hPk_eq : (P_k : ℝ) = (Q_k : ℝ) * sa + e'_k := by linarith [hminus]
      dsimp [z_k, M_b]
      push_cast
      rw [mul_sub, hnQγ, hclear, hPk_eq]
      ring
    have h1 := nearestIntDist_le_abs_sub_int ((z_k : ℝ) * sb) M_b
    rw [← hsign, hid_b] at h1
    have htri := abs_add_le ((n : ℝ) * ((Q_k : ℝ) * γ - (R_γ : ℝ)))
      (((a₁ : ℝ) + (a₃ : ℝ) * sb) * e'_k)
    rw [abs_mul, abs_of_pos hn_pos, abs_mul, abs_of_pos he'_pos] at htri
    have hcoeff_b : |(a₁ : ℝ) + (a₃ : ℝ) * sb| ≤ C₂ := by
      have hsb_nn : 0 ≤ sb := Real.sqrt_nonneg _
      calc |(a₁ : ℝ) + (a₃ : ℝ) * sb| ≤ |(a₁ : ℝ)| + |(a₃ : ℝ) * sb| := abs_add_le _ _
        _ = |(a₁ : ℝ)| + |(a₃ : ℝ)| * sb := by rw [abs_mul, abs_of_nonneg hsb_nn]
        _ ≤ C₂ := by dsimp [C₂]; linarith
    have hrem_b : |(a₁ : ℝ) + (a₃ : ℝ) * sb| * e'_k ≤ C₂ / (Q_k : ℝ) := by
      calc |(a₁ : ℝ) + (a₃ : ℝ) * sb| * e'_k
          ≤ C₂ * (1 / (Q_k : ℝ)) :=
            mul_le_mul hcoeff_b he'_le_inv (le_of_lt he'_pos) (le_of_lt hC₂_pos)
        _ = C₂ / (Q_k : ℝ) := mul_one_div _ _
    have hlead_lt : (n : ℝ) * |(Q_k : ℝ) * γ - (R_γ : ℝ)| < (n : ℝ) * δ :=
      mul_lt_mul_of_pos_left hnd_Qγ hn_pos
    linarith
  -- Combine into `q ‖q √a‖ ‖q √b‖ < ε`
  have hQ_gt_thr2 : 3 * C₁ ^ 2 * C₂ / ε < (Q_k : ℝ) := by
    have h1 : 3 * C₁ ^ 2 * C₂ / ε ≤ (Nat.ceil (3 * C₁ ^ 2 * C₂ / ε) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (3 * C₁ ^ 2 * C₂ / ε) + 1 ≤ K₀ := le_max_right _ _
    have h2r : (Nat.ceil (3 * C₁ ^ 2 * C₂ / ε) : ℝ) + 1 ≤ (K₀ : ℝ) := by exact_mod_cast h2
    linarith
  have htail_lt : C₁ ^ 2 * (C₂ / (Q_k : ℝ)) < ε / 3 := by
    have h1 : 3 * C₁ ^ 2 * C₂ < (Q_k : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hQ_gt_thr2
      linarith
    rw [show C₁ ^ 2 * (C₂ / (Q_k : ℝ)) = (C₁ ^ 2 * C₂) / (Q_k : ℝ) by ring,
      div_lt_iff₀ hQk_pos]
    linarith
  have hq_qa : (q : ℝ) * nearestIntDist ((q : ℝ) * sa) ≤ C₁ ^ 2 := by
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * sa)
        ≤ (C₁ * (Q_k : ℝ)) * (C₁ / (Q_k : ℝ)) :=
          mul_le_mul hq_le_C1Q hnd_qa (nearestIntDist_nonneg _) (by positivity)
      _ = C₁ ^ 2 * ((Q_k : ℝ) / (Q_k : ℝ)) := by ring
      _ = C₁ ^ 2 := by rw [div_self (ne_of_gt hQk_pos), mul_one]
  refine ⟨q, le_trans (le_max_left N 1) hq_ge_max, le_trans (le_max_right N 1) hq_ge_max, ?_⟩
  have hhead_eq : C₁ ^ 2 * ((n : ℝ) * δ) = ε / 3 := by
    dsimp [δ]
    have hC1_ne : C₁ ≠ 0 := ne_of_gt hC₁_pos
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hC1_ne, hn_ne]
  calc (q : ℝ) * nearestIntDist ((q : ℝ) * sa) * nearestIntDist ((q : ℝ) * sb)
      ≤ C₁ ^ 2 * ((n : ℝ) * δ + C₂ / (Q_k : ℝ)) :=
        mul_le_mul hq_qa (le_of_lt hnd_qb) (nearestIntDist_nonneg _) (by positivity)
    _ = C₁ ^ 2 * ((n : ℝ) * δ) + C₁ ^ 2 * (C₂ / (Q_k : ℝ)) := by ring
    _ < ε / 3 + ε / 3 := by rw [hhead_eq]; linarith
    _ < ε := by linarith

/-- **Field-Wide Biquadratic Inhomogeneous Ostrowski Zero-Run Criterion**:
for every biquadratic pair `(√a, √b)` (`¬ IsSquare a`, `¬ IsSquare b`, `¬ IsSquare (a * b)`) and
**any** element `γ = biquadraticRatEmbed a b 1 1 m ∈ ℚ(√a, √b)` (`m ∈ ℚ⁴`), if `γ` exhibits
unbounded consecutive zero runs after arbitrarily high nonzero digits in its inhomogeneous
Ostrowski expansion in base `√a` **or** in base `√b`, then
`LittlewoodPair (Real.sqrt a) (Real.sqrt b)` holds unconditionally. -/
theorem littlewoodPair_biquadratic_of_field_element_ostrowski_zero_runs {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    (m : ℚ × ℚ × ℚ × ℚ)
    (hruns : HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt (a : ℝ))
        (biquadraticRatEmbed a b 1 1 m) ∨
      HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt (b : ℝ))
        (biquadraticRatEmbed a b 1 1 m)) :
    LittlewoodPair (Real.sqrt (a : ℝ)) (Real.sqrt (b : ℝ)) := by
  rcases hruns with ha_run | hb_run
  · have htwist : TwistedInhomogeneousDecay a (biquadraticRatEmbed a b 1 1 m) :=
      (twistedInhomogeneousDecay_iff_signed_ostrowski_zero_runs ha _).mpr (Or.inl ha_run)
    exact littlewoodPair_biquadratic_of_field_element_twisted_decay ha hb hab m htwist
  · rcases m with ⟨r₀, r₁, r₂, r₃⟩
    have hba : ¬ IsSquare (b * a) := by rwa [Nat.mul_comm]
    have hswap_embed :
        biquadraticRatEmbed a b 1 1 (r₀, r₁, r₂, r₃) =
          biquadraticRatEmbed b a 1 1 (r₀, r₂, r₁, r₃) := by
      dsimp [biquadraticRatEmbed]; ring
    rw [hswap_embed] at hb_run
    have htwist_b : TwistedInhomogeneousDecay b (biquadraticRatEmbed b a 1 1 (r₀, r₂, r₁, r₃)) :=
      (twistedInhomogeneousDecay_iff_signed_ostrowski_zero_runs hb _).mpr (Or.inl hb_run)
    have hlp_ba :=
      littlewoodPair_biquadratic_of_field_element_twisted_decay hb ha hba (r₀, r₂, r₁, r₃) htwist_b
    intro ε hε N
    obtain ⟨q, hqN, hq1, hlt⟩ := hlp_ba ε hε N
    refine ⟨q, hqN, hq1, ?_⟩
    linarith [show (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) *
        nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)) =
      (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)) *
        nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) by ring]

/-- **Field-Wide Biquadratic Badness `ℚ(√2, √3) ⊆ Bad_{√2} ∩ Bad_{√3}` Under
`¬ LittlewoodPair √2 √3`**:
if `(√2, √3)` were not a Littlewood pair, then **every** element
`γ = r₀ + r₁ √2 + r₂ √3 + r₃ √6 ∈ ℚ(√2, √3)` across the entire degree-4 number field would lie
simultaneously in `Bad_{√2}` and `Bad_{√3}` and have bounded consecutive zero runs in both base
`1 + √2` and base `√3`. -/
theorem sqrt2_sqrt3_biquadratic_field_badness_of_not_littlewoodPair
    (hnot : ¬ LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)) (m : ℚ × ℚ × ℚ × ℚ) :
    let γ := biquadraticRatEmbed 2 3 1 1 m
    ¬ TwistedInhomogeneousDecay 2 γ ∧
      ¬ TwistedInhomogeneousDecay 3 γ ∧
      ¬ HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 2) γ ∧
      ¬ HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 3) γ := by
  have h2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  have h3 : ¬ IsSquare (3 : ℕ) := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  have h6 : ¬ IsSquare (2 * 3 : ℕ) := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  dsimp only
  let γ := biquadraticRatEmbed 2 3 1 1 m
  have hn_t2 : ¬ TwistedInhomogeneousDecay 2 γ := fun ht =>
    hnot (by simpa using littlewoodPair_biquadratic_of_field_element_twisted_decay h2 h3 h6 m ht)
  have hn_t3 : ¬ TwistedInhomogeneousDecay 3 γ := by
    intro ht
    rcases m with ⟨r₀, r₁, r₂, r₃⟩
    have h32 : ¬ IsSquare (3 * 2 : ℕ) := by simpa [Nat.mul_comm] using h6
    have heq : biquadraticRatEmbed 2 3 1 1 (r₀, r₁, r₂, r₃) =
        biquadraticRatEmbed 3 2 1 1 (r₀, r₂, r₁, r₃) := by
      dsimp [biquadraticRatEmbed]; ring
    have ht' : TwistedInhomogeneousDecay 3 (biquadraticRatEmbed 3 2 1 1 (r₀, r₂, r₁, r₃)) := by
      rwa [← heq]
    have hlp32 : LittlewoodPair (Real.sqrt 3) (Real.sqrt 2) := by
      simpa using littlewoodPair_biquadratic_of_field_element_twisted_decay h3 h2 h32
        (r₀, r₂, r₁, r₃) ht'
    apply hnot
    intro ε hε N
    obtain ⟨q, hqN, hq1, hlt⟩ := hlp32 ε hε N
    refine ⟨q, hqN, hq1, ?_⟩
    linarith [show (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) *
        nearestIntDist ((q : ℝ) * Real.sqrt 3) =
      (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 3) *
        nearestIntDist ((q : ℝ) * Real.sqrt 2) by ring]
  have hn_o2 : ¬ HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 2) γ := fun ho =>
    hnot (by simpa using
      littlewoodPair_biquadratic_of_field_element_ostrowski_zero_runs h2 h3 h6 m (Or.inl ho))
  have hn_o3 : ¬ HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 3) γ := fun ho =>
    hnot (by simpa using
      littlewoodPair_biquadratic_of_field_element_ostrowski_zero_runs h2 h3 h6 m (Or.inr ho))
  exact ⟨hn_t2, hn_t3, hn_o2, hn_o3⟩

/-! ## Section 4: Universal Asymmetric Dual Ostrowski Valuation Splitting Across `(ℝ \ ℚ)²` -/

/-- **Universal Asymmetric Dual Ostrowski Trailing-Zero Scale Splitting Across `(ℝ \ ℚ)²`**:
for **every** pair of irrationals `α, β ∈ ℝ \ ℚ` (zero `Bad(ℝ)` hypothesis) and **every**
prescribed scale split `2 ≤ u ≤ U`, there exists an integer `q` with
`Q_{u-1}(α) ≤ q < Q_{U+1}(α)` satisfying simultaneously:
1. `u - 4 ≤ ostrowskiVal α q` and `‖q α‖ < 2 / Q_u(α)`,
2. `‖q β‖ < Q_u(α) / Q_{U+1}(α)` and `q · ‖q α‖ · ‖q β‖ < 2`, and
3. `q < Q_{U+1}(α) < Q_u(α) · Q'_{v_β(q)+3}(β) ≤ Q_{v_α(q)+4}(α) · Q'_{v_β(q)+3}(β)`. -/
theorem universal_asymmetric_dual_ostrowski_valuation_exceeds_q {α β : ℝ}
    (hirrα : ∀ r : ℚ, (r : ℝ) ≠ α) (hirrβ : ∀ r : ℚ, (r : ℝ) ≠ β)
    {u U : ℕ} (hu : 2 ≤ u) (hU : u ≤ U) :
    ∃ q : ℕ,
      gaussConvDen α (u - 1) ≤ q ∧
      q < gaussConvDen α (U + 1) ∧
      u - 4 ≤ ostrowskiVal α q ∧
      nearestIntDist ((q : ℝ) * α) < 2 / (gaussConvDen α u : ℝ) ∧
      nearestIntDist ((q : ℝ) * β) < (gaussConvDen α u : ℝ) / (gaussConvDen α (U + 1) : ℝ) ∧
      (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) < 2 ∧
      gaussConvDen α (U + 1) < gaussConvDen α u * gaussConvDen β (ostrowskiVal β q + 3) ∧
      gaussConvDen α u * gaussConvDen β (ostrowskiVal β q + 3) ≤
        gaussConvDen α (ostrowskiVal α q + 4) * gaussConvDen β (ostrowskiVal β q + 3) := by
  obtain ⟨hfα, hfα0, hfα1⟩ := fract_irrational_bounds_np hirrα
  obtain ⟨hfβ, hfβ0, hfβ1⟩ := fract_irrational_bounds_np hirrβ
  let a := gaussPQ (Int.fract α)
  let b := gaussPQ (Int.fract β)
  have ha : ∀ n, 1 ≤ a n := gaussPQ_ge_one hfα hfα0 hfα1
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfβ hfβ0 hfβ1
  let S := ostrowskiSuffixFinset a u U
  let N := S.card
  have hcard_ge : cfDen a (U + 1) ≤ cfDen a u * N :=
    (ostrowskiSuffixFinset_card_sandwich ha (by omega) hU).1
  have hQu_lt_QU1 : cfDen a u < cfDen a (U + 1) := by
    have hle : cfDen a u ≤ cfDen a U := cfDen_mono_np ha hU
    have hlt_U : cfDen a U < cfDen a (U + 1) := by
      rcases U with _ | J
      · omega
      · have hrec : cfDen a (J + 1 + 1) = a (J + 1) * cfDen a (J + 1) + cfDen a J := rfl
        have hpos : 1 ≤ cfDen a J := (cfDen_pos ha J).1
        have hmul : cfDen a (J + 1) ≤ a (J + 1) * cfDen a (J + 1) :=
          Nat.le_mul_of_pos_left _ (ha (J + 1))
        rw [hrec]; omega
    exact lt_of_le_of_lt hle hlt_U
  have hN_ge2 : 2 ≤ N := by
    by_contra hlt2; push Not at hlt2
    have hN_le1 : N ≤ 1 := by omega
    have : cfDen a u * N ≤ cfDen a u * 1 := Nat.mul_le_mul_left _ hN_le1
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h0_mem : 0 ∈ S := by
    simp only [S, ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range]
    refine ⟨lt_of_lt_of_le zero_lt_one (cfDen_pos ha (U + 1)).1, fun m _ => ?_⟩
    have hspec := ostrowskiDigit_spec ha 0
    have hsum := hspec.2.1
    simp only [Nat.zero_add] at hsum
    by_contra hne
    have hm_or : m < 2 ∨ 1 < m := by omega
    rcases hm_or with hm_lt2 | hm_gt1
    · have hpos_term : 1 ≤ ostrowskiDigit a 0 m * cfDen a m :=
        Nat.mul_pos (Nat.pos_of_ne_zero hne) (cfDen_pos ha m).1
      have hle_sum : ostrowskiDigit a 0 m * cfDen a m ≤
          ∑ k ∈ Finset.range 2, ostrowskiDigit a 0 k * cfDen a k :=
        Finset.single_le_sum (f := fun k => ostrowskiDigit a 0 k * cfDen a k)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hm_lt2)
      omega
    · exact hne (hspec.1 m hm_gt1)
  -- Circle pigeonhole on `S` into `N` bins of width `1 / N`
  have hex_pair :
      ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₂ < q₁ ∧
        nearestIntDist (((q₁ - q₂ : ℕ) : ℝ) * β) < 1 / (N : ℝ) := by
    by_cases hhit : ∃ q₁ ∈ S, phaseBin N ((q₁ : ℝ) * β) = N - 1
    · rcases hhit with ⟨q₁, hq₁_mem, hbin_eq⟩
      have hq₁_pos : 0 < q₁ := by
        by_contra h0; push Not at h0
        have hq₁0 : q₁ = 0 := by omega
        subst hq₁0
        have hbin0 : phaseBin N ((0 : ℕ) * β) = 0 := by
          dsimp [phaseBin]; simp
        omega
      refine ⟨q₁, hq₁_mem, 0, h0_mem, hq₁_pos, ?_⟩
      simp only [Nat.sub_zero]
      have hfl_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) * Int.fract ((q₁ : ℝ) * β) := by
        have h1 : (phaseBin N ((q₁ : ℝ) * β) : ℝ) ≤ (N : ℝ) * Int.fract ((q₁ : ℝ) * β) :=
          Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (Int.fract_nonneg _))
        rwa [hbin_eq] at h1
      have hfr_ge : ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ Int.fract ((q₁ : ℝ) * β) :=
        (div_le_iff₀ hN_pos).mpr (by rwa [mul_comm])
      have hfr_ne : Int.fract ((q₁ : ℝ) * β) ≠ ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
        intro heq
        have hfr_def : (q₁ : ℝ) * β = Int.fract ((q₁ : ℝ) * β) + (⌊(q₁ : ℝ) * β⌋ : ℝ) :=
          (Int.fract_add_floor ((q₁ : ℝ) * β)).symm
        rw [heq] at hfr_def
        have hq₁_r_ne : (q₁ : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq₁_pos)
        let num_q : ℚ := ((N - 1 : ℕ) : ℚ) + (⌊(q₁ : ℝ) * β⌋ : ℚ) * (N : ℚ)
        let den_q : ℚ := (q₁ : ℚ) * (N : ℚ)
        apply hirrβ (num_q / den_q)
        dsimp [num_q, den_q]
        push_cast
        rw [div_eq_iff (mul_ne_zero hq₁_r_ne (ne_of_gt hN_pos))]
        have hmulN := congrArg (· * (N : ℝ)) hfr_def
        change ((q₁ : ℝ) * β) * (N : ℝ) =
          (((N - 1 : ℕ) : ℝ) / (N : ℝ) + (⌊(q₁ : ℝ) * β⌋ : ℝ)) * (N : ℝ) at hmulN
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hN_pos)] at hmulN
        linarith
      have hfr_gt : ((N - 1 : ℕ) : ℝ) / (N : ℝ) < Int.fract ((q₁ : ℝ) * β) :=
        lt_of_le_of_ne hfr_ge (Ne.symm hfr_ne)
      have h1_sub : 1 - ((N - 1 : ℕ) : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_div, div_self (ne_of_gt hN_pos)]
        ring
      have hfr_lt1 : Int.fract ((q₁ : ℝ) * β) < 1 := Int.fract_lt_one _
      have hsub := nearestIntDist_le_abs_sub_int ((q₁ : ℝ) * β) (⌊(q₁ : ℝ) * β⌋ + 1)
      have hid : (q₁ : ℝ) * β - ((⌊(q₁ : ℝ) * β⌋ + 1 : ℤ) : ℝ) =
          -(1 - Int.fract ((q₁ : ℝ) * β)) := by
        have := Int.self_sub_floor ((q₁ : ℝ) * β)
        push_cast; linarith
      rw [hid, abs_neg, abs_of_pos (by linarith)] at hsub
      linarith
    · push Not at hhit
      have hmaps : ∀ x ∈ S, phaseBin N ((x : ℝ) * β) ∈ Finset.range (N - 1) := by
        intro x hx
        have hlt_N := (phaseBin_lt_and_approx (by omega : 1 ≤ N) ((x : ℝ) * β)).1
        have hne := hhit x hx
        exact Finset.mem_range.mpr (by omega)
      have hcard_lt : (Finset.range (N - 1)).card < S.card := by
        rw [Finset.card_range]; dsimp [N] at *; omega
      obtain ⟨x, hx, y, hy, hne, hbin_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
      have hpair_close :
          ∀ {a₁ a₂ : ℕ}, a₁ ∈ S → a₂ ∈ S → a₂ < a₁ →
            phaseBin N ((a₁ : ℝ) * β) = phaseBin N ((a₂ : ℝ) * β) →
            nearestIntDist (((a₁ - a₂ : ℕ) : ℝ) * β) < 1 / (N : ℝ) := by
        intro a₁ a₂ _ _ hlt_a heq_b
        let bin := phaseBin N ((a₁ : ℝ) * β)
        have hfl1_lo : (bin : ℝ) ≤ (N : ℝ) * Int.fract ((a₁ : ℝ) * β) :=
          Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (Int.fract_nonneg _))
        have hfl1_hi : (N : ℝ) * Int.fract ((a₁ : ℝ) * β) < (bin : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hfl2_lo : (bin : ℝ) ≤ (N : ℝ) * Int.fract ((a₂ : ℝ) * β) := by
          dsimp [bin]; rw [heq_b]
          exact Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (Int.fract_nonneg _))
        have hfl2_hi : (N : ℝ) * Int.fract ((a₂ : ℝ) * β) < (bin : ℝ) + 1 := by
          dsimp [bin]; rw [heq_b]; exact Nat.lt_floor_add_one _
        have hdiff_N :
            |(N : ℝ) * (Int.fract ((a₁ : ℝ) * β) - Int.fract ((a₂ : ℝ) * β))| < 1 := by
          rw [abs_lt]; constructor <;> linarith
        rw [abs_mul, abs_of_pos hN_pos] at hdiff_N
        have hfr_diff :
            |Int.fract ((a₁ : ℝ) * β) - Int.fract ((a₂ : ℝ) * β)| < 1 / (N : ℝ) := by
          rw [lt_div_iff₀ hN_pos, mul_comm]; exact hdiff_N
        let K_int : ℤ := ⌊(a₁ : ℝ) * β⌋ - ⌊(a₂ : ℝ) * β⌋
        have hsub := nearestIntDist_le_abs_sub_int (((a₁ - a₂ : ℕ) : ℝ) * β) K_int
        have hid :
            ((a₁ - a₂ : ℕ) : ℝ) * β - (K_int : ℝ) =
              Int.fract ((a₁ : ℝ) * β) - Int.fract ((a₂ : ℝ) * β) := by
          have h1 := Int.self_sub_floor ((a₁ : ℝ) * β)
          have h2 := Int.self_sub_floor ((a₂ : ℝ) * β)
          rw [Nat.cast_sub (le_of_lt hlt_a)]
          dsimp [K_int]; push_cast; linarith
        rw [hid] at hsub
        exact lt_of_le_of_lt hsub hfr_diff
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact ⟨y, hy, x, hx, hxy, hpair_close hy hx hxy hbin_eq.symm⟩
      · exact False.elim (hne rfl)
      · exact ⟨x, hx, y, hy, hyx, hpair_close hx hy hyx hbin_eq⟩
  obtain ⟨q₁, hq₁, q₂, hq₂, hlt, hβ_lt_N⟩ := hex_pair
  let q : ℕ := q₁ - q₂
  obtain ⟨hgap, hq_lt_U1⟩ := ostrowskiSuffixFinset_min_gap ha (by omega) hU hq₁ hq₂ hlt
  have hq_ge_u1 : cfDen a (u - 1) ≤ q := by dsimp [q]; omega
  have hq_ge1 : 1 ≤ q := le_trans (cfDen_pos ha (u - 1)).1 hq_ge_u1
  have hα_lt : nearestIntDist ((q : ℝ) * α) < 2 / (cfDen a u : ℝ) :=
    ostrowskiSuffix_diff_nearestIntDist_lt hirrα hq₁ hq₂ (le_of_lt hlt)
  have hQu_pos : (0 : ℝ) < (cfDen a u : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos ha u).1
  have hQU1_pos : (0 : ℝ) < (cfDen a (U + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos ha (U + 1)).1
  have hinv_N_le : 1 / (N : ℝ) ≤ (cfDen a u : ℝ) / (cfDen a (U + 1) : ℝ) := by
    rw [div_le_div_iff₀ hN_pos hQU1_pos, one_mul]
    exact_mod_cast hcard_ge
  have hβ_lt : nearestIntDist ((q : ℝ) * β) < (cfDen a u : ℝ) / (cfDen a (U + 1) : ℝ) :=
    lt_of_lt_of_le hβ_lt_N hinv_N_le
  have hq_lt_r : (q : ℝ) < (cfDen a (U + 1) : ℝ) := by exact_mod_cast hq_lt_U1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge1
  have hprod_lt2 :
      (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) < 2 := by
    have h1 : (q : ℝ) * nearestIntDist ((q : ℝ) * α) <
        (cfDen a (U + 1) : ℝ) * (2 / (cfDen a u : ℝ)) :=
      mul_lt_mul'' hq_lt_r hα_lt (le_of_lt hq_pos) (nearestIntDist_nonneg _)
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)
        < ((cfDen a (U + 1) : ℝ) * (2 / (cfDen a u : ℝ))) *
            ((cfDen a u : ℝ) / (cfDen a (U + 1) : ℝ)) :=
          mul_lt_mul'' h1 hβ_lt
            (mul_nonneg (le_of_lt hq_pos) (nearestIntDist_nonneg _)) (nearestIntDist_nonneg _)
      _ = 2 * ((cfDen a (U + 1) : ℝ) / (cfDen a (U + 1) : ℝ)) *
            ((cfDen a u : ℝ) / (cfDen a u : ℝ)) := by ring
      _ = 2 := by rw [div_self (ne_of_gt hQU1_pos), div_self (ne_of_gt hQu_pos)]; ring
  -- Deduce Ostrowski trailing-zero valuation lower bounds on `α` and `β`
  have hα_sand := (ostrowski_nearestIntDist_sandwich hirrα hq_ge1).1
  have hβ_sand := (ostrowski_nearestIntDist_sandwich hirrβ hq_ge1).1
  have h2_Qu2 : 2 * cfDen a (u - 2) ≤ cfDen a u := by
    have hrec : cfDen a ((u - 2) + 2) =
        a ((u - 2) + 1) * cfDen a ((u - 2) + 1) + cfDen a (u - 2) := rfl
    have hle1 : cfDen a (u - 2) ≤ cfDen a ((u - 2) + 1) := cfDen_le_succ_np ha (u - 2)
    have hmul : cfDen a (u - 2) ≤ a ((u - 2) + 1) * cfDen a ((u - 2) + 1) :=
      le_trans hle1 (Nat.le_mul_of_pos_left _ (ha ((u - 2) + 1)))
    rw [show (u - 2) + 2 = u by omega] at hrec
    omega
  have hQu2_pos : (0 : ℝ) < (cfDen a (u - 2) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos ha (u - 2)).1
  have h2_div_le : 2 / (cfDen a u : ℝ) ≤ 1 / (cfDen a (u - 2) : ℝ) := by
    rw [div_le_div_iff₀ hQu_pos hQu2_pos, one_mul]
    exact_mod_cast h2_Qu2
  have hQu2_lt_val : (cfDen a (u - 2) : ℝ) < (gaussConvDen α (ostrowskiVal α q + 3) : ℝ) := by
    have hlt_inv : 1 / (gaussConvDen α (ostrowskiVal α q + 3) : ℝ) < 1 / (cfDen a (u - 2) : ℝ) :=
      lt_of_lt_of_le (lt_trans hα_sand hα_lt) h2_div_le
    have hval_pos : (0 : ℝ) < (gaussConvDen α (ostrowskiVal α q + 3) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos ha (ostrowskiVal α q + 3)).1
    rw [one_div_lt_one_div hval_pos hQu2_pos] at hlt_inv
    exact hlt_inv
  have hu4_le_val : u - 4 ≤ ostrowskiVal α q := by
    have hnat_lt : cfDen a (u - 2) < cfDen a (ostrowskiVal α q + 3) := by
      exact_mod_cast hQu2_lt_val
    by_contra hlt_v; push Not at hlt_v
    have hle_d : cfDen a (ostrowskiVal α q + 3) ≤ cfDen a (u - 2) :=
      cfDen_mono_np ha (by omega)
    omega
  have hQu_le_val4 : gaussConvDen α u ≤ gaussConvDen α (ostrowskiVal α q + 4) :=
    cfDen_mono_np ha (by omega)
  have hQU1_lt_prod :
      gaussConvDen α (U + 1) < gaussConvDen α u * gaussConvDen β (ostrowskiVal β q + 3) := by
    have hlt_b : 1 / (gaussConvDen β (ostrowskiVal β q + 3) : ℝ) <
        (cfDen a u : ℝ) / (cfDen a (U + 1) : ℝ) := lt_trans hβ_sand hβ_lt
    have hQb_pos : (0 : ℝ) < (gaussConvDen β (ostrowskiVal β q + 3) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (ostrowskiVal β q + 3)).1
    rw [div_lt_div_iff₀ hQb_pos hQU1_pos, one_mul] at hlt_b
    exact_mod_cast hlt_b
  exact ⟨q, hq_ge_u1, hq_lt_U1, hu4_le_val, hα_lt, hβ_lt, hprod_lt2, hQU1_lt_prod,
    Nat.mul_le_mul_right _ hQu_le_val4⟩

end TruthMines.LittlewoodConjecture
