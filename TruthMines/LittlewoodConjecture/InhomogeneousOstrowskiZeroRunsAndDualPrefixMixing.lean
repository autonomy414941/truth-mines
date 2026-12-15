import TruthMines.LittlewoodConjecture.HyperbolicPellInhomogeneousEquivalenceAndCrossTwist

/-!
# Inhomogeneous Ostrowski–Descombes Zero-Run Equivalence, Four-Way `(√2, √3)` Duality, and Dual Prefix Mixing

This module bridges Phase 20's `SL₂(ℤ)` hyperbolic Pell–inhomogeneous three-way equivalence and
Phase 19's iterated Cauchy–Davenport multi-block Ostrowski circle covering through the canonical
alternating inhomogeneous Ostrowski–Descombes digit expansion:

1. **Canonical Alternating Inhomogeneous Ostrowski–Descombes Expansion (`inhomOstrowskiRem`,
   `inhomOstrowskiDigit`, `inhomOstrowskiConv`, `inhomOstrowskiDigit_spec`,
   `inhomOstrowskiConv_ostrowskiDigit_eq`, `inhomOstrowski_approx_of_zero_run`)**:
   - Constructs for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero `Bad(ℝ)`
     hypothesis) and **every** real target `β ∈ ℝ` a Markov-admissible non-negative digit stream
     `d_m(β) = inhomOstrowskiDigit b β m` (`d_0 < b_0`, `d_m ≤ b_m`, `d_{m+1} = b_{m+1} → d_m = 0`)
     whose truncated convergent integers `q_N(β) = ∑_{m < N} d_m(β) Q_m < Q_N` recover `d_m(β)` as
     their finite `ostrowskiDigit`s and satisfy `‖q_N(β) θ - β‖ ≤ |z_N(β)| ≤ θ_{N-1} < 1 / Q_N`,
     collapsing across any consecutive zero run `d_N = ⋯ = d_{N+L-1} = 0` to
     `‖q_N(β) θ - β‖ ≤ θ_{N+L-1} < 1 / Q_{N+L}` and `q_N(β) ‖q_N(β) θ - β‖ < Q_N / Q_{N+L}`.

2. **Zero-Carryover Cylinder Interior Stability & Deterministic Zero-Run Forcing
   (`inhomOstrowskiDigit_match_and_zero_run_of_approx`, `inhomOstrowskiDigit_mul_cfReal`,
   `ostrowskiDigit_prefix_of_approx`)**:
   - Proves without `Bad(ℝ)` hypotheses that `0` sits strictly inside every alternating Ostrowski
     remainder tile at margin `≥ θ_{K+2}`, so any integer `q < Q_{K+1}` with
     `‖q θ - β‖ < θ_{K+L+1}` (`L ≥ 1`) deterministically forces exact digit agreement
     `∀ m ≤ K, inhomOstrowskiDigit b β m = ostrowskiDigit b q m` **and** an immediate consecutive
     zero run `∀ m ∈ (K, K + L], inhomOstrowskiDigit b β m = 0` with zero `0.999…`-type carryover
     ambiguity; specializing `β = q θ` yields `inhomOstrowskiDigit b (q * θ) m = ostrowskiDigit b q m`
     for all `q, m ∈ ℕ` and arbitrary-height prefix forcing `ostrowskiDigit_prefix_of_approx`.

3. **Unconditional `Bad(ℝ)` Signed Ostrowski Zero-Run Equivalence & Four-Way `(√2, √3)` Duality
   (`bad_twisted_inhomogeneous_iff_signed_ostrowski_zero_runs`,
   `twistedInhomogeneousDecay_iff_signed_ostrowski_zero_runs`,
   `sqrt2_sqrt3_four_way_ostrowski_pell_equivalence`,
   `sqrt2_sqrt3_syndetic_ostrowski_digits_of_not_littlewoodPair`)**:
   - Proves for **every** `α ∈ Bad(ℝ)` and **every** `β ∈ ℝ` (with no `β ∉ ℤα + ℤ` side condition)
     that `liminf_{|M| → ∞} |M| · ‖M α - β‖ = 0` holds if and only if either `+β` or `-β` exhibits
     unbounded consecutive zero runs after arbitrarily high nonzero Ostrowski digits in base `α`,
     upgrading Phase 20 to a complete **four-way equivalence** for `(√2, √3)` in base `1 + √2` and
     proving uniform syndeticity (bounded zero-run gaps across all four signed cross-expansions)
     under `¬ LittlewoodPair √2 √3`.

4. **Universal Dual Ostrowski Joint Prefix Mixing & Explicit Polynomial Joint Realization
   (`dual_ostrowski_joint_prefix_surjective_of_not_littlewoodPair`,
   `littlewoodPair_of_dual_ostrowski_forbidden_joint_prefix`,
   `bad_dual_ostrowski_polynomial_joint_prefix_bound`,
   `sqrt2_sqrt3_dual_ostrowski_polynomial_joint_prefix_bound`)**:
   - Couples Section 2's zero-carryover cylinder stability with Phase 18's 1-digit buffered
     additivity and Phase 19's iterated Cauchy–Davenport multi-block covering to prove that for
     **every** `(α, β) ∈ (ℝ \ ℚ)²` (zero `Bad(ℝ)` hypothesis), `¬ LittlewoodPair α β` forces 100%
     joint surjectivity of arbitrary Markov-admissible Ostrowski prefix pairs
     `((w_0, …, w_W), (v_0, …, v_V))` realized simultaneously by infinitely many `q ∈ ℕ`, with an
     explicit polynomial height bound on `Bad(ℝ)²` and `(√2, √3)`.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Canonical Alternating Inhomogeneous Ostrowski–Descombes Expansion -/

/-- One-step alternating inhomogeneous Ostrowski digit selector at level `m` and remainder `z`. -/
noncomputable def inhomOstrowskiDigitAt (b : ℕ → ℕ) (m : ℕ) (z : ℝ) : ℕ :=
  if m % 2 = 0 then
    if z < cfAbsErr b (m + 1) then 0
    else Nat.floor ((z - cfAbsErr b (m + 1)) / cfAbsErr b m) + 1
  else
    if z ≤ cfAbsErr b (m + 1) then 0
    else Nat.ceil ((z - cfAbsErr b (m + 1)) / cfAbsErr b m)

/-- Alternating inhomogeneous Ostrowski remainder stream `z_m(β)` (`m ∈ ℕ`), initialized at
`z_0(β) = Int.fract (β + θ_0) - θ_0 ∈ [-θ_0, 1 - θ_0)` and updated via `z_{m+1} = d_m θ_m - z_m`. -/
noncomputable def inhomOstrowskiRem (b : ℕ → ℕ) (β : ℝ) : ℕ → ℝ
  | 0 => Int.fract (β + cfAbsErr b 0) - cfAbsErr b 0
  | m + 1 =>
      let z := inhomOstrowskiRem b β m
      (inhomOstrowskiDigitAt b m z : ℝ) * cfAbsErr b m - z

/-- Canonical `m`-th alternating inhomogeneous Ostrowski–Descombes digit `d_m(β) ∈ ℕ` of `β ∈ ℝ`
with respect to partial-quotient sequence `b : ℕ → ℕ`. -/
noncomputable def inhomOstrowskiDigit (b : ℕ → ℕ) (β : ℝ) (m : ℕ) : ℕ :=
  inhomOstrowskiDigitAt b m (inhomOstrowskiRem b β m)

/-- Truncated inhomogeneous Ostrowski denominator `q_N(β) = ∑_{m < N} d_m(β) Q_m ∈ ℕ`. -/
noncomputable def inhomOstrowskiConv (b : ℕ → ℕ) (β : ℝ) (N : ℕ) : ℕ :=
  ∑ m ∈ Finset.range N, inhomOstrowskiDigit b β m * cfDen b m

/-- Associated integer shift `K_N(β) = ∑_{m < N} d_m(β) P_m - ⌊β + θ_0⌋ ∈ ℤ` satisfying
`(q_N(β) θ - β) - K_N(β) = (-1)^{N+1} z_N(β)`. -/
noncomputable def inhomOstrowskiShift (b : ℕ → ℕ) (β : ℝ) (N : ℕ) : ℤ :=
  (∑ m ∈ Finset.range N, (inhomOstrowskiDigit b β m : ℤ) * (cfNum b m : ℤ)) -
    Int.floor (β + cfAbsErr b 0)

private lemma cfDen_ge_add_two_io {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ n : ℕ, n + 2 ≤ cfDen b (n + 2)
  | 0 => by
      dsimp [cfDen]
      have : 1 ≤ b 1 * b 0 := Nat.mul_pos (hb 1) (hb 0)
      omega
  | n + 1 => by
      have ih := cfDen_ge_add_two_io hb n
      have hpos : 1 ≤ cfDen b (n + 1) := (cfDen_pos hb (n + 1)).1
      have hrec : cfDen b (n + 1 + 2) = b (n + 2) * cfDen b (n + 2) + cfDen b (n + 1) := rfl
      have hmul : n + 2 ≤ b (n + 2) * cfDen b (n + 2) :=
        le_trans ih (Nat.le_mul_of_pos_left _ (hb (n + 2)))
      rw [hrec]; omega

private lemma cfDen_le_and_lt_succ_io {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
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

private lemma cfDen_mono_io {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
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
      · exact le_trans (ih (by omega)) ((cfDen_le_and_lt_succ_io hb).1 j)

private lemma cfDen_double_step_two_pow {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ (J N : ℕ), 1 ≤ N → 2 ^ J * cfDen b N ≤ cfDen b (N + 2 * J)
  | 0, N, _ => by simp
  | J + 1, N, hN => by
      have ih := cfDen_double_step_two_pow hb J N hN
      have hidx : N + 2 * (J + 1) = (N + 2 * J) + 2 := by omega
      rw [hidx]
      have hrec : cfDen b (N + 2 * J + 2) =
          b (N + 2 * J + 1) * cfDen b (N + 2 * J + 1) + cfDen b (N + 2 * J) := rfl
      have hle1 : cfDen b (N + 2 * J) ≤ cfDen b (N + 2 * J + 1) :=
        (cfDen_le_and_lt_succ_io hb).1 (N + 2 * J)
      have hmul : cfDen b (N + 2 * J) ≤ b (N + 2 * J + 1) * cfDen b (N + 2 * J + 1) :=
        le_trans hle1 (Nat.le_mul_of_pos_left _ (hb (N + 2 * J + 1)))
      have h2 : 2 * cfDen b (N + 2 * J) ≤ cfDen b (N + 2 * J + 2) := by rw [hrec]; omega
      calc 2 ^ (J + 1) * cfDen b N = 2 * (2 ^ J * cfDen b N) := by rw [pow_succ']; ring
        _ ≤ 2 * cfDen b (N + 2 * J) := Nat.mul_le_mul_left 2 ih
        _ ≤ cfDen b (N + 2 * J + 2) := h2

private lemma cfAbsErr_rec_and_base_io (b : ℕ → ℕ) :
    (∀ n : ℕ, cfAbsErr b n = (b (n + 1) : ℝ) * cfAbsErr b (n + 1) + cfAbsErr b (n + 2)) ∧
      cfAbsErr b 0 = cfReal b ∧
      (b 0 : ℝ) * cfAbsErr b 0 + cfAbsErr b 1 = 1 := by
  refine ⟨fun n => ?_, ?_, ?_⟩
  · have hsrec : cfSignedErr b (n + 2) =
        (b (n + 1) : ℝ) * cfSignedErr b (n + 1) + cfSignedErr b n := by
      dsimp [cfSignedErr, cfDen, cfNum]; push_cast; ring
    dsimp [cfAbsErr]
    rw [hsrec, pow_succ (-1 : ℝ) (n + 1), pow_succ (-1 : ℝ) n]
    ring
  · dsimp [cfAbsErr, cfSignedErr, cfDen, cfNum]; ring
  · dsimp [cfAbsErr, cfSignedErr, cfDen, cfNum]; ring

private lemma cfAbsErr_bounds_io {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    cfSignedErr b n = (-1 : ℝ) ^ n * cfAbsErr b n ∧
      0 < cfAbsErr b n ∧
      1 / (cfDen b (n + 2) : ℝ) < cfAbsErr b n ∧
      cfAbsErr b n < 1 / (cfDen b (n + 1) : ℝ) := by
  have hsign : cfSignedErr b n = (-1 : ℝ) ^ n * cfAbsErr b n := by
    dsimp [cfAbsErr]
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
  have hD_gt : (cfDen b (n + 1) : ℝ) < D := by
    dsimp [D]; linarith [mul_pos hθ.1 hQn_pos]
  have hD_lt_Qn2 : D < (cfDen b (n + 2) : ℝ) := by
    have hsum_le : cfDen b (n + 1) + cfDen b n ≤ cfDen b (n + 2) := by
      have hrec : cfDen b (n + 2) = b (n + 1) * cfDen b (n + 1) + cfDen b n := rfl
      have hmul : cfDen b (n + 1) ≤ b (n + 1) * cfDen b (n + 1) :=
        Nat.le_mul_of_pos_left _ (hb (n + 1))
      omega
    have hsum_real : (cfDen b (n + 1) : ℝ) + (cfDen b n : ℝ) ≤ (cfDen b (n + 2) : ℝ) := by
      exact_mod_cast hsum_le
    have hθQ : θ * (cfDen b n : ℝ) < (cfDen b n : ℝ) := by
      calc θ * (cfDen b n : ℝ) < 1 * (cfDen b n : ℝ) :=
            mul_lt_mul_of_pos_right hθ.2 hQn_pos
        _ = (cfDen b n : ℝ) := one_mul _
    dsimp [D]; linarith
  refine ⟨hsign, ?_, ?_, ?_⟩
  · rw [hexact]; exact div_pos one_pos hD_pos
  · rw [hexact]; exact one_div_lt_one_div_of_lt hD_pos hD_lt_Qn2
  · rw [hexact]; exact one_div_lt_one_div_of_lt hQn1_pos hD_gt

private lemma cfAbsErr_sub_succ_ge {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    cfAbsErr b (n + 1) < cfAbsErr b n ∧
      cfAbsErr b (n + 2) ≤ cfAbsErr b n - cfAbsErr b (n + 1) := by
  have hrec := (cfAbsErr_rec_and_base_io b).1 n
  have h1_pos := (cfAbsErr_bounds_io hb (n + 1)).2.1
  have h2_pos := (cfAbsErr_bounds_io hb (n + 2)).2.1
  have hb1 : (1 : ℝ) ≤ (b (n + 1) : ℝ) := by exact_mod_cast hb (n + 1)
  have hmul : cfAbsErr b (n + 1) ≤ (b (n + 1) : ℝ) * cfAbsErr b (n + 1) :=
    le_mul_of_one_le_left (le_of_lt h1_pos) hb1
  exact ⟨by linarith, by linarith⟩

private lemma cfAbsErr_antitone_io {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ {a c : ℕ}, a ≤ c → cfAbsErr b c ≤ cfAbsErr b a := by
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
      · exact le_trans (le_of_lt (cfAbsErr_sub_succ_ge hb j).1) (ih (by omega))

private noncomputable def inhomCap (b : ℕ → ℕ) (β : ℝ) : ℕ → ℕ
  | 0 => b 0 - 1
  | m + 1 => if inhomOstrowskiDigit b β m = 0 then b (m + 1) else b (m + 1) - 1

private lemma inhomOstrowskiDigitAt_step {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (m cap : ℕ) (z : ℝ)
    (hz : if m % 2 = 0 then
        -cfAbsErr b m ≤ z ∧ z < (cap : ℝ) * cfAbsErr b m + cfAbsErr b (m + 1)
      else
        -cfAbsErr b m < z ∧ z ≤ (cap : ℝ) * cfAbsErr b m + cfAbsErr b (m + 1)) :
    let d := inhomOstrowskiDigitAt b m z
    let z' := (d : ℝ) * cfAbsErr b m - z
    let cap' := if d = 0 then b (m + 1) else b (m + 1) - 1
    d ≤ cap ∧
      (if (m + 1) % 2 = 0 then
        -cfAbsErr b (m + 1) ≤ z' ∧
          z' < (cap' : ℝ) * cfAbsErr b (m + 1) + cfAbsErr b (m + 2)
      else
        -cfAbsErr b (m + 1) < z' ∧
          z' ≤ (cap' : ℝ) * cfAbsErr b (m + 1) + cfAbsErr b (m + 2)) := by
  dsimp only
  have hθm_pos : 0 < cfAbsErr b m := (cfAbsErr_bounds_io hb m).2.1
  have hrec := (cfAbsErr_rec_and_base_io b).1 m
  have hb1 : 1 ≤ b (m + 1) := hb (m + 1)
  have hsub_eq :
      ((b (m + 1) - 1 : ℕ) : ℝ) * cfAbsErr b (m + 1) + cfAbsErr b (m + 2) =
        cfAbsErr b m - cfAbsErr b (m + 1) := by
    rw [Nat.cast_sub hb1, Nat.cast_one, hrec]; ring
  by_cases hm : m % 2 = 0
  · have hm1 : (m + 1) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte] at hz
    simp only [inhomOstrowskiDigitAt, hm, hm1, ↓reduceIte]
    by_cases hlt : z < cfAbsErr b (m + 1)
    · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_mul, zero_sub]
      refine ⟨Nat.zero_le cap, ?_, ?_⟩
      · linarith
      · linarith [hz.1, hrec]
    · simp only [hlt, ↓reduceIte]
      push Not at hlt
      let t : ℝ := (z - cfAbsErr b (m + 1)) / cfAbsErr b m
      have ht_nonneg : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hθm_pos)
      have ht_lt : t < (cap : ℝ) := by
        dsimp [t]
        rw [div_lt_iff₀ hθm_pos]
        linarith [hz.2]
      have hfl_lt : Nat.floor ((z - cfAbsErr b (m + 1)) / cfAbsErr b m) < cap :=
        (Nat.floor_lt ht_nonneg).mpr ht_lt
      have hd_ne : Nat.floor ((z - cfAbsErr b (m + 1)) / cfAbsErr b m) + 1 ≠ 0 := by omega
      simp only [hd_ne, ↓reduceIte]
      have hfl_le : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht_nonneg
      have ht_lt_fl1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
      have hz_lo : (Nat.floor t : ℝ) * cfAbsErr b m + cfAbsErr b (m + 1) ≤ z := by
        have := (le_div_iff₀ hθm_pos).mp hfl_le
        linarith
      have hz_hi : z < ((Nat.floor t : ℝ) + 1) * cfAbsErr b m + cfAbsErr b (m + 1) := by
        have := (div_lt_iff₀ hθm_pos).mp ht_lt_fl1
        linarith
      dsimp [t] at hz_lo hz_hi
      refine ⟨by omega, ?_, ?_⟩
      · push_cast; linarith
      · rw [hsub_eq]; push_cast; linarith
  · have hm1 : (m + 1) % 2 = 0 := by omega
    simp only [hm, ↓reduceIte] at hz
    simp only [inhomOstrowskiDigitAt, hm, hm1, ↓reduceIte]
    by_cases hle : z ≤ cfAbsErr b (m + 1)
    · simp only [hle, ↓reduceIte, Nat.cast_zero, zero_mul, zero_sub]
      refine ⟨Nat.zero_le cap, ?_, ?_⟩
      · linarith
      · linarith [hz.1, hrec]
    · simp only [hle, ↓reduceIte]
      push Not at hle
      let t : ℝ := (z - cfAbsErr b (m + 1)) / cfAbsErr b m
      have ht_pos : 0 < t := div_pos (by linarith) hθm_pos
      have ht_le : t ≤ (cap : ℝ) := by
        dsimp [t]
        rw [div_le_iff₀ hθm_pos]
        linarith [hz.2]
      have hceil_le : Nat.ceil t ≤ cap := Nat.ceil_le.mpr ht_le
      have hceil_pos : 0 < Nat.ceil t := Nat.ceil_pos.mpr ht_pos
      have hd_ne : Nat.ceil ((z - cfAbsErr b (m + 1)) / cfAbsErr b m) ≠ 0 := ne_of_gt hceil_pos
      simp only [hd_ne, ↓reduceIte]
      have ht_le_c : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
      have hc_lt : (Nat.ceil t : ℝ) < t + 1 := Nat.ceil_lt_add_one (le_of_lt ht_pos)
      have hz_hi : z ≤ (Nat.ceil t : ℝ) * cfAbsErr b m + cfAbsErr b (m + 1) := by
        have := (div_le_iff₀ hθm_pos).mp ht_le_c
        linarith
      have hz_lo : ((Nat.ceil t : ℝ) - 1) * cfAbsErr b m + cfAbsErr b (m + 1) < z := by
        have h1 : (Nat.ceil t : ℝ) - 1 < t := by linarith
        have := (lt_div_iff₀ hθm_pos).mp h1
        linarith
      refine ⟨hceil_le, ?_, ?_⟩
      · linarith
      · rw [hsub_eq]; linarith

private lemma inhomOstrowski_inv_all {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (β : ℝ) :
    ∀ m : ℕ,
      (if m % 2 = 0 then
        -cfAbsErr b m ≤ inhomOstrowskiRem b β m ∧
          inhomOstrowskiRem b β m < (inhomCap b β m : ℝ) * cfAbsErr b m + cfAbsErr b (m + 1)
      else
        -cfAbsErr b m < inhomOstrowskiRem b β m ∧
          inhomOstrowskiRem b β m ≤ (inhomCap b β m : ℝ) * cfAbsErr b m + cfAbsErr b (m + 1)) ∧
      inhomOstrowskiDigit b β m ≤ inhomCap b β m
  | 0 => by
      have h0 : (0 : ℕ) % 2 = 0 := rfl
      have hbase := (cfAbsErr_rec_and_base_io b).2.2
      have hb0 : 1 ≤ b 0 := hb 0
      have hfr0 : 0 ≤ Int.fract (β + cfAbsErr b 0) := Int.fract_nonneg _
      have hfr1 : Int.fract (β + cfAbsErr b 0) < 1 := Int.fract_lt_one _
      have hcap0 :
          (inhomCap b β 0 : ℝ) * cfAbsErr b 0 + cfAbsErr b 1 = 1 - cfAbsErr b 0 := by
        dsimp [inhomCap]
        rw [Nat.cast_sub hb0, Nat.cast_one]
        linarith
      have hz0 :
          if (0 : ℕ) % 2 = 0 then
            -cfAbsErr b 0 ≤ inhomOstrowskiRem b β 0 ∧
              inhomOstrowskiRem b β 0 < (inhomCap b β 0 : ℝ) * cfAbsErr b 0 + cfAbsErr b 1
          else
            -cfAbsErr b 0 < inhomOstrowskiRem b β 0 ∧
              inhomOstrowskiRem b β 0 ≤ (inhomCap b β 0 : ℝ) * cfAbsErr b 0 + cfAbsErr b 1 := by
        simp only [h0, ↓reduceIte, inhomOstrowskiRem, hcap0]
        exact ⟨by linarith, by linarith⟩
      exact ⟨hz0, (inhomOstrowskiDigitAt_step hb 0 (inhomCap b β 0) _ hz0).1⟩
  | m + 1 => by
      have ih := (inhomOstrowski_inv_all hb β m).1
      have hstep := inhomOstrowskiDigitAt_step hb m (inhomCap b β m) (inhomOstrowskiRem b β m) ih
      have hz_next :
          if (m + 1) % 2 = 0 then
            -cfAbsErr b (m + 1) ≤ inhomOstrowskiRem b β (m + 1) ∧
              inhomOstrowskiRem b β (m + 1) <
                (inhomCap b β (m + 1) : ℝ) * cfAbsErr b (m + 1) + cfAbsErr b (m + 2)
          else
            -cfAbsErr b (m + 1) < inhomOstrowskiRem b β (m + 1) ∧
              inhomOstrowskiRem b β (m + 1) ≤
                (inhomCap b β (m + 1) : ℝ) * cfAbsErr b (m + 1) + cfAbsErr b (m + 2) := by
        dsimp only [inhomOstrowskiRem, inhomCap, inhomOstrowskiDigit]
        exact hstep.2
      exact ⟨hz_next,
        (inhomOstrowskiDigitAt_step hb (m + 1) (inhomCap b β (m + 1)) _ hz_next).1⟩

/-- **Canonical Alternating Inhomogeneous Ostrowski–Descombes Specification**:
for every `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`) and every `β ∈ ℝ`, the digits
`d_m = inhomOstrowskiDigit b β m` satisfy Markov admissibility (`d_0 < b_0`, `d_m ≤ b_m`,
`d_{m+1} = b_{m+1} → d_m = 0`) and the remainders `z_m = inhomOstrowskiRem b β m` satisfy the
telescoping approximation `(q_N(β) θ - β) - K_N(β) = (-1)^{N+1} z_N(β)` with
`|z_N(β)| ≤ θ_{N-1} < 1 / Q_N` for every `N ≥ 1`. -/
theorem inhomOstrowskiDigit_spec {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (β : ℝ) :
    inhomOstrowskiDigit b β 0 < b 0 ∧
      (∀ m, 1 ≤ m → inhomOstrowskiDigit b β m ≤ b m) ∧
      (∀ m, inhomOstrowskiDigit b β (m + 1) = b (m + 1) → inhomOstrowskiDigit b β m = 0) ∧
      (∀ N : ℕ,
        ((inhomOstrowskiConv b β N : ℝ) * cfReal b - β) - (inhomOstrowskiShift b β N : ℝ) =
          (-1 : ℝ) ^ (N + 1) * inhomOstrowskiRem b β N) ∧
      (∀ N : ℕ, 1 ≤ N →
        |inhomOstrowskiRem b β N| ≤ cfAbsErr b (N - 1) ∧
          cfAbsErr b (N - 1) < 1 / (cfDen b N : ℝ)) := by
  have hd0 : inhomOstrowskiDigit b β 0 < b 0 := by
    have hle := (inhomOstrowski_inv_all hb β 0).2
    dsimp [inhomCap] at hle
    have := hb 0; omega
  have hdm : ∀ m, 1 ≤ m → inhomOstrowskiDigit b β m ≤ b m := by
    intro m hm
    rcases m with _ | k
    · omega
    · have hle := (inhomOstrowski_inv_all hb β (k + 1)).2
      dsimp [inhomCap] at hle
      split_ifs at hle <;> omega
  have hmark : ∀ m, inhomOstrowskiDigit b β (m + 1) = b (m + 1) → inhomOstrowskiDigit b β m = 0 := by
    intro m heq
    have hle := (inhomOstrowski_inv_all hb β (m + 1)).2
    dsimp [inhomCap] at hle
    by_contra hne
    simp only [hne, ↓reduceIte] at hle
    have := hb (m + 1); omega
  have htel : ∀ N : ℕ,
      ((inhomOstrowskiConv b β N : ℝ) * cfReal b - β) - (inhomOstrowskiShift b β N : ℝ) =
        (-1 : ℝ) ^ (N + 1) * inhomOstrowskiRem b β N := by
    intro N
    induction N with
    | zero =>
        dsimp [inhomOstrowskiConv, inhomOstrowskiShift, inhomOstrowskiRem]
        have hfr : Int.fract (β + cfAbsErr b 0) =
            (β + cfAbsErr b 0) - (Int.floor (β + cfAbsErr b 0) : ℝ) := Int.self_sub_floor _
        push_cast; rw [hfr]; ring
    | succ k ih =>
        have hstep_rem : inhomOstrowskiRem b β (k + 1) =
            (inhomOstrowskiDigit b β k : ℝ) * cfAbsErr b k - inhomOstrowskiRem b β k := rfl
        have herr : (cfDen b k : ℝ) * cfReal b - (cfNum b k : ℝ) =
            (-1 : ℝ) ^ k * cfAbsErr b k := (cfAbsErr_bounds_io hb k).1
        have hconv_succ :
            (inhomOstrowskiConv b β (k + 1) : ℝ) =
              (inhomOstrowskiConv b β k : ℝ) +
                (inhomOstrowskiDigit b β k : ℝ) * (cfDen b k : ℝ) := by
          dsimp [inhomOstrowskiConv]
          rw [Finset.sum_range_succ]; push_cast; ring
        have hshift_succ :
            (inhomOstrowskiShift b β (k + 1) : ℝ) =
              (inhomOstrowskiShift b β k : ℝ) +
                (inhomOstrowskiDigit b β k : ℝ) * (cfNum b k : ℝ) := by
          dsimp [inhomOstrowskiShift]
          rw [Finset.sum_range_succ]; push_cast; ring
        calc ((inhomOstrowskiConv b β (k + 1) : ℝ) * cfReal b - β) -
                (inhomOstrowskiShift b β (k + 1) : ℝ)
            = (((inhomOstrowskiConv b β k : ℝ) * cfReal b - β) -
                  (inhomOstrowskiShift b β k : ℝ)) +
                (inhomOstrowskiDigit b β k : ℝ) *
                  ((cfDen b k : ℝ) * cfReal b - (cfNum b k : ℝ)) := by
                rw [hconv_succ, hshift_succ]; ring
          _ = (-1 : ℝ) ^ (k + 1) * inhomOstrowskiRem b β k +
                (inhomOstrowskiDigit b β k : ℝ) * ((-1 : ℝ) ^ k * cfAbsErr b k) := by
                rw [ih, herr]
          _ = (-1 : ℝ) ^ (k + 1 + 1) * inhomOstrowskiRem b β (k + 1) := by
                rw [hstep_rem, pow_succ (-1 : ℝ) (k + 1), pow_succ (-1 : ℝ) k]; ring
  refine ⟨hd0, hdm, hmark, htel, fun N hN => ?_⟩
  rcases N with _ | k
  · omega
  · simp only [Nat.add_sub_cancel]
    have hinv := (inhomOstrowski_inv_all hb β (k + 1)).1
    have hrec := (cfAbsErr_rec_and_base_io b).1 k
    have hcap_le : (inhomCap b β (k + 1) : ℝ) ≤ (b (k + 1) : ℝ) := by
      dsimp [inhomCap]
      split_ifs <;> exact_mod_cast (by omega : _ ≤ b (k + 1))
    have hθ_pos : 0 ≤ cfAbsErr b (k + 1) := le_of_lt (cfAbsErr_bounds_io hb (k + 1)).2.1
    have hhi_bound :
        (inhomCap b β (k + 1) : ℝ) * cfAbsErr b (k + 1) + cfAbsErr b (k + 2) ≤ cfAbsErr b k := by
      rw [hrec]
      exact add_le_add (mul_le_mul_of_nonneg_right hcap_le hθ_pos) le_rfl
    have hθ_lt : cfAbsErr b (k + 1) < cfAbsErr b k := (cfAbsErr_sub_succ_ge hb k).1
    have habs : |inhomOstrowskiRem b β (k + 1)| ≤ cfAbsErr b k := by
      rw [abs_le]
      by_cases hp : (k + 1) % 2 = 0
      · simp only [hp, ↓reduceIte] at hinv
        exact ⟨by linarith, by linarith⟩
      · simp only [hp, ↓reduceIte] at hinv
        exact ⟨by linarith, by linarith⟩
    have hlt_inv : cfAbsErr b k < 1 / (cfDen b (k + 1) : ℝ) := (cfAbsErr_bounds_io hb k).2.2.2
    exact ⟨habs, hlt_inv⟩

/-- Markov-admissible Ostrowski digit prefix `(w 0, …, w W)` with respect to `b : ℕ → ℕ`. -/
def IsOstrowskiAdmissiblePrefix (b : ℕ → ℕ) (W : ℕ) (w : ℕ → ℕ) : Prop :=
  w 0 < b 0 ∧
    (∀ m, 1 ≤ m → m ≤ W → w m ≤ b m) ∧
    (∀ m < W, w (m + 1) = b (m + 1) → w m = 0)

private lemma ostrowskiDigitsAux_gt_zero_io (b : ℕ → ℕ) :
    ∀ (k q m : ℕ), k < m → ostrowskiDigitsAux b k q m = 0
  | 0, _, m, hlt => by
      dsimp [ostrowskiDigitsAux]; split_ifs <;> omega
  | k + 1, q, m, hlt => by
      dsimp [ostrowskiDigitsAux]
      split_ifs with h1
      · omega
      · exact ostrowskiDigitsAux_gt_zero_io b k (q % cfDen b (k + 1)) m (by omega)

private lemma ostrowskiDigitsAux_eq_of_lt_io {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ {k k' q : ℕ}, q < cfDen b (k + 1) → k ≤ k' →
      ostrowskiDigitsAux b k' q = ostrowskiDigitsAux b k q := by
  intro k k'
  induction k' with
  | zero =>
      intro q _ hle
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | succ j ih =>
      intro q hq hle
      by_cases hkj : k = j + 1
      · subst hkj; rfl
      · have hkj_le : k ≤ j := by omega
        have hq_j : q < cfDen b (j + 1) := lt_of_lt_of_le hq (cfDen_mono_io hb (by omega))
        funext m
        dsimp [ostrowskiDigitsAux]
        split_ifs with hm
        · subst hm
          rw [Nat.div_eq_of_lt hq_j]
          exact (ostrowskiDigitsAux_gt_zero_io b k q (j + 1) (by omega)).symm
        · rw [Nat.mod_eq_of_lt hq_j]
          exact congrFun (ih hq hkj_le) m

private lemma ostrowskiDigit_eq_aux_io {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {k q : ℕ} (hq : q < cfDen b (k + 1)) :
    ostrowskiDigit b q = ostrowskiDigitsAux b k q := by
  by_cases hle : k ≤ q + 1
  · exact ostrowskiDigitsAux_eq_of_lt_io hb hq hle
  · have hq_lt : q < cfDen b (q + 2) :=
      lt_of_lt_of_le (by omega) (cfDen_ge_add_two_io hb q)
    exact (ostrowskiDigitsAux_eq_of_lt_io hb hq_lt (by omega)).symm

private lemma ostrowskiDigit_zero_above_io {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {k q m : ℕ} (hq : q < cfDen b (k + 1)) (hm : k < m) :
    ostrowskiDigit b q m = 0 := by
  rw [congrFun (ostrowskiDigit_eq_aux_io hb (k := k) hq) m]
  exact ostrowskiDigitsAux_gt_zero_io b k q m hm

private lemma ostrowskiDigit_top_and_low_io {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {K q : ℕ} (hq : q < cfDen b (K + 2)) :
    ostrowskiDigit b q (K + 1) = q / cfDen b (K + 1) ∧
      ∀ m < K + 1, ostrowskiDigit b q m = ostrowskiDigit b (q % cfDen b (K + 1)) m := by
  have hQ_pos : 0 < cfDen b (K + 1) := lt_of_lt_of_le zero_lt_one (cfDen_pos hb (K + 1)).1
  have hr_lt : q % cfDen b (K + 1) < cfDen b (K + 1) := Nat.mod_lt q hQ_pos
  refine ⟨?_, fun m hm => ?_⟩
  · rw [congrFun (ostrowskiDigit_eq_aux_io hb (k := K + 1) hq) (K + 1)]
    dsimp [ostrowskiDigitsAux]; simp
  · rw [congrFun (ostrowskiDigit_eq_aux_io hb (k := K + 1) hq) m,
      congrFun (ostrowskiDigit_eq_aux_io hb (k := K) hr_lt) m]
    dsimp [ostrowskiDigitsAux]
    split_ifs with h1
    · omega
    · rfl

private lemma ostrowskiDigit_of_admissible_sum {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ (W : ℕ) {w : ℕ → ℕ}, IsOstrowskiAdmissiblePrefix b W w →
      let q := ∑ m ∈ Finset.range (W + 1), w m * cfDen b m
      q < cfDen b (W + 1) ∧
        (∀ m ≤ W, ostrowskiDigit b q m = w m) ∧
        (∀ m, W < m → ostrowskiDigit b q m = 0) := by
  intro W
  induction W using Nat.strong_induction_on with
  | h W ih =>
      intro w hw
      dsimp only
      rcases W with _ | K
      · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
        have hQ0 : cfDen b 0 = 1 := rfl
        have hQ1 : cfDen b 1 = b 0 := rfl
        rw [hQ0, mul_one]
        have hlt : w 0 < cfDen b 1 := by rw [hQ1]; exact hw.1
        refine ⟨hlt, fun m hm => ?_, fun m hm => ostrowskiDigit_zero_above_io hb hlt hm⟩
        have hm0 : m = 0 := by omega
        subst hm0
        rw [congrFun (ostrowskiDigit_eq_aux_io hb (k := 0) hlt) 0]
        rfl
      · have hw_prev : IsOstrowskiAdmissiblePrefix b K w :=
          ⟨hw.1, fun m hm1 hmK => hw.2.1 m hm1 (by omega),
            fun m hmK => hw.2.2 m (by omega)⟩
        obtain ⟨hq0_lt, hq0_dig, _⟩ := ih K (by omega) hw_prev
        let q₀ := ∑ m ∈ Finset.range (K + 1), w m * cfDen b m
        let Q := cfDen b (K + 1)
        have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (cfDen_pos hb (K + 1)).1
        have hq_eq : ∑ m ∈ Finset.range (K + 1 + 1), w m * cfDen b m = q₀ + w (K + 1) * Q := by
          rw [Finset.sum_range_succ]
        have hrec : cfDen b (K + 2) = b (K + 1) * Q + cfDen b K := rfl
        have hw_cap : w (K + 1) ≤ b (K + 1) := hw.2.1 (K + 1) (by omega) le_rfl
        have hlt : q₀ + w (K + 1) * Q < cfDen b (K + 2) := by
          by_cases hfull : w (K + 1) = b (K + 1)
          · have hwK0 : w K = 0 := hw.2.2 K (by omega) hfull
            have hq0_lt_K : q₀ < cfDen b K := by
              rcases K with _ | J
              · dsimp [q₀]
                simp only [Finset.sum_singleton, hwK0, zero_mul]
                exact lt_of_lt_of_le zero_lt_one (cfDen_pos hb 0).1
              · have hw_J : IsOstrowskiAdmissiblePrefix b J w :=
                  ⟨hw.1, fun m hm1 hmJ => hw.2.1 m hm1 (by omega),
                    fun m hmJ => hw.2.2 m (by omega)⟩
                have hJ_lt := (ih J (by omega) hw_J).1
                dsimp [q₀]
                rw [Finset.sum_range_succ, hwK0, zero_mul, add_zero]
                exact hJ_lt
            rw [hfull, hrec]; omega
          · have hle1 : w (K + 1) + 1 ≤ b (K + 1) := by omega
            have hmul : (w (K + 1) + 1) * Q ≤ b (K + 1) * Q := Nat.mul_le_mul_right Q hle1
            have hQK_pos : 1 ≤ cfDen b K := (cfDen_pos hb K).1
            rw [hrec]
            calc q₀ + w (K + 1) * Q < Q + w (K + 1) * Q := Nat.add_lt_add_right hq0_lt _
              _ = (w (K + 1) + 1) * Q := by ring
              _ ≤ b (K + 1) * Q := hmul
              _ < b (K + 1) * Q + cfDen b K := by omega
        rw [hq_eq]
        obtain ⟨htop, hlow⟩ := ostrowskiDigit_top_and_low_io hb (K := K) hlt
        have hdiv : (q₀ + w (K + 1) * Q) / Q = w (K + 1) := by
          rw [Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt hq0_lt, zero_add]
        have hmod : (q₀ + w (K + 1) * Q) % Q = q₀ := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq0_lt]
        refine ⟨hlt, fun m hm => ?_, fun m hm => ostrowskiDigit_zero_above_io hb hlt hm⟩
        by_cases hm_top : m = K + 1
        · subst hm_top; rw [htop, hdiv]
        · rw [hlow m (by omega), hmod]
          exact hq0_dig m (by omega)

/-- Every truncated inhomogeneous Ostrowski denominator `q_N(β) = inhomOstrowskiConv b β N` lies
strictly below `Q_N` and recovers `inhomOstrowskiDigit b β m` as its finite `ostrowskiDigit`s for
all `m < N` (vanishing for `m ≥ N`). -/
theorem inhomOstrowskiConv_ostrowskiDigit_eq {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (β : ℝ) (N : ℕ) :
    inhomOstrowskiConv b β N < cfDen b N ∧
      (∀ m < N, ostrowskiDigit b (inhomOstrowskiConv b β N) m = inhomOstrowskiDigit b β m) ∧
      (∀ m, N ≤ m → ostrowskiDigit b (inhomOstrowskiConv b β N) m = 0) := by
  rcases N with _ | W
  · dsimp [inhomOstrowskiConv]
    have hlt : 0 < cfDen b 0 := by dsimp [cfDen]; omega
    refine ⟨hlt, fun _ hm => by omega, fun m _ => ?_⟩
    have h01 : 0 < cfDen b 1 := lt_of_lt_of_le zero_lt_one (cfDen_pos hb 1).1
    rw [congrFun (ostrowskiDigit_eq_aux_io hb (k := 0) h01) m]
    dsimp [ostrowskiDigitsAux]; split_ifs <;> rfl
  · obtain ⟨hd0, hdm, hmark, _, _⟩ := inhomOstrowskiDigit_spec hb β
    have hadm : IsOstrowskiAdmissiblePrefix b W (inhomOstrowskiDigit b β) :=
      ⟨hd0, fun m hm1 _ => hdm m hm1, fun m _ => hmark m⟩
    obtain ⟨hlt, hdig_le, hdig_gt⟩ := ostrowskiDigit_of_admissible_sum hb W hadm
    exact ⟨hlt, fun m hm => hdig_le m (by omega), fun m hm => hdig_gt m (by omega)⟩

/-- **Inhomogeneous Ostrowski Zero-Run Collapse Bound**:
if `inhomOstrowskiDigit b β` vanishes across a consecutive run `N ≤ m < N + L` with `1 ≤ N + L`,
then `|z_N(β)| = |z_{N+L}(β)|`, `‖q_N(β) θ - β‖ ≤ θ_{N+L-1} < 1 / Q_{N+L}`, and
`(q_N(β) : ℝ) · ‖q_N(β) θ - β‖ < Q_N / Q_{N+L}`. -/
theorem inhomOstrowski_approx_of_zero_run {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (β : ℝ)
    {N L : ℕ} (hNL : 1 ≤ N + L)
    (hzero : ∀ m, N ≤ m → m < N + L → inhomOstrowskiDigit b β m = 0) :
    |inhomOstrowskiRem b β N| = |inhomOstrowskiRem b β (N + L)| ∧
      nearestIntDist ((inhomOstrowskiConv b β N : ℝ) * cfReal b - β) ≤ cfAbsErr b (N + L - 1) ∧
      cfAbsErr b (N + L - 1) < 1 / (cfDen b (N + L) : ℝ) ∧
      (inhomOstrowskiConv b β N : ℝ) *
          nearestIntDist ((inhomOstrowskiConv b β N : ℝ) * cfReal b - β) <
        (cfDen b N : ℝ) / (cfDen b (N + L) : ℝ) := by
  have habs_eq :
      ∀ k : ℕ, (∀ m, N ≤ m → m < N + k → inhomOstrowskiDigit b β m = 0) →
        |inhomOstrowskiRem b β N| = |inhomOstrowskiRem b β (N + k)| := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ j ih =>
        intro hz
        have heq_j := ih (fun m h1 h2 => hz m h1 (by omega))
        have hd0 : inhomOstrowskiDigit b β (N + j) = 0 := hz (N + j) (by omega) (by omega)
        have hrem : inhomOstrowskiRem b β (N + j + 1) = -inhomOstrowskiRem b β (N + j) := by
          change (inhomOstrowskiDigit b β (N + j) : ℝ) * cfAbsErr b (N + j) -
            inhomOstrowskiRem b β (N + j) = -inhomOstrowskiRem b β (N + j)
          rw [hd0]; simp
        rw [show N + (j + 1) = N + j + 1 by omega, hrem, abs_neg]
        exact heq_j
  have h1 := habs_eq L hzero
  obtain ⟨_, _, _, htel, hrem_bd⟩ := inhomOstrowskiDigit_spec hb β
  obtain ⟨hNL_le, hNL_lt⟩ := hrem_bd (N + L) hNL
  have hnd_le :
      nearestIntDist ((inhomOstrowskiConv b β N : ℝ) * cfReal b - β) ≤ cfAbsErr b (N + L - 1) := by
    have hsub := nearestIntDist_le_abs_sub_int
      ((inhomOstrowskiConv b β N : ℝ) * cfReal b - β) (inhomOstrowskiShift b β N)
    rw [htel N, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, h1] at hsub
    exact le_trans hsub hNL_le
  have hq_lt : (inhomOstrowskiConv b β N : ℝ) < (cfDen b N : ℝ) := by
    exact_mod_cast (inhomOstrowskiConv_ostrowskiDigit_eq hb β N).1
  have hQN_pos : (0 : ℝ) < (cfDen b N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb N).1
  have hQNL_pos : (0 : ℝ) < (cfDen b (N + L) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (N + L)).1
  have hnd_lt_inv :
      nearestIntDist ((inhomOstrowskiConv b β N : ℝ) * cfReal b - β) <
        1 / (cfDen b (N + L) : ℝ) := lt_of_le_of_lt hnd_le hNL_lt
  have hprod_lt :
      (inhomOstrowskiConv b β N : ℝ) *
          nearestIntDist ((inhomOstrowskiConv b β N : ℝ) * cfReal b - β) <
        (cfDen b N : ℝ) / (cfDen b (N + L) : ℝ) := by
    calc (inhomOstrowskiConv b β N : ℝ) *
            nearestIntDist ((inhomOstrowskiConv b β N : ℝ) * cfReal b - β)
        ≤ (inhomOstrowskiConv b β N : ℝ) * cfAbsErr b (N + L - 1) :=
          mul_le_mul_of_nonneg_left hnd_le (Nat.cast_nonneg _)
      _ < (cfDen b N : ℝ) * (1 / (cfDen b (N + L) : ℝ)) :=
          mul_lt_mul'' hq_lt hNL_lt (Nat.cast_nonneg _)
            (le_of_lt (cfAbsErr_bounds_io hb (N + L - 1)).2.1)
      _ = (cfDen b N : ℝ) / (cfDen b (N + L) : ℝ) := mul_one_div _ _
  exact ⟨h1, hnd_le, hNL_lt, hprod_lt⟩

/-! ## Section 2: Zero-Carryover Cylinder Interior Stability & Deterministic Zero-Run Forcing -/

private noncomputable def finiteOstrowskiTail (b : ℕ → ℕ) (w : ℕ → ℕ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | m, r + 1 => (w m : ℝ) * cfAbsErr b m - finiteOstrowskiTail b w (m + 1) r

private lemma finiteOstrowskiTail_signed_sum {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (w : ℕ → ℕ) :
    ∀ (r s : ℕ),
      (-1 : ℝ) ^ s * finiteOstrowskiTail b w s r =
        ∑ j ∈ Finset.range r,
          (w (s + j) : ℝ) * ((cfDen b (s + j) : ℝ) * cfReal b - (cfNum b (s + j) : ℝ))
  | 0, _ => by simp [finiteOstrowskiTail]
  | r + 1, s => by
      have ih := finiteOstrowskiTail_signed_sum hb w r (s + 1)
      have herr : (cfDen b s : ℝ) * cfReal b - (cfNum b s : ℝ) =
          (-1 : ℝ) ^ s * cfAbsErr b s := (cfAbsErr_bounds_io hb s).1
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hrew :
          ∑ k ∈ Finset.range r,
              (w (s + (k + 1)) : ℝ) *
                ((cfDen b (s + (k + 1)) : ℝ) * cfReal b - (cfNum b (s + (k + 1)) : ℝ)) =
            ∑ k ∈ Finset.range r,
              (w (s + 1 + k) : ℝ) *
                ((cfDen b (s + 1 + k) : ℝ) * cfReal b - (cfNum b (s + 1 + k) : ℝ)) :=
        Finset.sum_congr rfl (fun k _ => by rw [show s + (k + 1) = s + 1 + k by omega])
      rw [hrew, ← ih, herr]
      dsimp [finiteOstrowskiTail]
      rw [pow_succ (-1 : ℝ) s]
      ring

private lemma finiteOstrowskiTail_margin {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (w : ℕ → ℕ) :
    ∀ (r s : ℕ), 1 ≤ s →
      (∀ j < r, w (s + j) ≤ b (s + j)) →
      (∀ j, j + 1 < r → w (s + j + 1) = b (s + j + 1) → w (s + j) = 0) →
      let η := cfAbsErr b (s + r + 1)
      let x := finiteOstrowskiTail b w s r
      (-cfAbsErr b s + η ≤ x) ∧
        (x ≤ cfAbsErr b (s - 1) - η) ∧
        ((r = 0 ∨ w s < b s) → x ≤ cfAbsErr b (s - 1) - cfAbsErr b s - η)
  | 0, s, hs, _, _ => by
      rcases s with _ | k
      · omega
      · dsimp only [finiteOstrowskiTail]
        simp only [Nat.add_zero, Nat.add_sub_cancel]
        have h1 := (cfAbsErr_sub_succ_ge hb (k + 1)).1
        have h0 := (cfAbsErr_sub_succ_ge hb k).1
        have hgap := (cfAbsErr_sub_succ_ge hb k).2
        exact ⟨by linarith, by linarith, fun _ => by linarith⟩
  | r + 1, s, hs, hcap, hmark => by
      rcases s with _ | k
      · omega
      · simp only [Nat.add_sub_cancel]
        have hcap' : ∀ j < r, w (k + 1 + 1 + j) ≤ b (k + 1 + 1 + j) := fun j hj => by
          simpa [show k + 1 + 1 + j = k + 1 + (j + 1) by omega] using hcap (j + 1) (by omega)
        have hmark' : ∀ j, j + 1 < r →
            w (k + 1 + 1 + j + 1) = b (k + 1 + 1 + j + 1) → w (k + 1 + 1 + j) = 0 :=
          fun j hj heq => by
            have heq' : w (k + 1 + (j + 1) + 1) = b (k + 1 + (j + 1) + 1) := by
              simpa [show k + 1 + (j + 1) + 1 = k + 1 + 1 + j + 1 by omega] using heq
            have h0 := hmark (j + 1) (by omega) heq'
            simpa [show k + 1 + 1 + j = k + 1 + (j + 1) by omega] using h0
        obtain ⟨hlo', hhi', hstrict'⟩ :=
          finiteOstrowskiTail_margin hb w r (k + 1 + 1) (by omega) hcap' hmark'
        have hidx_η : k + 1 + 1 + r + 1 = k + 1 + (r + 1) + 1 := by omega
        rw [hidx_η] at hlo' hhi' hstrict'
        simp only [show k + 1 + 1 - 1 = k + 1 by omega] at hhi' hstrict'
        let η := cfAbsErr b (k + 1 + (r + 1) + 1)
        let x' := finiteOstrowskiTail b w (k + 1 + 1) r
        change (-cfAbsErr b (k + 1) + η ≤ (w (k + 1) : ℝ) * cfAbsErr b (k + 1) - x') ∧
          ((w (k + 1) : ℝ) * cfAbsErr b (k + 1) - x' ≤ cfAbsErr b k - η) ∧
          ((r + 1 = 0 ∨ w (k + 1) < b (k + 1)) →
            (w (k + 1) : ℝ) * cfAbsErr b (k + 1) - x' ≤
              cfAbsErr b k - cfAbsErr b (k + 1) - η)
        have hrec_k := (cfAbsErr_rec_and_base_io b).1 k
        have hgap_k := (cfAbsErr_sub_succ_ge hb k).2
        have hθ1_pos : 0 < cfAbsErr b (k + 1) := (cfAbsErr_bounds_io hb (k + 1)).2.1
        have hθ2_pos : 0 < cfAbsErr b (k + 2) := (cfAbsErr_bounds_io hb (k + 2)).2.1
        by_cases hw0 : w (k + 1) = 0
        · rw [hw0, Nat.cast_zero, zero_mul, zero_sub]
          refine ⟨by linarith, by linarith, fun _ => by linarith⟩
        · have hw_ge1 : (1 : ℝ) ≤ (w (k + 1) : ℝ) := by exact_mod_cast (show 1 ≤ w (k + 1) by omega)
          have hw_le_b : (w (k + 1) : ℝ) ≤ (b (k + 1) : ℝ) := by
            exact_mod_cast hcap 0 (by omega)
          have hsub_cond : r = 0 ∨ w (k + 1 + 1) < b (k + 1 + 1) := by
            by_cases hr0 : r = 0
            · exact Or.inl hr0
            · right
              have hle_next : w (k + 1 + 1) ≤ b (k + 1 + 1) := by
                simpa using hcap 1 (by omega)
              have hne_next : w (k + 1 + 1) ≠ b (k + 1 + 1) := by
                intro heq
                have h0 := hmark 0 (by omega) (by simpa using heq)
                simp only [Nat.add_zero] at h0
                exact hw0 h0
              omega
          have hx'_hi := hstrict' hsub_cond
          have hmul_ge : cfAbsErr b (k + 1) ≤ (w (k + 1) : ℝ) * cfAbsErr b (k + 1) :=
            le_mul_of_one_le_left (le_of_lt hθ1_pos) hw_ge1
          have hmul_le : (w (k + 1) : ℝ) * cfAbsErr b (k + 1) ≤
              (b (k + 1) : ℝ) * cfAbsErr b (k + 1) :=
            mul_le_mul_of_nonneg_right hw_le_b (le_of_lt hθ1_pos)
          refine ⟨by linarith, by linarith, fun hlt_or => ?_⟩
          have hw_lt : w (k + 1) < b (k + 1) := hlt_or.resolve_left (by omega)
          have hw_le_sub : (w (k + 1) : ℝ) ≤ (b (k + 1) : ℝ) - 1 := by
            have : w (k + 1) + 1 ≤ b (k + 1) := by omega
            have hr : (w (k + 1) : ℝ) + 1 ≤ (b (k + 1) : ℝ) := by exact_mod_cast this
            linarith
          have hmul_sub :
              (w (k + 1) : ℝ) * cfAbsErr b (k + 1) ≤
                ((b (k + 1) : ℝ) - 1) * cfAbsErr b (k + 1) :=
            mul_le_mul_of_nonneg_right hw_le_sub (le_of_lt hθ1_pos)
          linarith

private lemma inhomOstrowskiDigitAt_match_of_margin {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (m d : ℕ) {x z η : ℝ}
    (hdist : |x - z| < η)
    (hx_zero : d = 0 → -cfAbsErr b m + η ≤ x ∧ x ≤ cfAbsErr b (m + 1) - η)
    (hx_pos : 1 ≤ d →
      ((d : ℝ) - 1) * cfAbsErr b m + cfAbsErr b (m + 1) + η ≤ x ∧
        x ≤ (d : ℝ) * cfAbsErr b m + cfAbsErr b (m + 1) - η) :
    inhomOstrowskiDigitAt b m z = d ∧
      |((d : ℝ) * cfAbsErr b m - x) - ((inhomOstrowskiDigitAt b m z : ℝ) * cfAbsErr b m - z)| =
        |x - z| := by
  have hdiff : |(x - z)| < η := hdist
  rw [abs_sub_lt_iff] at hdiff
  have hθm_pos : 0 < cfAbsErr b m := (cfAbsErr_bounds_io hb m).2.1
  suffices hdig : inhomOstrowskiDigitAt b m z = d by
    refine ⟨hdig, ?_⟩
    rw [hdig]
    have hid : ((d : ℝ) * cfAbsErr b m - x) - ((d : ℝ) * cfAbsErr b m - z) = -(x - z) := by ring
    rw [hid, abs_neg]
  rcases eq_zero_or_pos d with rfl | hd_pos
  · obtain ⟨hlo, hhi⟩ := hx_zero rfl
    have hz_lt : z < cfAbsErr b (m + 1) := by linarith
    dsimp [inhomOstrowskiDigitAt]
    by_cases hm : m % 2 = 0
    · simp only [hm, hz_lt, ↓reduceIte]
    · simp only [hm, le_of_lt hz_lt, ↓reduceIte]
  · obtain ⟨hlo, hhi⟩ := hx_pos hd_pos
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hmul_nonneg : 0 ≤ ((d : ℝ) - 1) * cfAbsErr b m :=
      mul_nonneg (by linarith) (le_of_lt hθm_pos)
    have hz_gt : cfAbsErr b (m + 1) < z := by linarith
    have hz_lo : ((d : ℝ) - 1) * cfAbsErr b m + cfAbsErr b (m + 1) < z := by linarith
    have hz_hi : z < (d : ℝ) * cfAbsErr b m + cfAbsErr b (m + 1) := by linarith
    let t : ℝ := (z - cfAbsErr b (m + 1)) / cfAbsErr b m
    have ht_lo : ((d - 1 : ℕ) : ℝ) < t := by
      rw [Nat.cast_sub hd_pos, Nat.cast_one]
      dsimp [t]
      rw [lt_div_iff₀ hθm_pos]
      linarith
    have ht_hi : t < (d : ℝ) := by
      dsimp [t]
      rw [div_lt_iff₀ hθm_pos]
      linarith
    have ht_pos : 0 < t := div_pos (by linarith) hθm_pos
    by_cases hm : m % 2 = 0
    · have hnot_lt : ¬ z < cfAbsErr b (m + 1) := not_lt.mpr (le_of_lt hz_gt)
      dsimp [inhomOstrowskiDigitAt]
      simp only [hm, hnot_lt, ↓reduceIte]
      have hfl_ge : d - 1 ≤ Nat.floor t := Nat.le_floor (le_of_lt ht_lo)
      have hfl_lt : Nat.floor t < d := (Nat.floor_lt (le_of_lt ht_pos)).mpr ht_hi
      dsimp [t] at hfl_ge hfl_lt
      omega
    · have hnot_le : ¬ z ≤ cfAbsErr b (m + 1) := not_le.mpr hz_gt
      dsimp [inhomOstrowskiDigitAt]
      simp only [hm, hnot_le, ↓reduceIte]
      have hc_le : Nat.ceil t ≤ d := Nat.ceil_le.mpr (le_of_lt ht_hi)
      have hc_gt : d - 1 < Nat.ceil t := by
        by_contra hle; push Not at hle
        have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
        have h2 : (Nat.ceil t : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hle
        linarith
      dsimp [t] at hc_le hc_gt
      omega

/-- **Zero-Carryover Cylinder Stability & Deterministic Zero-Run Forcing**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero `Bad(ℝ)` hypothesis),
every target `β ∈ ℝ`, every scale `K : ℕ`, every integer `q < Q_{K+1}`, and every run length
`L ≥ 1`, if `‖q · cfReal b - β‖ < cfAbsErr b (K + L + 1)` (in particular if
`‖q · cfReal b - β‖ ≤ 1 / Q_{K+L+3}`), then:
1. `∀ m ≤ K, inhomOstrowskiDigit b β m = ostrowskiDigit b q m`, and
2. `∀ m, K < m → m ≤ K + L → inhomOstrowskiDigit b β m = 0`. -/
theorem inhomOstrowskiDigit_match_and_zero_run_of_approx {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) {K q L : ℕ} (hq : q < cfDen b (K + 1)) (hL : 1 ≤ L)
    (happ : nearestIntDist ((q : ℝ) * cfReal b - β) < cfAbsErr b (K + L + 1)) :
    (∀ m ≤ K, inhomOstrowskiDigit b β m = ostrowskiDigit b q m) ∧
      (∀ m, K < m → m ≤ K + L → inhomOstrowskiDigit b β m = 0) := by
  let w : ℕ → ℕ := ostrowskiDigit b q
  obtain ⟨hsup0, hsum_q0, hw0_0, hw_cap0, hw_mark0⟩ := ostrowskiDigit_spec hb q
  have hsup : ∀ m, q + 1 < m → w m = 0 := hsup0
  have hsum_q : ∑ m ∈ Finset.range (q + 2), w m * cfDen b m = q := hsum_q0
  have hw0 : w 0 < b 0 := hw0_0
  have hw_cap : ∀ m, 1 ≤ m → w m ≤ b m := hw_cap0
  have hw_mark : ∀ m, w (m + 1) = b (m + 1) → w m = 0 := hw_mark0
  have hw_above : ∀ m, K < m → w m = 0 := fun m hm => ostrowskiDigit_zero_above_io hb hq hm
  have hq_eq_K : ∑ m ∈ Finset.range (K + 1), w m * cfDen b m = q := by
    by_cases hle : K + 1 ≤ q + 2
    · rw [show q + 2 = (K + 1) + (q + 2 - (K + 1)) by omega, Finset.sum_range_add] at hsum_q
      have h0 : ∑ x ∈ Finset.range (q + 2 - (K + 1)),
          w (K + 1 + x) * cfDen b (K + 1 + x) = 0 :=
        Finset.sum_eq_zero (fun x _ => by rw [hw_above _ (by omega), zero_mul])
      rw [h0, add_zero] at hsum_q
      exact hsum_q
    · rw [show K + 1 = (q + 2) + (K + 1 - (q + 2)) by omega, Finset.sum_range_add]
      have h0 : ∑ x ∈ Finset.range (K + 1 - (q + 2)),
          w (q + 2 + x) * cfDen b (q + 2 + x) = 0 :=
        Finset.sum_eq_zero (fun x _ => by rw [hsup _ (by omega), zero_mul])
      rw [hsum_q, h0, add_zero]
  let P_q : ℤ := ∑ m ∈ Finset.range (K + 1), (w m : ℤ) * (cfNum b m : ℤ)
  let x₀ := finiteOstrowskiTail b w 0 (K + 1)
  have hx₀_eq : x₀ = (q : ℝ) * cfReal b - (P_q : ℝ) := by
    have hsig := finiteOstrowskiTail_signed_sum hb w (K + 1) 0
    simp only [pow_zero, one_mul, zero_add] at hsig
    dsimp [x₀, P_q]
    rw [hsig, ← hq_eq_K]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  let η := cfAbsErr b (K + 2)
  have hθ_anti : cfAbsErr b (K + L + 1) ≤ η :=
    cfAbsErr_antitone_io hb (show K + 2 ≤ K + L + 1 by omega)
  have hstep_margin :
      ∀ m ≤ K,
        let xm := finiteOstrowskiTail b w m (K + 1 - m)
        (w m = 0 → -cfAbsErr b m + η ≤ xm ∧ xm ≤ cfAbsErr b (m + 1) - η) ∧
          (1 ≤ w m →
            ((w m : ℝ) - 1) * cfAbsErr b m + cfAbsErr b (m + 1) + η ≤ xm ∧
              xm ≤ (w m : ℝ) * cfAbsErr b m + cfAbsErr b (m + 1) - η) := by
    intro m hmK
    have hr_succ : K + 1 - m = (K - m) + 1 := by omega
    let x_next := finiteOstrowskiTail b w (m + 1) (K - m)
    have hxm_eq : finiteOstrowskiTail b w m (K + 1 - m) =
        (w m : ℝ) * cfAbsErr b m - x_next := by
      rw [hr_succ]; rfl
    have hcap_sub : ∀ j < K - m, w (m + 1 + j) ≤ b (m + 1 + j) :=
      fun j _ => hw_cap (m + 1 + j) (by omega)
    have hmark_sub : ∀ j, j + 1 < K - m →
        w (m + 1 + j + 1) = b (m + 1 + j + 1) → w (m + 1 + j) = 0 :=
      fun j _ heq => hw_mark (m + 1 + j) heq
    obtain ⟨hlo_n, hhi_n, hstr_n⟩ :=
      finiteOstrowskiTail_margin hb w (K - m) (m + 1) (by omega) hcap_sub hmark_sub
    have hidx_η : m + 1 + (K - m) + 1 = K + 2 := by omega
    rw [hidx_η] at hlo_n hhi_n hstr_n
    simp only [Nat.add_sub_cancel] at hhi_n hstr_n
    change (w m = 0 →
        -cfAbsErr b m + η ≤ finiteOstrowskiTail b w m (K + 1 - m) ∧
          finiteOstrowskiTail b w m (K + 1 - m) ≤ cfAbsErr b (m + 1) - η) ∧
      (1 ≤ w m →
        ((w m : ℝ) - 1) * cfAbsErr b m + cfAbsErr b (m + 1) + η ≤
            finiteOstrowskiTail b w m (K + 1 - m) ∧
          finiteOstrowskiTail b w m (K + 1 - m) ≤
            (w m : ℝ) * cfAbsErr b m + cfAbsErr b (m + 1) - η)
    rw [hxm_eq]
    refine ⟨fun hw_z => ?_, fun hw_p => ?_⟩
    · rw [hw_z, Nat.cast_zero, zero_mul, zero_sub]
      exact ⟨by linarith, by linarith⟩
    · have hcond : K - m = 0 ∨ w (m + 1) < b (m + 1) := by
        by_cases hKm : K - m = 0
        · exact Or.inl hKm
        · right
          have hle1 : w (m + 1) ≤ b (m + 1) := hw_cap (m + 1) (by omega)
          have hne1 : w (m + 1) ≠ b (m + 1) := fun heq => by
            have := hw_mark m heq; omega
          omega
      have hx_next_hi := hstr_n hcond
      exact ⟨by linarith, by linarith⟩
  -- Deduce `x₀ ∈ [-θ₀ + η, 1 - θ₀ - η]`, ruling out modulo-1 wraparound against `z₀(β)`.
  have hx₀_box : -cfAbsErr b 0 + η ≤ x₀ ∧ x₀ ≤ 1 - cfAbsErr b 0 - η := by
    obtain ⟨hz0_c, hp0_c⟩ := hstep_margin 0 (Nat.zero_le K)
    simp only [Nat.sub_zero] at hz0_c hp0_c
    have hbase := (cfAbsErr_rec_and_base_io b).2.2
    have hθ0_pos : 0 < cfAbsErr b 0 := (cfAbsErr_bounds_io hb 0).2.1
    have hθ1_pos : 0 < cfAbsErr b 1 := (cfAbsErr_bounds_io hb 1).2.1
    rcases eq_zero_or_pos (w 0) with hw0_z | hw0_p
    · obtain ⟨h1, h2⟩ := hz0_c hw0_z
      have hb0 : (1 : ℝ) ≤ (b 0 : ℝ) := by exact_mod_cast hb 0
      have hmul0 : cfAbsErr b 0 ≤ (b 0 : ℝ) * cfAbsErr b 0 :=
        le_mul_of_one_le_left (le_of_lt hθ0_pos) hb0
      exact ⟨h1, by linarith⟩
    · obtain ⟨h1, h2⟩ := hp0_c hw0_p
      have hw0_le : (w 0 : ℝ) ≤ (b 0 : ℝ) - 1 := by
        have : w 0 + 1 ≤ b 0 := hw0
        have hr : (w 0 : ℝ) + 1 ≤ (b 0 : ℝ) := by exact_mod_cast this
        linarith
      have hw0_ge1 : (1 : ℝ) ≤ (w 0 : ℝ) := by exact_mod_cast hw0_p
      have hmul_lo : 0 ≤ ((w 0 : ℝ) - 1) * cfAbsErr b 0 :=
        mul_nonneg (by linarith) (le_of_lt hθ0_pos)
      have hmul_hi : (w 0 : ℝ) * cfAbsErr b 0 ≤ ((b 0 : ℝ) - 1) * cfAbsErr b 0 :=
        mul_le_mul_of_nonneg_right hw0_le (le_of_lt hθ0_pos)
      exact ⟨by linarith, by linarith⟩
  let z₀ := inhomOstrowskiRem b β 0
  have hz₀_box : -cfAbsErr b 0 ≤ z₀ ∧ z₀ < 1 - cfAbsErr b 0 := by
    dsimp [z₀, inhomOstrowskiRem]
    exact ⟨by linarith [Int.fract_nonneg (β + cfAbsErr b 0)],
      by linarith [Int.fract_lt_one (β + cfAbsErr b 0)]⟩
  have hz₀_mod : β - z₀ = (Int.floor (β + cfAbsErr b 0) : ℝ) := by
    dsimp [z₀, inhomOstrowskiRem]
    have hfr := Int.self_sub_floor (β + cfAbsErr b 0)
    linarith
  let N_int : ℤ := round ((q : ℝ) * cfReal b - β)
  have hnd_eq : nearestIntDist ((q : ℝ) * cfReal b - β) =
      |((q : ℝ) * cfReal b - β) - (N_int : ℝ)| := rfl
  let M_int : ℤ := N_int + Int.floor (β + cfAbsErr b 0) - P_q
  have hdiff_M : (x₀ - z₀) - (M_int : ℝ) = ((q : ℝ) * cfReal b - β) - (N_int : ℝ) := by
    dsimp [M_int]
    push_cast
    linarith [hx₀_eq, hz₀_mod]
  have hM_zero : M_int = 0 := by
    by_contra hM_ne
    have hM_ge1 : (1 : ℝ) ≤ |(M_int : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |M_int| by have := abs_pos.mpr hM_ne; omega)
    have hxz_abs : |x₀ - z₀| ≤ 1 - η := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hrev : |(M_int : ℝ)| - |x₀ - z₀| ≤ |(x₀ - z₀) - (M_int : ℝ)| := by
      have htri := abs_add_le ((x₀ - z₀) - (M_int : ℝ)) (-(x₀ - z₀))
      have hid : ((x₀ - z₀) - (M_int : ℝ)) + (-(x₀ - z₀)) = -(M_int : ℝ) := by ring
      rw [hid, abs_neg, abs_neg] at htri
      linarith
    have hlt_η : |(x₀ - z₀) - (M_int : ℝ)| < η := by
      rw [hdiff_M, ← hnd_eq]
      exact lt_of_lt_of_le happ hθ_anti
    linarith
  have hdist0 : |x₀ - z₀| < cfAbsErr b (K + L + 1) := by
    have h1 : |((q : ℝ) * cfReal b - β) - (N_int : ℝ)| < cfAbsErr b (K + L + 1) := by
      rwa [← hnd_eq]
    rw [← hdiff_M, hM_zero, Int.cast_zero, sub_zero] at h1
    exact h1
  -- Forward propagation through `m = 0, …, K`
  have hprop :
      ∀ m ≤ K + 1,
        (∀ j < m, inhomOstrowskiDigit b β j = w j) ∧
          |finiteOstrowskiTail b w m (K + 1 - m) - inhomOstrowskiRem b β m| <
            cfAbsErr b (K + L + 1) := by
    intro m
    induction m with
    | zero =>
        intro _
        exact ⟨fun _ hj => by omega, hdist0⟩
    | succ s ih =>
        intro hs
        obtain ⟨hdig_prev, hdist_s⟩ := ih (by omega)
        obtain ⟨hz_s, hp_s⟩ := hstep_margin s (by omega)
        have hdist_η :
            |finiteOstrowskiTail b w s (K + 1 - s) - inhomOstrowskiRem b β s| < η :=
          lt_of_lt_of_le hdist_s hθ_anti
        obtain ⟨hdig_s, hstep_eq⟩ :=
          inhomOstrowskiDigitAt_match_of_margin hb s (w s) hdist_η hz_s hp_s
        have htail_succ :
            (w s : ℝ) * cfAbsErr b s - finiteOstrowskiTail b w s (K + 1 - s) =
              finiteOstrowskiTail b w (s + 1) (K + 1 - (s + 1)) := by
          have hr : K + 1 - s = (K + 1 - (s + 1)) + 1 := by omega
          conv_lhs => rw [hr]
          dsimp [finiteOstrowskiTail]
          ring
        have hrem_succ :
            (inhomOstrowskiDigitAt b s (inhomOstrowskiRem b β s) : ℝ) * cfAbsErr b s -
                inhomOstrowskiRem b β s =
              inhomOstrowskiRem b β (s + 1) := rfl
        rw [htail_succ, hrem_succ] at hstep_eq
        refine ⟨fun j hj => ?_, ?_⟩
        · by_cases hjs : j = s
          · subst hjs; exact hdig_s
          · exact hdig_prev j (by omega)
        · rwa [hstep_eq]
  obtain ⟨hprefix, hdist_K1⟩ := hprop (K + 1) le_rfl
  simp only [Nat.sub_self, finiteOstrowskiTail, zero_sub, abs_neg] at hdist_K1
  -- Zero run propagation across `m = K + 1, …, K + L`
  have hzero_run :
      ∀ d ≤ L,
        (∀ t < d, inhomOstrowskiDigit b β (K + 1 + t) = 0) ∧
          |inhomOstrowskiRem b β (K + 1 + d)| < cfAbsErr b (K + L + 1) := by
    intro d
    induction d with
    | zero =>
        intro _
        simp only [Nat.add_zero]
        exact ⟨fun _ ht => by omega, hdist_K1⟩
    | succ r ih =>
        intro hr
        obtain ⟨hz_prev, hrem_r⟩ := ih (by omega)
        have hθ_le : cfAbsErr b (K + L + 1) ≤ cfAbsErr b (K + 1 + r + 1) :=
          cfAbsErr_antitone_io hb (by omega)
        have habs_lt : |inhomOstrowskiRem b β (K + 1 + r)| < cfAbsErr b (K + 1 + r + 1) :=
          lt_of_lt_of_le hrem_r hθ_le
        have hz_lt : inhomOstrowskiRem b β (K + 1 + r) < cfAbsErr b (K + 1 + r + 1) :=
          (abs_lt.mp habs_lt).2
        have hd_zero : inhomOstrowskiDigit b β (K + 1 + r) = 0 := by
          dsimp [inhomOstrowskiDigit, inhomOstrowskiDigitAt]
          by_cases hp : (K + 1 + r) % 2 = 0
          · simp only [hp, hz_lt, ↓reduceIte]
          · simp only [hp, le_of_lt hz_lt, ↓reduceIte]
        have hrem_next :
            inhomOstrowskiRem b β (K + 1 + (r + 1)) = -inhomOstrowskiRem b β (K + 1 + r) := by
          rw [show K + 1 + (r + 1) = (K + 1 + r) + 1 by omega]
          change (inhomOstrowskiDigit b β (K + 1 + r) : ℝ) * cfAbsErr b (K + 1 + r) -
            inhomOstrowskiRem b β (K + 1 + r) = -inhomOstrowskiRem b β (K + 1 + r)
          rw [hd_zero]; simp
        refine ⟨fun t ht => ?_, ?_⟩
        · by_cases htr : t = r
          · subst htr; exact hd_zero
          · exact hz_prev t (by omega)
        · rw [hrem_next, abs_neg]; exact hrem_r
  have hzL := (hzero_run L le_rfl).1
  refine ⟨fun m hm => hprefix m (by omega), fun m hm1 hm2 => ?_⟩
  have h := hzL (m - (K + 1)) (by omega)
  rwa [show K + 1 + (m - (K + 1)) = m by omega] at h

/-- **Exact Recovery of Integer Ostrowski Digits via `inhomOstrowskiDigit`**:
for every partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`), every non-negative integer
`q : ℕ`, and every digit index `m : ℕ`,
`inhomOstrowskiDigit b ((q : ℝ) * cfReal b) m = ostrowskiDigit b q m`. -/
theorem inhomOstrowskiDigit_mul_cfReal {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (q m : ℕ) :
    inhomOstrowskiDigit b ((q : ℝ) * cfReal b) m = ostrowskiDigit b q m := by
  let K := max (q + 1) m
  have hq_lt : q < cfDen b (K + 1) := by
    have h1 : q < cfDen b (q + 2) := lt_of_lt_of_le (by omega) (cfDen_ge_add_two_io hb q)
    exact lt_of_lt_of_le h1 (cfDen_mono_io hb (by dsimp [K]; omega))
  have happ :
      nearestIntDist ((q : ℝ) * cfReal b - (q : ℝ) * cfReal b) < cfAbsErr b (K + 1 + 1) := by
    rw [sub_self]
    have h0 : nearestIntDist 0 = 0 := by
      have hle := nearestIntDist_le_abs_sub_int 0 0
      simp only [Int.cast_zero, sub_self, abs_zero] at hle
      exact le_antisymm hle (nearestIntDist_nonneg 0)
    rw [h0]
    exact (cfAbsErr_bounds_io hb (K + 1 + 1)).2.1
  exact (inhomOstrowskiDigit_match_and_zero_run_of_approx hb ((q : ℝ) * cfReal b)
    hq_lt (L := 1) le_rfl happ).1 m (le_max_right (q + 1) m)

/-- **Arbitrary-Height Ostrowski Prefix Forcing Theorem**:
for every `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`), every Markov-admissible prefix `w` of length `W`, every
run length `L ≥ 1`, and **every** integer `q : ℕ` (of arbitrarily huge height), setting
`q_w = ∑_{m ≤ W} w_m Q_m`, if `‖(q : ℝ) * cfReal b - (q_w : ℝ) * cfReal b‖ < cfAbsErr b (W + L + 1)`
(in particular if `≤ 1 / Q_{W+L+3}`), then:
1. `∀ m ≤ W, ostrowskiDigit b q m = w m`, and
2. `∀ m, W < m → m ≤ W + L → ostrowskiDigit b q m = 0`. -/
theorem ostrowskiDigit_prefix_of_approx {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {W L : ℕ} {w : ℕ → ℕ} (hw : IsOstrowskiAdmissiblePrefix b W w) (hL : 1 ≤ L) (q : ℕ)
    (happ : nearestIntDist
        ((q : ℝ) * cfReal b -
          ((∑ m ∈ Finset.range (W + 1), w m * cfDen b m : ℕ) : ℝ) * cfReal b) <
      cfAbsErr b (W + L + 1)) :
    (∀ m ≤ W, ostrowskiDigit b q m = w m) ∧
      (∀ m, W < m → m ≤ W + L → ostrowskiDigit b q m = 0) := by
  let q_w := ∑ m ∈ Finset.range (W + 1), w m * cfDen b m
  obtain ⟨hqw_lt, hqw_dig, _⟩ := ostrowskiDigit_of_admissible_sum hb W hw
  have hsymm :
      nearestIntDist ((q_w : ℝ) * cfReal b - (q : ℝ) * cfReal b) < cfAbsErr b (W + L + 1) := by
    have hid : (q_w : ℝ) * cfReal b - (q : ℝ) * cfReal b =
        -((q : ℝ) * cfReal b - (q_w : ℝ) * cfReal b) := by ring
    rw [hid, nearestIntDist_neg]
    exact happ
  obtain ⟨hmatch, hzero⟩ :=
    inhomOstrowskiDigit_match_and_zero_run_of_approx hb ((q : ℝ) * cfReal b) hqw_lt hL hsymm
  refine ⟨fun m hm => ?_, fun m hm1 hm2 => ?_⟩
  · rw [← inhomOstrowskiDigit_mul_cfReal hb q m, hmatch m hm, hqw_dig m hm]
  · rw [← inhomOstrowskiDigit_mul_cfReal hb q m, hzero m hm1 hm2]

/-! ## Section 3: Unconditional `Bad(ℝ)` Signed Ostrowski Zero-Run Equivalence & Four-Way `(√2, √3)` Duality -/

/-- Canonical inhomogeneous Ostrowski digit of `β ∈ ℝ` in the Gauss continued-fraction base of `α`. -/
noncomputable def inhomOstrowskiDigitReal (α β : ℝ) (m : ℕ) : ℕ :=
  inhomOstrowskiDigit (gaussPQ (Int.fract α)) β m

/-- `β` exhibits unbounded consecutive zero runs immediately following arbitrarily high nonzero
digits in its alternating inhomogeneous Ostrowski expansion with respect to `α`:
for every run length `L ≥ 1` and height `N₀ : ℕ`, there exists `K ≥ N₀` with `d_K(β) ≠ 0` and
`d_{K+1}(β) = ⋯ = d_{K+L}(β) = 0`. -/
def HasUnboundedInhomOstrowskiZeroRuns (α β : ℝ) : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∀ N₀ : ℕ, ∃ K ≥ N₀,
    inhomOstrowskiDigitReal α β K ≠ 0 ∧
      ∀ m, K < m → m ≤ K + L → inhomOstrowskiDigitReal α β m = 0

/-- General 1D twisted inhomogeneous Diophantine decay `liminf_{|M| → ∞} |M| · ‖M α - β‖ = 0`
(generalizing `TwistedInhomogeneousDecay d β` from `√d` to arbitrary `α ∈ ℝ`). -/
def TwistedInhomogeneousDecayReal (α β : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ M₀ : ℕ, ∃ M : ℤ, M₀ ≤ M.natAbs ∧ 1 ≤ M.natAbs ∧
    (M.natAbs : ℝ) * nearestIntDist ((M : ℝ) * α - β) < ε

private lemma fract_irrational_bounds_io {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) :
    (∀ r : ℚ, (r : ℝ) ≠ Int.fract α) ∧ 0 < Int.fract α ∧ Int.fract α < 1 := by
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr
    apply hirr (r + (⌊α⌋ : ℚ))
    push_cast; rw [hr]; exact Int.fract_add_floor α
  have hf_pos : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  exact ⟨hfirr, hf_pos, Int.fract_lt_one α⟩

private lemma nearestIntDist_int_mul_sub_eq_fract (α β : ℝ) (M : ℤ) :
    nearestIntDist ((M : ℝ) * α - β) = nearestIntDist ((M : ℝ) * Int.fract α - β) := by
  have hid : (M : ℝ) * α - β = ((M : ℝ) * Int.fract α - β) + ((M * ⌊α⌋ : ℤ) : ℝ) := by
    have h1 := Int.fract_add_floor α
    push_cast
    linarith [congrArg ((M : ℝ) * ·) h1]
  rw [hid, nearestIntDist_add_int]

private lemma ostrowskiTopDigit_spec {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) {q : ℕ} (hq : 1 ≤ q) :
    ∃ K : ℕ, cfDen b K ≤ q ∧ q < cfDen b (K + 1) ∧ ostrowskiDigit b q K ≠ 0 := by
  classical
  obtain ⟨hsup, hsum, hd0, hcap, hmark⟩ := ostrowskiDigit_spec hb q
  let S := (Finset.range (q + 2)).filter (fun m => ostrowskiDigit b q m ≠ 0)
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ m ∈ Finset.range (q + 2), ostrowskiDigit b q m = 0 := by
      intro m hm
      by_contra hne
      have : m ∈ S := Finset.mem_filter.mpr ⟨hm, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty m this
    have h0 : ∑ m ∈ Finset.range (q + 2), ostrowskiDigit b q m * cfDen b m = 0 :=
      Finset.sum_eq_zero (fun m hm => by rw [hall m hm, zero_mul])
    rw [hsum] at h0; omega
  let K := S.max' hS_ne
  have hK_mem : K ∈ S := Finset.max'_mem S hS_ne
  have hK_lt_q2 : K < q + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hK_mem).1
  have hK_ne : ostrowskiDigit b q K ≠ 0 := (Finset.mem_filter.mp hK_mem).2
  have habove : ∀ m, K < m → ostrowskiDigit b q m = 0 := by
    intro m hm
    by_cases hmq : m < q + 2
    · by_contra hne
      have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmq, hne⟩
      have := Finset.le_max' S m hmS
      omega
    · exact hsup m (by omega)
  have hsum_K : ∑ m ∈ Finset.range (K + 1), ostrowskiDigit b q m * cfDen b m = q := by
    rw [show q + 2 = (K + 1) + (q + 2 - (K + 1)) by omega, Finset.sum_range_add] at hsum
    have h0 : ∑ x ∈ Finset.range (q + 2 - (K + 1)),
        ostrowskiDigit b q (K + 1 + x) * cfDen b (K + 1 + x) = 0 :=
      Finset.sum_eq_zero (fun x _ => by rw [habove _ (by omega), zero_mul])
    rw [h0, add_zero] at hsum
    exact hsum
  have hadm : IsOstrowskiAdmissiblePrefix b K (ostrowskiDigit b q) :=
    ⟨hd0, fun m hm1 _ => hcap m hm1, fun m _ => hmark m⟩
  have hlt_K1 : q < cfDen b (K + 1) := by
    rw [← hsum_K]
    exact (ostrowskiDigit_of_admissible_sum hb K hadm).1
  have hge_K : cfDen b K ≤ q := by
    rw [← hsum_K]
    have hK_in : K ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
    have h1 : cfDen b K ≤ ostrowskiDigit b q K * cfDen b K :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hK_ne)
    exact le_trans h1
      (Finset.single_le_sum (f := fun m => ostrowskiDigit b q m * cfDen b m)
        (fun _ _ => Nat.zero_le _) hK_in)
  exact ⟨K, hge_K, hlt_K1, hK_ne⟩

private lemma cfDen_add_le_pow_mul_io {b : ℕ → ℕ} {M : ℕ}
    (hb : ∀ n, 1 ≤ b n) (hM : ∀ n, b n ≤ M) (K : ℕ) :
    ∀ D : ℕ, cfDen b (K + D) ≤ (M + 1) ^ D * cfDen b K
  | 0 => by simp
  | D + 1 => by
      have ih := cfDen_add_le_pow_mul_io hb hM K D
      have hstep : cfDen b (K + D + 1) ≤ (M + 1) * cfDen b (K + D) := by
        rcases hKD : K + D with _ | j
        · dsimp [cfDen]; have := hM 0; omega
        · have hrec : cfDen b (j + 1 + 1) = b (j + 1) * cfDen b (j + 1) + cfDen b j := rfl
          have hm : b (j + 1) * cfDen b (j + 1) ≤ M * cfDen b (j + 1) :=
            Nat.mul_le_mul_right _ (hM (j + 1))
          have hprev : cfDen b j ≤ cfDen b (j + 1) := (cfDen_le_and_lt_succ_io hb).1 j
          have hrew : (M + 1) * cfDen b (j + 1) = M * cfDen b (j + 1) + cfDen b (j + 1) := by ring
          rw [hrec]; omega
      calc cfDen b (K + (D + 1)) = cfDen b (K + D + 1) := by rw [Nat.add_assoc]
        _ ≤ (M + 1) * cfDen b (K + D) := hstep
        _ ≤ (M + 1) * ((M + 1) ^ D * cfDen b K) := Nat.mul_le_mul_left _ ih
        _ = (M + 1) ^ (D + 1) * cfDen b K := by rw [pow_succ']; ring

/-- **Universal Irrational Zero-Run Sufficiency for Twisted Inhomogeneous Decay**:
for **every** irrational `α ∈ ℝ \ ℚ` (zero `Bad(ℝ)` hypothesis) and **every** `β ∈ ℝ`, if either
`+β` or `-β` exhibits unbounded consecutive zero runs after arbitrarily high nonzero digits in its
alternating inhomogeneous Ostrowski expansion in base `α`, then
`TwistedInhomogeneousDecayReal α β` (`liminf_{|M| → ∞} |M| · ‖M α - β‖ = 0`) holds unconditionally. -/
theorem twistedInhomogeneousDecayReal_of_signed_ostrowski_zero_runs {α β : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α)
    (hruns : HasUnboundedInhomOstrowskiZeroRuns α β ∨
      HasUnboundedInhomOstrowskiZeroRuns α (-β)) :
    TwistedInhomogeneousDecayReal α β := by
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds_io hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hcf : cfReal b = Int.fract α := cfReal_gaussPQ_eq hfirr hf0 hf1
  have hfor_gamma :
      ∀ (γ : ℝ), HasUnboundedInhomOstrowskiZeroRuns α γ →
        ∀ ε > (0 : ℝ), ∀ M₀ : ℕ, ∃ q : ℕ, M₀ ≤ q ∧ 1 ≤ q ∧
          (q : ℝ) * nearestIntDist ((q : ℝ) * α - γ) < ε := by
    intro γ hγ ε hε M₀
    let J : ℕ := Nat.floor (1 / ε) + 1
    have hJ_pos : 1 ≤ J := by dsimp [J]; omega
    have hpow_gt : 1 / ε < ((2 ^ J : ℕ) : ℝ) := by
      have h1 : 1 / ε < (J : ℝ) := by
        dsimp [J]; push_cast; exact Nat.lt_floor_add_one (1 / ε)
      have h2 : (J : ℝ) < ((2 ^ J : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
      exact lt_trans h1 h2
    have hinv_lt_eps : 1 / ((2 ^ J : ℕ) : ℝ) < ε := by
      have h2pos : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ h2pos]
      have := (div_lt_iff₀ hε).mp hpow_gt
      linarith
    obtain ⟨K, hK_ge, hK_ne, hK_zero⟩ := hγ (2 * J) (by omega) (M₀ + 2)
    let N := K + 1
    let q := inhomOstrowskiConv b γ N
    have hq_ge_QK : cfDen b K ≤ q := by
      dsimp [q, inhomOstrowskiConv]
      have hK_in : K ∈ Finset.range N := Finset.mem_range.mpr (by dsimp [N]; omega)
      have h1 : cfDen b K ≤ inhomOstrowskiDigit b γ K * cfDen b K :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hK_ne)
      exact le_trans h1
        (Finset.single_le_sum (f := fun m => inhomOstrowskiDigit b γ m * cfDen b m)
          (fun _ _ => Nat.zero_le _) hK_in)
    have hQK_ge_M0 : max M₀ 1 ≤ cfDen b K := by
      have h1 : (M₀ + 2) ≤ cfDen b (M₀ + 2) := cfDen_ge_add_two_io hb M₀
      have h2 : cfDen b (M₀ + 2) ≤ cfDen b K := cfDen_mono_io hb hK_ge
      omega
    have hq_M0 : M₀ ≤ q := le_trans (le_trans (le_max_left M₀ 1) hQK_ge_M0) hq_ge_QK
    have hq_1 : 1 ≤ q := le_trans (le_trans (le_max_right M₀ 1) hQK_ge_M0) hq_ge_QK
    have hz_run : ∀ m, N ≤ m → m < N + 2 * J → inhomOstrowskiDigit b γ m = 0 :=
      fun m hm1 hm2 => hK_zero m (by dsimp [N] at hm1; omega) (by dsimp [N] at hm2; omega)
    obtain ⟨_, _, _, hprod_lt⟩ :=
      inhomOstrowski_approx_of_zero_run hb γ (N := N) (L := 2 * J) (by dsimp [N]; omega) hz_run
    have hdouble : 2 ^ J * cfDen b N ≤ cfDen b (N + 2 * J) :=
      cfDen_double_step_two_pow hb J N (by dsimp [N]; omega)
    have hQN_pos : (0 : ℝ) < (cfDen b N : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb N).1
    have hQNL_pos : (0 : ℝ) < (cfDen b (N + 2 * J) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (N + 2 * J)).1
    have h2J_pos : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) := by positivity
    have hratio_le : (cfDen b N : ℝ) / (cfDen b (N + 2 * J) : ℝ) ≤ 1 / ((2 ^ J : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hQNL_pos h2J_pos, one_mul, mul_comm]
      exact_mod_cast hdouble
    have hnd_eq : nearestIntDist ((q : ℝ) * α - γ) = nearestIntDist ((q : ℝ) * cfReal b - γ) := by
      have h := nearestIntDist_int_mul_sub_eq_fract α γ (q : ℤ)
      rw [Int.cast_natCast] at h
      rw [h, hcf]
    refine ⟨q, hq_M0, hq_1, ?_⟩
    rw [hnd_eq]
    exact lt_of_lt_of_le (lt_of_lt_of_le hprod_lt hratio_le) (le_of_lt hinv_lt_eps)
  intro ε hε M₀
  rcases hruns with hpos | hneg
  · obtain ⟨q, hqM, hq1, hlt⟩ := hfor_gamma β hpos ε hε M₀
    refine ⟨(q : ℤ), by simpa using hqM, by simpa using hq1, ?_⟩
    simpa using hlt
  · obtain ⟨q, hqM, hq1, hlt⟩ := hfor_gamma (-β) hneg ε hε M₀
    refine ⟨-(q : ℤ), ?_, ?_, ?_⟩
    · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hqM
    · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hq1
    · rw [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast]
      have hid : -(q : ℝ) * α - β = -((q : ℝ) * α - (-β)) := by ring
      rw [hid, nearestIntDist_neg]
      exact hlt

/-- **Complete Unconditional `Bad(ℝ)` Equivalence Between Twisted Inhomogeneous Decay & Signed
Ostrowski Zero Runs**:
for **every** badly approximable real `α ∈ Bad(ℝ)` and **every** `β ∈ ℝ` (with no
`β ∉ ℤα + ℤ` side condition required),
`TwistedInhomogeneousDecayReal α β ↔
  HasUnboundedInhomOstrowskiZeroRuns α β ∨ HasUnboundedInhomOstrowskiZeroRuns α (-β)`. -/
theorem bad_twisted_inhomogeneous_iff_signed_ostrowski_zero_runs {α : ℝ}
    (hbad : IsBadlyApproxReal α) (β : ℝ) :
    TwistedInhomogeneousDecayReal α β ↔
      (HasUnboundedInhomOstrowskiZeroRuns α β ∨
        HasUnboundedInhomOstrowskiZeroRuns α (-β)) := by
  obtain ⟨hirr, B, hB1, hB⟩ := (isBadlyApproxReal_iff_bounded_gaussPQ α).mp hbad
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds_io hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hcf : cfReal b = Int.fract α := cfReal_gaussPQ_eq hfirr hf0 hf1
  constructor
  · intro htwist
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnot_pos, hnot_neg⟩
    unfold HasUnboundedInhomOstrowskiZeroRuns at hnot_pos hnot_neg
    push Not at hnot_pos hnot_neg
    rcases hnot_pos with ⟨L₁, hL₁, N₁, hno₁⟩
    rcases hnot_neg with ⟨L₂, hL₂, N₂, hno₂⟩
    let L := max L₁ L₂
    have hL : 1 ≤ L := le_trans hL₁ (le_max_left L₁ L₂)
    let N₀ := max N₁ N₂
    let M₀ := cfDen b N₀
    let C_pow : ℝ := ((B + 1 : ℕ) : ℝ) ^ (L + 3) + 1
    have hC_pos : 0 < C_pow := by dsimp [C_pow]; positivity
    obtain ⟨M, hM₀, hM1, hlt⟩ := htwist (1 / C_pow) (div_pos one_pos hC_pos) M₀
    let q : ℕ := M.natAbs
    have hq_ge_M0 : cfDen b N₀ ≤ q := hM₀
    have hq_ge1 : 1 ≤ q := hM1
    obtain ⟨K, hQK_le_q, hq_lt_QK1, hK_ne⟩ := ostrowskiTopDigit_spec hb hq_ge1
    have hN₀_le_K : N₀ ≤ K := by
      by_contra hlt_K; push Not at hlt_K
      have hle_den : cfDen b (K + 1) ≤ cfDen b N₀ := cfDen_mono_io hb (by omega)
      omega
    have hQKL_le : cfDen b (K + L + 3) ≤ (B + 1) ^ (L + 3) * q := by
      have h1 : cfDen b (K + (L + 3)) ≤ (B + 1) ^ (L + 3) * cfDen b K :=
        cfDen_add_le_pow_mul_io hb hB K (L + 3)
      rw [show K + L + 3 = K + (L + 3) by omega]
      exact le_trans h1 (Nat.mul_le_mul_left _ hQK_le_q)
    have hQKL_lt_Cq : (cfDen b (K + L + 3) : ℝ) < C_pow * (q : ℝ) := by
      have h1 : (cfDen b (K + L + 3) : ℝ) ≤ (((B + 1 : ℕ) : ℝ) ^ (L + 3)) * (q : ℝ) := by
        exact_mod_cast hQKL_le
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge1
      dsimp [C_pow]; linarith
    have hQKL_pos : (0 : ℝ) < (cfDen b (K + L + 3) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (K + L + 3)).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge1
    have hinv_lt_θ :
        1 / (C_pow * (q : ℝ)) < cfAbsErr b (K + L + 1) := by
      have h1 : 1 / (C_pow * (q : ℝ)) < 1 / (cfDen b (K + L + 3) : ℝ) :=
        one_div_lt_one_div_of_lt hQKL_pos hQKL_lt_Cq
      have h2 : 1 / (cfDen b (K + L + 3) : ℝ) < cfAbsErr b (K + L + 1) :=
        (cfAbsErr_bounds_io hb (K + L + 1)).2.2.1
      exact lt_trans h1 h2
    rcases Int.natAbs_eq M with hM_pos | hM_neg
    · -- `M = +q`
      have hnd_lt : nearestIntDist ((q : ℝ) * cfReal b - β) < cfAbsErr b (K + L + 1) := by
        have h1 : (q : ℝ) * nearestIntDist ((q : ℝ) * α - β) < 1 / C_pow := by
          dsimp [q] at hlt ⊢; rw [hM_pos, Int.cast_natCast] at hlt; exact hlt
        have h2 : nearestIntDist ((q : ℝ) * α - β) < 1 / (C_pow * (q : ℝ)) := by
          have := (lt_div_iff₀ hq_pos).mpr (by rwa [mul_comm] at h1)
          rwa [div_div] at this
        have heq := nearestIntDist_int_mul_sub_eq_fract α β (q : ℤ)
        rw [Int.cast_natCast] at heq
        rw [← hcf] at heq
        rw [← heq]
        exact lt_trans h2 hinv_lt_θ
      obtain ⟨hmatch, hzero⟩ :=
        inhomOstrowskiDigit_match_and_zero_run_of_approx hb β hq_lt_QK1 hL hnd_lt
      have hdK_ne : inhomOstrowskiDigitReal α β K ≠ 0 := by
        dsimp [inhomOstrowskiDigitReal]; rw [hmatch K le_rfl]; exact hK_ne
      obtain ⟨m, hm1, hm2, hm_ne⟩ :=
        hno₁ K (le_trans (le_max_left N₁ N₂) hN₀_le_K) hdK_ne
      apply hm_ne
      dsimp [inhomOstrowskiDigitReal]
      exact hzero m hm1 (by dsimp [L] at *; omega)
    · -- `M = -q`
      have hnd_lt : nearestIntDist ((q : ℝ) * cfReal b - (-β)) < cfAbsErr b (K + L + 1) := by
        have h1 : (q : ℝ) * nearestIntDist ((M : ℝ) * α - β) < 1 / C_pow := hlt
        have hrew : nearestIntDist ((M : ℝ) * α - β) = nearestIntDist ((q : ℝ) * α - (-β)) := by
          conv_lhs => rw [hM_neg]
          rw [Int.cast_neg, Int.cast_natCast]
          have hid : -(q : ℝ) * α - β = -((q : ℝ) * α - (-β)) := by ring
          rw [hid, nearestIntDist_neg]
        rw [hrew] at h1
        have h2 : nearestIntDist ((q : ℝ) * α - (-β)) < 1 / (C_pow * (q : ℝ)) := by
          have := (lt_div_iff₀ hq_pos).mpr (by rwa [mul_comm] at h1)
          rwa [div_div] at this
        have heq := nearestIntDist_int_mul_sub_eq_fract α (-β) (q : ℤ)
        rw [Int.cast_natCast, ← hcf] at heq
        rw [← heq]
        exact lt_trans h2 hinv_lt_θ
      obtain ⟨hmatch, hzero⟩ :=
        inhomOstrowskiDigit_match_and_zero_run_of_approx hb (-β) hq_lt_QK1 hL hnd_lt
      have hdK_ne : inhomOstrowskiDigitReal α (-β) K ≠ 0 := by
        dsimp [inhomOstrowskiDigitReal]; rw [hmatch K le_rfl]; exact hK_ne
      obtain ⟨m, hm1, hm2, hm_ne⟩ :=
        hno₂ K (le_trans (le_max_right N₁ N₂) hN₀_le_K) hdK_ne
      apply hm_ne
      dsimp [inhomOstrowskiDigitReal]
      exact hzero m hm1 (by dsimp [L] at *; omega)
  · exact twistedInhomogeneousDecayReal_of_signed_ostrowski_zero_runs hirr

/-- Specialization of `bad_twisted_inhomogeneous_iff_signed_ostrowski_zero_runs` to every quadratic
surd `√d` (`¬ IsSquare d`) and arbitrary `β ∈ ℝ`. -/
theorem twistedInhomogeneousDecay_iff_signed_ostrowski_zero_runs {d : ℕ} (hd : ¬ IsSquare d)
    (β : ℝ) :
    TwistedInhomogeneousDecay d β ↔
      (HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt (d : ℝ)) β ∨
        HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt (d : ℝ)) (-β)) := by
  have hbad : IsBadlyApproxReal (Real.sqrt (d : ℝ)) := (isBadlyApproxReal_sqrt hd).2
  exact bad_twisted_inhomogeneous_iff_signed_ostrowski_zero_runs hbad β

/-- **Complete Four-Way `(√2, √3)` Ostrowski–Pell–Inhomogeneous Equivalence**:
the following four assertions are mutually equivalent:
1. `PellToralOriginCluster 2 3 2 (Real.sqrt 3)` (simultaneous 2D Pell toral origin-clustering),
2. `TwistedInhomogeneousDecay 2 (Real.sqrt 3)` (`liminf_{|M| → ∞} |M| · ‖M √2 - √3‖ = 0`),
3. `ShiftedPellNormCollapse 2 (Real.sqrt 3)` (`liminf_{|M| → ∞} |2 M² - (K + √3)²| = 0`), and
4. `HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 2) (Real.sqrt 3) ∨
    HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 2) (-Real.sqrt 3)` (unbounded consecutive zero
    runs after arbitrarily high nonzero digits in the base-`(1 + √2)` Ostrowski expansion of
    `+√3` or `-√3`),
and unbounded zero runs in **any one** of the four signed cross-expansions (`±√3` in base `√2` or
`±√2` in base `√3`) unconditionally establish `LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)`. -/
theorem sqrt2_sqrt3_four_way_ostrowski_pell_equivalence :
    (PellToralOriginCluster 2 3 2 (Real.sqrt 3) ↔ TwistedInhomogeneousDecay 2 (Real.sqrt 3)) ∧
      (TwistedInhomogeneousDecay 2 (Real.sqrt 3) ↔ ShiftedPellNormCollapse 2 (Real.sqrt 3)) ∧
      (TwistedInhomogeneousDecay 2 (Real.sqrt 3) ↔
        (HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 2) (Real.sqrt 3) ∨
          HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 2) (-Real.sqrt 3))) ∧
      ((HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 2) (Real.sqrt 3) ∨
          HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 2) (-Real.sqrt 3) ∨
          HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 3) (Real.sqrt 2) ∨
          HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 3) (-Real.sqrt 2)) →
        LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)) := by
  have hnot2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  have hnot3 : ¬ IsSquare (3 : ℕ) := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  obtain ⟨h12, h23, himp⟩ := sqrt2_sqrt3_pell_inhomogeneous_three_way_equivalence
  have h2_iff :
      TwistedInhomogeneousDecay 2 (Real.sqrt 3) ↔
        (HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 2) (Real.sqrt 3) ∨
          HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 2) (-Real.sqrt 3)) := by
    simpa using twistedInhomogeneousDecay_iff_signed_ostrowski_zero_runs hnot2 (Real.sqrt 3)
  have h3_iff :
      TwistedInhomogeneousDecay 3 (Real.sqrt 2) ↔
        (HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 3) (Real.sqrt 2) ∨
          HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 3) (-Real.sqrt 2)) := by
    simpa using twistedInhomogeneousDecay_iff_signed_ostrowski_zero_runs hnot3 (Real.sqrt 2)
  refine ⟨h12, h23, h2_iff, fun hfour => ?_⟩
  rcases hfour with hA | hB | hC | hD
  · exact himp (Or.inl (h2_iff.mpr (Or.inl hA)))
  · exact himp (Or.inl (h2_iff.mpr (Or.inr hB)))
  · exact himp (Or.inr (h3_iff.mpr (Or.inl hC)))
  · exact himp (Or.inr (h3_iff.mpr (Or.inr hD)))

/-- **Uniform Four-Expansion Ostrowski Syndeticity Under `¬ LittlewoodPair √2 √3`**:
if `(√2, √3)` were not a Littlewood pair, there would exist an explicit uniform window length
`L_max ≥ 1` and height `N_min : ℕ` such that **all four** signed cross-expansions (`+√3`, `-√3` in
base `√2` and `+√2`, `-√2` in base `√3`) have bounded zero-run gaps (`≤ L_max` after every nonzero
digit at `K ≥ N_min`). -/
theorem sqrt2_sqrt3_syndetic_ostrowski_digits_of_not_littlewoodPair
    (hnot : ¬ LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)) :
    ∃ L_max : ℕ, 1 ≤ L_max ∧ ∃ N_min : ℕ,
      (∀ K ≥ N_min, inhomOstrowskiDigitReal (Real.sqrt 2) (Real.sqrt 3) K ≠ 0 →
        ∃ m, K < m ∧ m ≤ K + L_max ∧
          inhomOstrowskiDigitReal (Real.sqrt 2) (Real.sqrt 3) m ≠ 0) ∧
      (∀ K ≥ N_min, inhomOstrowskiDigitReal (Real.sqrt 2) (-Real.sqrt 3) K ≠ 0 →
        ∃ m, K < m ∧ m ≤ K + L_max ∧
          inhomOstrowskiDigitReal (Real.sqrt 2) (-Real.sqrt 3) m ≠ 0) ∧
      (∀ K ≥ N_min, inhomOstrowskiDigitReal (Real.sqrt 3) (Real.sqrt 2) K ≠ 0 →
        ∃ m, K < m ∧ m ≤ K + L_max ∧
          inhomOstrowskiDigitReal (Real.sqrt 3) (Real.sqrt 2) m ≠ 0) ∧
      (∀ K ≥ N_min, inhomOstrowskiDigitReal (Real.sqrt 3) (-Real.sqrt 2) K ≠ 0 →
        ∃ m, K < m ∧ m ≤ K + L_max ∧
          inhomOstrowskiDigitReal (Real.sqrt 3) (-Real.sqrt 2) m ≠ 0) := by
  have himp := sqrt2_sqrt3_four_way_ostrowski_pell_equivalence.2.2.2
  have hn1 : ¬ HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 2) (Real.sqrt 3) :=
    fun h => hnot (himp (Or.inl h))
  have hn2 : ¬ HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 2) (-Real.sqrt 3) :=
    fun h => hnot (himp (Or.inr (Or.inl h)))
  have hn3 : ¬ HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 3) (Real.sqrt 2) :=
    fun h => hnot (himp (Or.inr (Or.inr (Or.inl h))))
  have hn4 : ¬ HasUnboundedInhomOstrowskiZeroRuns (Real.sqrt 3) (-Real.sqrt 2) :=
    fun h => hnot (himp (Or.inr (Or.inr (Or.inr h))))
  unfold HasUnboundedInhomOstrowskiZeroRuns at hn1 hn2 hn3 hn4
  push Not at hn1 hn2 hn3 hn4
  rcases hn1 with ⟨L₁, hL₁, N₁, h1⟩
  rcases hn2 with ⟨L₂, hL₂, N₂, h2⟩
  rcases hn3 with ⟨L₃, hL₃, N₃, h3⟩
  rcases hn4 with ⟨L₄, hL₄, N₄, h4⟩
  let L_max := max (max L₁ L₂) (max L₃ L₄)
  let N_min := max (max N₁ N₂) (max N₃ N₄)
  have hL_ge : 1 ≤ L_max := le_trans hL₁ (le_trans (le_max_left L₁ L₂) (le_max_left _ _))
  refine ⟨L_max, hL_ge, N_min, ?_, ?_, ?_, ?_⟩
  · intro K hK hne
    obtain ⟨m, hm1, hm2, hmne⟩ := h1 K (le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hK) hne
    exact ⟨m, hm1, le_trans hm2 (Nat.add_le_add_left (le_trans (le_max_left L₁ L₂) (le_max_left _ _)) K), hmne⟩
  · intro K hK hne
    obtain ⟨m, hm1, hm2, hmne⟩ := h2 K (le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hK) hne
    exact ⟨m, hm1, le_trans hm2 (Nat.add_le_add_left (le_trans (le_max_right L₁ L₂) (le_max_left _ _)) K), hmne⟩
  · intro K hK hne
    obtain ⟨m, hm1, hm2, hmne⟩ := h3 K (le_trans (le_trans (le_max_left N₃ N₄) (le_max_right _ _)) hK) hne
    exact ⟨m, hm1, le_trans hm2 (Nat.add_le_add_left (le_trans (le_max_left L₃ L₄) (le_max_right _ _)) K), hmne⟩
  · intro K hK hne
    obtain ⟨m, hm1, hm2, hmne⟩ := h4 K (le_trans (le_trans (le_max_right N₃ N₄) (le_max_right _ _)) hK) hne
    exact ⟨m, hm1, le_trans hm2 (Nat.add_le_add_left (le_trans (le_max_right L₃ L₄) (le_max_right _ _)) K), hmne⟩

/-! ## Section 4: Universal Dual Ostrowski Joint Prefix Mixing & Explicit Polynomial Joint Realization -/

private lemma eq_zero_of_lt_cfDen_and_digits_zero_io {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u q : ℕ} (hq : q < cfDen b u) (hzero : ∀ m < u, ostrowskiDigit b q m = 0) :
    q = 0 := by
  by_cases hq0 : q = 0
  · exact hq0
  · exfalso
    obtain ⟨hu_pos, _, _⟩ := ostrowskiValSeq_spec hb (Nat.pos_of_ne_zero hq0)
    have hv_ge : u ≤ ostrowskiValSeq b q := by
      by_contra hlt; push Not at hlt
      have := hzero (ostrowskiValSeq b q) hlt
      omega
    rcases u with _ | k
    · have : cfDen b 0 = 1 := rfl
      omega
    · have h0 := ostrowskiDigit_zero_above_io hb (k := k) hq (m := ostrowskiValSeq b q) (by omega)
      omega

private lemma ostrowski_prefix_buffered_digit_add {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {V q' r : ℕ} (hr_lt : r < cfDen b (V + 1))
    (hq'_z : ∀ m < V + 2, ostrowskiDigit b q' m = 0) :
    ∀ m : ℕ, ostrowskiDigit b (q' + r) m = ostrowskiDigit b q' m + ostrowskiDigit b r m := by
  suffices h : ∀ (d : ℕ) (x : ℕ),
      x < cfDen b (V + 2 + d + 1) →
      (∀ m < V + 2, ostrowskiDigit b x m = 0) →
      x + r < cfDen b (V + 2 + d + 1) ∧
        ∀ m : ℕ, ostrowskiDigit b (x + r) m = ostrowskiDigit b x m + ostrowskiDigit b r m by
    have hq'_lt : q' < cfDen b (V + 2 + (q' + 1) + 1) := by
      have h1 : q' < cfDen b (q' + 2) := lt_of_lt_of_le (by omega) (cfDen_ge_add_two_io hb q')
      exact lt_of_lt_of_le h1 (cfDen_mono_io hb (by omega))
    exact (h (q' + 1) q' hq'_lt hq'_z).2
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro x hx_lt hx_z
      rcases d with _ | d1
      · simp only [Nat.add_zero] at hx_lt ⊢
        let Q := cfDen b (V + 2)
        have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (cfDen_pos hb (V + 2)).1
        obtain ⟨hx_top, hx_low⟩ := ostrowskiDigit_top_and_low_io hb (K := V + 1) hx_lt
        have hrem0 : x % Q = 0 := by
          apply eq_zero_of_lt_cfDen_and_digits_zero_io hb (u := V + 2) (Nat.mod_lt x hQ_pos)
          intro m hm
          rw [← hx_low m hm]
          exact hx_z m hm
        have hx_eq : (x / Q) * Q = x := by
          have hdiv := Nat.div_add_mod x Q
          rw [hrem0, add_zero, Nat.mul_comm] at hdiv
          exact hdiv
        have hrec_V3 : cfDen b (V + 3) = b (V + 2) * Q + cfDen b (V + 1) := rfl
        have hQV1_le : cfDen b (V + 1) ≤ Q := (cfDen_le_and_lt_succ_io hb).1 (V + 1)
        have hd_le : x / Q ≤ b (V + 2) := by
          have hlt_mul : x < (b (V + 2) + 1) * Q := by
            calc x < cfDen b (V + 3) := hx_lt
              _ = b (V + 2) * Q + cfDen b (V + 1) := hrec_V3
              _ ≤ b (V + 2) * Q + Q := Nat.add_le_add_left hQV1_le _
              _ = (b (V + 2) + 1) * Q := by ring
          have := (Nat.div_lt_iff_lt_mul hQ_pos).mpr hlt_mul
          omega
        have hsum_lt : x + r < cfDen b (V + 3) := by
          rw [← hx_eq, hrec_V3]
          have : (x / Q) * Q ≤ b (V + 2) * Q := Nat.mul_le_mul_right Q hd_le
          omega
        refine ⟨hsum_lt, fun m => ?_⟩
        obtain ⟨hsum_top, hsum_low⟩ := ostrowskiDigit_top_and_low_io hb (K := V + 1) hsum_lt
        have hr_lt_Q : r < Q := lt_of_lt_of_le hr_lt hQV1_le
        have hxr0 : x + r = r + (x / Q) * Q := by linarith [hx_eq]
        have hsum_div : (x + r) / Q = x / Q := by
          rw [hxr0, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt hr_lt_Q, zero_add]
        have hsum_mod : (x + r) % Q = r := by
          rw [hxr0, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt_Q]
        by_cases hm_lt : m < V + 2
        · rw [hsum_low m hm_lt, hsum_mod, hx_z m hm_lt, zero_add]
        · by_cases hm_eq : m = V + 2
          · subst hm_eq
            have hr_z : ostrowskiDigit b r (V + 2) = 0 :=
              ostrowskiDigit_zero_above_io hb hr_lt (by omega)
            rw [hsum_top, hx_top, hsum_div, hr_z, add_zero]
          · have hm_gt : V + 2 < m := by omega
            rw [ostrowskiDigit_zero_above_io hb hsum_lt hm_gt,
              ostrowskiDigit_zero_above_io hb hx_lt hm_gt,
              ostrowskiDigit_zero_above_io hb hr_lt (by omega)]
      · let K := V + 2 + d1
        have hidx : V + 2 + (d1 + 1) + 1 = K + 2 := by dsimp [K]; omega
        rw [hidx] at hx_lt ⊢
        let Q := cfDen b (K + 1)
        have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (cfDen_pos hb (K + 1)).1
        obtain ⟨hx_top, hx_low⟩ := ostrowskiDigit_top_and_low_io hb (K := K) hx_lt
        let x' := x % Q
        have hx'_lt : x' < cfDen b (V + 2 + d1 + 1) := Nat.mod_lt x hQ_pos
        have hx'_z : ∀ m < V + 2, ostrowskiDigit b x' m = 0 := by
          intro m hm
          rw [← hx_low m (by dsimp [K]; omega)]
          exact hx_z m hm
        obtain ⟨hx'r_lt, hx'r_dig⟩ := ih d1 (by omega) x' hx'_lt hx'_z
        have hx_decomp : x = (x / Q) * Q + x' := by
          have hdiv := Nat.div_add_mod x Q
          dsimp [x']
          linarith [Nat.mul_comm Q (x / Q)]
        have hrec_K2 : cfDen b (K + 2) = b (K + 1) * Q + cfDen b K := rfl
        have hQK_le_Q : cfDen b K ≤ Q := (cfDen_le_and_lt_succ_io hb).1 K
        have hd_le : x / Q ≤ b (K + 1) := by
          have hlt_mul : x < (b (K + 1) + 1) * Q := by
            calc x < cfDen b (K + 2) := hx_lt
              _ = b (K + 1) * Q + cfDen b K := hrec_K2
              _ ≤ b (K + 1) * Q + Q := Nat.add_le_add_left hQK_le_Q _
              _ = (b (K + 1) + 1) * Q := by ring
          have := (Nat.div_lt_iff_lt_mul hQ_pos).mpr hlt_mul
          omega
        have hsum_lt : x + r < cfDen b (K + 2) := by
          by_cases hfull : x / Q = b (K + 1)
          · have hmark_K : ostrowskiDigit b x K = 0 := by
              have htop_b : ostrowskiDigit b x (K + 1) = b (K + 1) := by rw [hx_top, hfull]
              exact (ostrowskiDigit_spec hb x).2.2.2.2 K htop_b
            have hx'_dig_K : ostrowskiDigit b x' K = 0 := by
              rw [← hx_low K (by omega)]; exact hmark_K
            have hx'r_lt_QK : x' + r < cfDen b K := by
              rcases d1 with _ | d2
              · have hall_z : ∀ m < V + 3, ostrowskiDigit b x' m = 0 := by
                  intro m hm
                  by_cases hmV2 : m < V + 2
                  · exact hx'_z m hmV2
                  · have hm_eq : m = K := by dsimp [K]; omega
                    rw [hm_eq]; exact hx'_dig_K
                have hx'0 : x' = 0 :=
                  eq_zero_of_lt_cfDen_and_digits_zero_io hb hx'_lt hall_z
                rw [hx'0, zero_add]
                exact lt_of_lt_of_le hr_lt ((cfDen_le_and_lt_succ_io hb).1 (V + 1))
              · have hK_eq : K = V + 2 + d2 + 1 := by dsimp [K]; omega
                have hQ_sub_pos : 0 < cfDen b K := lt_of_lt_of_le zero_lt_one (cfDen_pos hb K).1
                have hx'_lt_K2 : x' < cfDen b (V + 2 + d2 + 2) := by
                  simpa only [show V + 2 + d2 + 2 = V + 2 + (d2 + 1) + 1 by omega] using hx'_lt
                obtain ⟨hx'_top_K, _⟩ := ostrowskiDigit_top_and_low_io hb
                  (K := V + 2 + d2) (q := x') hx'_lt_K2
                have hdiv0 : x' / cfDen b K = 0 := by
                  rw [← hK_eq] at hx'_top_K
                  rw [← hx'_top_K]; exact hx'_dig_K
                have hx'_lt_K : x' < cfDen b (V + 2 + d2 + 1) := by
                  have hdiv := Nat.div_add_mod x' (cfDen b K)
                  rw [hdiv0, Nat.mul_zero, zero_add] at hdiv
                  rw [← hdiv, ← hK_eq]
                  exact Nat.mod_lt x' hQ_sub_pos
                rw [hK_eq]
                exact (ih d2 (by omega) x' hx'_lt_K hx'_z).1
            rw [hx_decomp, hfull, hrec_K2]; omega
          · have hle1 : x / Q + 1 ≤ b (K + 1) := by omega
            have hmul : (x / Q + 1) * Q ≤ b (K + 1) * Q := Nat.mul_le_mul_right Q hle1
            have hQK_pos : 1 ≤ cfDen b K := (cfDen_pos hb K).1
            have hx'r_Q : x' + r < Q := hx'r_lt
            rw [hx_decomp, hrec_K2]
            calc (x / Q) * Q + x' + r = (x / Q) * Q + (x' + r) := by ring
              _ < (x / Q) * Q + Q := Nat.add_lt_add_left hx'r_Q _
              _ = (x / Q + 1) * Q := by ring
              _ ≤ b (K + 1) * Q := hmul
              _ < b (K + 1) * Q + cfDen b K := by omega
        refine ⟨hsum_lt, fun m => ?_⟩
        obtain ⟨hsum_top, hsum_low⟩ := ostrowskiDigit_top_and_low_io hb (K := K) hsum_lt
        have hx'r_Q : x' + r < Q := hx'r_lt
        have hxr_eq : x + r = (x' + r) + (x / Q) * Q := by linarith [hx_decomp]
        have hsum_div : (x + r) / Q = x / Q := by
          rw [hxr_eq, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt hx'r_Q, zero_add]
        have hsum_mod : (x + r) % Q = x' + r := by
          rw [hxr_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx'r_Q]
        have hr_lt_K1 : r < cfDen b (K + 1) :=
          lt_of_lt_of_le hr_lt (cfDen_mono_io hb (show V + 1 ≤ K + 1 by dsimp [K]; omega))
        by_cases hm_lt : m < K + 1
        · rw [hsum_low m hm_lt, hsum_mod, hx'r_dig m, hx_low m hm_lt]
        · by_cases hm_eq : m = K + 1
          · subst hm_eq
            have hr_z : ostrowskiDigit b r (K + 1) = 0 :=
              ostrowskiDigit_zero_above_io hb (k := K) hr_lt_K1 (by omega)
            rw [hsum_top, hx_top, hsum_div, hr_z, add_zero]
          · have hm_gt : K + 1 < m := by omega
            rw [ostrowskiDigit_zero_above_io hb hsum_lt hm_gt,
              ostrowskiDigit_zero_above_io hb hx_lt hm_gt,
              ostrowskiDigit_zero_above_io hb (k := K) hr_lt_K1 (by omega)]

private lemma littlewoodPair_swap_io {α β : ℝ} (h : LittlewoodPair β α) :
    LittlewoodPair α β := by
  intro ε hε N
  obtain ⟨q, hqN, hq1, hlt⟩ := h ε hε N
  refine ⟨q, hqN, hq1, ?_⟩
  linarith [show (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) =
    (q : ℝ) * nearestIntDist ((q : ℝ) * β) * nearestIntDist ((q : ℝ) * α) by ring]

/-- **Universal Dual Ostrowski Joint Prefix Mixing Under `¬ LittlewoodPair α β`**:
for **every** pair of irrationals `α, β ∈ ℝ \ ℚ` (zero `Bad(ℝ)` hypothesis), if
`¬ LittlewoodPair α β`, then for **every** prefix lengths `W, V : ℕ`, **every** height `N₀ : ℕ`,
**every** Markov-admissible base-`α` prefix `w`, and **every** Markov-admissible base-`β` prefix
`v`, there exists an integer `q ≥ max N₀ 1` realizing **both** Ostrowski prefixes simultaneously
(with trailing buffer zeros at `W + 1` and `V + 1`):
`∀ m ≤ W, ostrowskiDigit a q m = w m`, `ostrowskiDigit a q (W + 1) = 0`,
`∀ n ≤ V, ostrowskiDigit b q n = v n`, and `ostrowskiDigit b q (V + 1) = 0`. -/
theorem dual_ostrowski_joint_prefix_surjective_of_not_littlewoodPair {α β : ℝ}
    (hirrα : ∀ r : ℚ, (r : ℝ) ≠ α) (hirrβ : ∀ r : ℚ, (r : ℝ) ≠ β)
    (hnot : ¬ LittlewoodPair α β)
    (W V N₀ : ℕ) {w v : ℕ → ℕ}
    (hw : IsOstrowskiAdmissiblePrefix (gaussPQ (Int.fract α)) W w)
    (hv : IsOstrowskiAdmissiblePrefix (gaussPQ (Int.fract β)) V v) :
    ∃ q : ℕ, N₀ ≤ q ∧ 1 ≤ q ∧
      (∀ m ≤ W, ostrowskiDigit (gaussPQ (Int.fract α)) q m = w m) ∧
      ostrowskiDigit (gaussPQ (Int.fract α)) q (W + 1) = 0 ∧
      (∀ n ≤ V, ostrowskiDigit (gaussPQ (Int.fract β)) q n = v n) ∧
      ostrowskiDigit (gaussPQ (Int.fract β)) q (V + 1) = 0 := by
  have hnot_swap : ¬ LittlewoodPair β α := fun h => hnot (littlewoodPair_swap_io h)
  obtain ⟨hfα, hfα0, hfα1⟩ := fract_irrational_bounds_io hirrα
  obtain ⟨hfβ, hfβ0, hfβ1⟩ := fract_irrational_bounds_io hirrβ
  let a := gaussPQ (Int.fract α)
  let b := gaussPQ (Int.fract β)
  have ha : ∀ n, 1 ≤ a n := gaussPQ_ge_one hfα hfα0 hfα1
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfβ hfβ0 hfβ1
  have hcfa : cfReal a = Int.fract α := cfReal_gaussPQ_eq hfα hfα0 hfα1
  let q_w := ∑ m ∈ Finset.range (W + 1), w m * cfDen a m
  let r_v := ∑ n ∈ Finset.range (V + 1), v n * cfDen b n
  obtain ⟨hr_v_lt, hr_v_dig, hr_v_above⟩ := ostrowskiDigit_of_admissible_sum hb V hv
  let u₀ := max (V + 2) (N₀ + 2)
  let γ : ℝ := ((q_w : ℝ) - (r_v : ℝ)) * α
  let ε : ℝ := 1 / (cfDen a (W + 4) : ℝ)
  have hQW4_pos : (0 : ℝ) < (cfDen a (W + 4) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos ha (W + 4)).1
  have hε_pos : 0 < ε := div_pos one_pos hQW4_pos
  obtain ⟨q', hq'_ge, hu₀_val, _, hα_app⟩ :=
    ostrowskiSuffix_everywhere_dense_circle_of_not_littlewoodPair hirrβ hnot_swap u₀ γ hε_pos
  have hQu0_ge : N₀ + 2 ≤ gaussConvDen β u₀ := by
    have h1 : N₀ + 2 ≤ cfDen b (N₀ + 2) := cfDen_ge_add_two_io hb N₀
    have h2 : cfDen b (N₀ + 2) ≤ cfDen b u₀ := cfDen_mono_io hb (le_max_right _ _)
    exact le_trans h1 h2
  have hq'_ge1 : 1 ≤ q' := by omega
  let q := q' + r_v
  have hq_N0 : N₀ ≤ q := by dsimp [q]; omega
  have hq_1 : 1 ≤ q := by dsimp [q]; omega
  -- Base-`β` prefix from 1-digit buffered addition
  have hval_ge : V + 2 ≤ ostrowskiValSeq b q' := le_trans (le_max_left _ _) hu₀_val
  have hq'_zero : ∀ n < V + 2, ostrowskiDigit b q' n = 0 :=
    fun n hn => (ostrowskiValSeq_spec hb hq'_ge1).2.1 n (lt_of_lt_of_le hn hval_ge)
  have hadd_dig := ostrowski_prefix_buffered_digit_add hb hr_v_lt hq'_zero
  have hv_match : ∀ n ≤ V, ostrowskiDigit b q n = v n := by
    intro n hn
    rw [hadd_dig n, hq'_zero n (by omega), zero_add, hr_v_dig n hn]
  have hv_buf : ostrowskiDigit b q (V + 1) = 0 := by
    rw [hadd_dig (V + 1), hq'_zero (V + 1) (by omega), hr_v_above (V + 1) (by omega)]
  -- Base-`α` prefix from zero-carryover cylinder stability
  have hnd_eq :
      nearestIntDist ((q : ℝ) * cfReal a - (q_w : ℝ) * cfReal a) =
        nearestIntDist ((q' : ℝ) * α - γ) := by
    have h1 : (q' : ℝ) * α - γ = (((q : ℤ) - (q_w : ℤ) : ℤ) : ℝ) * α := by
      dsimp [q, γ]; push_cast; ring
    have h2 := nearestIntDist_int_mul_sub_eq_fract α 0 ((q : ℤ) - (q_w : ℤ))
    simp only [sub_zero] at h2
    have h3 : (((q : ℤ) - (q_w : ℤ) : ℤ) : ℝ) * Int.fract α =
        (q : ℝ) * cfReal a - (q_w : ℝ) * cfReal a := by
      rw [hcfa]; push_cast; ring
    rw [h1, h2, h3]
  have hε_lt_θ : ε < cfAbsErr a (W + 1 + 1) := (cfAbsErr_bounds_io ha (W + 2)).2.2.1
  have happ_a : nearestIntDist ((q : ℝ) * cfReal a - (q_w : ℝ) * cfReal a) <
      cfAbsErr a (W + 1 + 1) := by
    rw [hnd_eq]; exact lt_trans hα_app hε_lt_θ
  obtain ⟨hw_match, hw_zero⟩ :=
    ostrowskiDigit_prefix_of_approx ha hw (L := 1) le_rfl q happ_a
  exact ⟨q, hq_N0, hq_1, hw_match, hw_zero (W + 1) (by omega) (by omega), hv_match, hv_buf⟩

/-- **Forbidden Dual Ostrowski Joint Prefix Criterion for Littlewood's Conjecture**:
for **every** pair of irrationals `α, β ∈ ℝ \ ℚ` (zero `Bad(ℝ)` hypothesis), if there exists even
a single pair of Markov-admissible Ostrowski prefixes `((w 0, …, w W), (v 0, …, v V))` that no
integer `q ≥ N₀` (`q ≥ 1`) realizes simultaneously in base `α` and base `β`, then
`LittlewoodPair α β` holds unconditionally. -/
theorem littlewoodPair_of_dual_ostrowski_forbidden_joint_prefix {α β : ℝ}
    (hirrα : ∀ r : ℚ, (r : ℝ) ≠ α) (hirrβ : ∀ r : ℚ, (r : ℝ) ≠ β)
    {W V N₀ : ℕ} {w v : ℕ → ℕ}
    (hw : IsOstrowskiAdmissiblePrefix (gaussPQ (Int.fract α)) W w)
    (hv : IsOstrowskiAdmissiblePrefix (gaussPQ (Int.fract β)) V v)
    (hforbid : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      ¬ ((∀ m ≤ W, ostrowskiDigit (gaussPQ (Int.fract α)) q m = w m) ∧
          (∀ n ≤ V, ostrowskiDigit (gaussPQ (Int.fract β)) q n = v n))) :
    LittlewoodPair α β := by
  by_contra hnot
  obtain ⟨q, hqN, hq1, hwm, _, hvm, _⟩ :=
    dual_ostrowski_joint_prefix_surjective_of_not_littlewoodPair hirrα hirrβ hnot W V N₀ hw hv
  exact hforbid q hqN hq1 ⟨hwm, hvm⟩

/-- **Explicit Polynomial-Height Dual Ostrowski Joint Prefix Realization on `Bad(ℝ)`**:
for any `α ∈ ℝ \ ℚ` and any `β ∈ ℝ \ ℚ` with bounded Gauss partial quotients
`gaussPQ (Int.fract β) n ≤ M`, under a putative uniform lower bound
`∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q α‖ ‖q β‖` (`η₀ > 0`), setting `R = ⌊4 / η₀⌋₊` and
`u₀ = max (V + 2) (N₀ + 3)`, every pair of Markov-admissible prefixes `((w 0, …, w W), (v 0, …, v V))`
is realized simultaneously by an integer `q ≥ 1` satisfying the explicit polynomial height bound
`(q : ℝ) < Q'_{V+1}(β) + (108 (M + 1)² (R + 1) · Q_{W+4}(α))^{R + 1} · Q'_{u₀}(β)`. -/
theorem bad_dual_ostrowski_polynomial_joint_prefix_bound {α β η₀ : ℝ}
    (hirrα : ∀ r : ℚ, (r : ℝ) ≠ α) (hirrβ : ∀ r : ℚ, (r : ℝ) ≠ β)
    {M : ℕ} (hM : ∀ n : ℕ, gaussPQ (Int.fract β) n ≤ M)
    (hη₀ : 0 < η₀) {N₀ : ℕ}
    (hco : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β))
    (W V : ℕ) {w v : ℕ → ℕ}
    (hw : IsOstrowskiAdmissiblePrefix (gaussPQ (Int.fract α)) W w)
    (hv : IsOstrowskiAdmissiblePrefix (gaussPQ (Int.fract β)) V v) :
    let R := Nat.floor (4 / η₀)
    let u₀ := max (V + 2) (N₀ + 3)
    ∃ q : ℕ, 1 ≤ q ∧
      (∀ m ≤ W, ostrowskiDigit (gaussPQ (Int.fract α)) q m = w m) ∧
      ostrowskiDigit (gaussPQ (Int.fract α)) q (W + 1) = 0 ∧
      (∀ n ≤ V, ostrowskiDigit (gaussPQ (Int.fract β)) q n = v n) ∧
      ostrowskiDigit (gaussPQ (Int.fract β)) q (V + 1) = 0 ∧
      (q : ℝ) < (gaussConvDen β (V + 1) : ℝ) +
        (108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1) * (gaussConvDen α (W + 4) : ℝ)) ^ (R + 1) *
          (gaussConvDen β u₀ : ℝ) := by
  have hco_swap : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * β) * nearestIntDist ((q : ℝ) * α) := by
    intro q hqN hq1
    linarith [hco q hqN hq1,
      show (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) =
        (q : ℝ) * nearestIntDist ((q : ℝ) * β) * nearestIntDist ((q : ℝ) * α) by ring]
  obtain ⟨hfα, hfα0, hfα1⟩ := fract_irrational_bounds_io hirrα
  obtain ⟨hfβ, hfβ0, hfβ1⟩ := fract_irrational_bounds_io hirrβ
  let a := gaussPQ (Int.fract α)
  let b := gaussPQ (Int.fract β)
  have ha : ∀ n, 1 ≤ a n := gaussPQ_ge_one hfα hfα0 hfα1
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfβ hfβ0 hfβ1
  have hcfa : cfReal a = Int.fract α := cfReal_gaussPQ_eq hfα hfα0 hfα1
  let q_w := ∑ m ∈ Finset.range (W + 1), w m * cfDen a m
  let r_v := ∑ n ∈ Finset.range (V + 1), v n * cfDen b n
  obtain ⟨hr_v_lt, hr_v_dig, hr_v_above⟩ := ostrowskiDigit_of_admissible_sum hb V hv
  let R := Nat.floor (4 / η₀)
  let u₀ := max (V + 2) (N₀ + 3)
  let γ : ℝ := ((q_w : ℝ) - (r_v : ℝ)) * α
  let ε : ℝ := 1 / (gaussConvDen α (W + 4) : ℝ)
  have hQW4_ge1 : (1 : ℝ) ≤ (gaussConvDen α (W + 4) : ℝ) := by
    exact_mod_cast (cfDen_pos ha (W + 4)).1
  have hQW4_pos : (0 : ℝ) < (gaussConvDen α (W + 4) : ℝ) := lt_of_lt_of_le zero_lt_one hQW4_ge1
  have hε_pos : 0 < ε := div_pos one_pos hQW4_pos
  have hε_le1 : ε ≤ 1 := (div_le_one hQW4_pos).mpr hQW4_ge1
  obtain ⟨q', hq'_ge, hu₀_val, _, hα_app, hq'_poly, _⟩ :=
    bad_polynomial_inhomogeneous_ostrowski_covering hirrβ hM hη₀ hco_swap
      (le_max_right (V + 2) (N₀ + 3)) γ hε_pos hε_le1
  have hq'_ge1 : 1 ≤ q' := le_trans (cfDen_pos hb u₀).1 hq'_ge
  let q := q' + r_v
  have hval_ge : V + 2 ≤ ostrowskiValSeq b q' := le_trans (le_max_left _ _) hu₀_val
  have hq'_zero : ∀ n < V + 2, ostrowskiDigit b q' n = 0 :=
    fun n hn => (ostrowskiValSeq_spec hb hq'_ge1).2.1 n (lt_of_lt_of_le hn hval_ge)
  have hadd_dig := ostrowski_prefix_buffered_digit_add hb hr_v_lt hq'_zero
  have hv_match : ∀ n ≤ V, ostrowskiDigit b q n = v n := by
    intro n hn
    rw [hadd_dig n, hq'_zero n (by omega), zero_add, hr_v_dig n hn]
  have hv_buf : ostrowskiDigit b q (V + 1) = 0 := by
    rw [hadd_dig (V + 1), hq'_zero (V + 1) (by omega), hr_v_above (V + 1) (by omega)]
  have hnd_eq :
      nearestIntDist ((q : ℝ) * cfReal a - (q_w : ℝ) * cfReal a) =
        nearestIntDist ((q' : ℝ) * α - γ) := by
    have h1 : (q' : ℝ) * α - γ = (((q : ℤ) - (q_w : ℤ) : ℤ) : ℝ) * α := by
      dsimp [q, γ]; push_cast; ring
    have h2 := nearestIntDist_int_mul_sub_eq_fract α 0 ((q : ℤ) - (q_w : ℤ))
    simp only [sub_zero] at h2
    have h3 : (((q : ℤ) - (q_w : ℤ) : ℤ) : ℝ) * Int.fract α =
        (q : ℝ) * cfReal a - (q_w : ℝ) * cfReal a := by
      rw [hcfa]; push_cast; ring
    rw [h1, h2, h3]
  have hε_lt_θ : ε < cfAbsErr a (W + 1 + 1) := (cfAbsErr_bounds_io ha (W + 2)).2.2.1
  have happ_a : nearestIntDist ((q : ℝ) * cfReal a - (q_w : ℝ) * cfReal a) <
      cfAbsErr a (W + 1 + 1) := by
    rw [hnd_eq]; exact lt_trans hα_app hε_lt_θ
  obtain ⟨hw_match, hw_zero⟩ :=
    ostrowskiDigit_prefix_of_approx ha hw (L := 1) le_rfl q happ_a
  have hdiv_inv :
      108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1) / ε =
        108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1) * (gaussConvDen α (W + 4) : ℝ) := by
    dsimp [ε]; rw [one_div, div_inv_eq_mul]
  rw [hdiv_inv] at hq'_poly
  have hr_v_lt_r : (r_v : ℝ) < (gaussConvDen β (V + 1) : ℝ) := by exact_mod_cast hr_v_lt
  have hq_poly :
      (q : ℝ) < (gaussConvDen β (V + 1) : ℝ) +
        (108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1) * (gaussConvDen α (W + 4) : ℝ)) ^ (R + 1) *
          (gaussConvDen β u₀ : ℝ) := by
    dsimp [q]; push_cast; linarith
  exact ⟨q, by dsimp [q]; omega, hw_match, hw_zero (W + 1) (by omega) (by omega),
    hv_match, hv_buf, hq_poly⟩

/-- **Specialization of Polynomial Dual Ostrowski Joint Prefix Realization to `(√2, √3)`**:
under any putative uniform lower bound `∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q √2‖ ‖q √3‖` (`η₀ > 0`),
setting `R = ⌊4 / η₀⌋₊` and `u₀ = max (W + 2) (N₀ + 3)` (using base `√2` with `M = 2`,
`108 (M + 1)² = 972`), every pair of admissible Ostrowski prefixes `((w 0, …, w W), (v 0, …, v V))`
in bases `(√2, √3)` is realized simultaneously by an integer `q ≥ 1` with
`(q : ℝ) < Q_{W+1}(√2) + (972 (R + 1) · Q'_{V+4}(√3))^{R + 1} · Q_{u₀}(√2)`. -/
theorem sqrt2_sqrt3_dual_ostrowski_polynomial_joint_prefix_bound {η₀ : ℝ}
    (hη₀ : 0 < η₀) {N₀ : ℕ}
    (hco : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) *
        nearestIntDist ((q : ℝ) * Real.sqrt 3))
    (W V : ℕ) {w v : ℕ → ℕ}
    (hw : IsOstrowskiAdmissiblePrefix (gaussPQ (Int.fract (Real.sqrt 2))) W w)
    (hv : IsOstrowskiAdmissiblePrefix (gaussPQ (Int.fract (Real.sqrt 3))) V v) :
    let R := Nat.floor (4 / η₀)
    let u₀ := max (W + 2) (N₀ + 3)
    ∃ q : ℕ, 1 ≤ q ∧
      (∀ m ≤ W, ostrowskiDigit (gaussPQ (Int.fract (Real.sqrt 2))) q m = w m) ∧
      ostrowskiDigit (gaussPQ (Int.fract (Real.sqrt 2))) q (W + 1) = 0 ∧
      (∀ n ≤ V, ostrowskiDigit (gaussPQ (Int.fract (Real.sqrt 3))) q n = v n) ∧
      ostrowskiDigit (gaussPQ (Int.fract (Real.sqrt 3))) q (V + 1) = 0 ∧
      (q : ℝ) < (gaussConvDen (Real.sqrt 2) (W + 1) : ℝ) +
        (972 * ((R : ℝ) + 1) * (gaussConvDen (Real.sqrt 3) (V + 4) : ℝ)) ^ (R + 1) *
          (gaussConvDen (Real.sqrt 2) u₀ : ℝ) := by
  have hnot2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  have hnot3 : ¬ IsSquare (3 : ℕ) := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  have hbad2 : IsBadlyApproxReal (Real.sqrt 2) := by
    simpa using (isBadlyApproxReal_sqrt hnot2).2
  have hbad3 : IsBadlyApproxReal (Real.sqrt 3) := by
    simpa using (isBadlyApproxReal_sqrt hnot3).2
  have hirr2 : ∀ r : ℚ, (r : ℝ) ≠ Real.sqrt 2 :=
    ((isBadlyApproxReal_iff_bounded_gaussPQ (Real.sqrt 2)).mp hbad2).1
  have hirr3 : ∀ r : ℚ, (r : ℝ) ≠ Real.sqrt 3 :=
    ((isBadlyApproxReal_iff_bounded_gaussPQ (Real.sqrt 3)).mp hbad3).1
  have hM2 : ∀ n : ℕ, gaussPQ (Int.fract (Real.sqrt 2)) n ≤ 2 := by
    intro n
    have h1 := gaussPQ_fract_sqrt_sq_add_one (a := 1) le_rfl n
    norm_num at h1; omega
  have hco_swap : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 3) *
        nearestIntDist ((q : ℝ) * Real.sqrt 2) := by
    intro q hqN hq1
    linarith [hco q hqN hq1,
      show (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) *
          nearestIntDist ((q : ℝ) * Real.sqrt 3) =
        (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 3) *
          nearestIntDist ((q : ℝ) * Real.sqrt 2) by ring]
  obtain ⟨q, hq1, hvm, hv0, hwm, hw0, hpoly⟩ :=
    bad_dual_ostrowski_polynomial_joint_prefix_bound hirr3 hirr2 (M := 2) hM2
      hη₀ hco_swap V W hv hw
  have h972 : (108 : ℝ) * (((2 : ℕ) : ℝ) + 1) ^ 2 = 972 := by norm_num
  rw [h972] at hpoly
  exact ⟨q, hq1, hwm, hw0, hvm, hv0, hpoly⟩

end TruthMines.LittlewoodConjecture
