/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.FiveDimModeSplitDichotomy

/-!
# Complete Three-Tier `S³` Mode-Dependent Carleman Phase Diagram (`4 a b` / `16 a b` / `36 a b`)

Completes the exact multi-parameter spin-ratio classification of `C^∞`-admissible (uniformly
bounded, finite-order Hadamard-quotient compatible) mode-dependent radial Carleman schedules on 5D
pure-vacuum extremal Myers–Perry (`S³`) horizons across all three harmonic decomposition tiers:

1. **Tier 1 — Canonical `T²`-Fourier Schedules `τ_mode : ℤ → ℤ → ℝ`
   (`t2_fourier_subadditive_unequal_spin_universal_no_go`)**:
   On a general `C^∞` 5D horizon collar lacking hidden Killing–Yano meridian separability off `H`,
   only the `T²`-Fourier projectors `Π_{m₁, m₂}` commute with the `T²`-averaged wave operator
   `□_{ḡ}`. Because all meridian harmonics `k_j = |m₁| + |m₂| + 2 j` (`j ∈ ℕ`) share `(m₁, m₂)`,
   their resonant intervals fuse into a solid quadratic block up to `O(|a - b|² n² / (a b q₀))`,
   proving that for **every** unequal spin `0 < a ≠ b` (`(a + b)² > 4 a b`), **no** bounded
   `ℤ²`-subadditive `T²`-Fourier schedule avoids resonance above `τ_crit(a, b, q₀)`.
2. **Tier 2 — Total-`S³`-Degree Schedules `τ_mode : ℕ → ℝ`
   (in `FiveDimModeSplitDichotomy.lean`)**:
   Sharp phase transition at `(a + b)² = 16 a b` (`α = 1`, `7 - 4√3 < a/b < 7 + 4√3`).
3. **Tier 3 — Joint 3-Quantum-Number `(S³, T²)` Schedules `τ_mode : ℕ → ℤ → ℤ → ℝ`
   (`joint_s3_t2_subadditive_schedule_under_36ab` &
    `joint_s3_t2_subadditive_spin_ratio_36ab_obstruction`)**:
   * **Positive Construction (`(a + b)² < 36 a b`)**: The explicit bounded piecewise-linear schedule
     `jointS3T2Schedule M k m₁ m₂` achieves strict Banach-algebra subadditivity with uniform gap
     `1/4` across **all** `(S³, T²)` Clebsch–Gordan triads (`|k₁ - k₂| ≤ k₃ ≤ k₁ + k₂` and
     `(m₁''', m₂''') = (m₁' + m₁'', m₂' + m₂'')`) while avoiding the Hörmander resonant ring across
     every `(k, m₁, m₂)` throughout `(a + b)² < 36 a b` (`17 - 12√2 < a/b < 17 + 12√2`), strictly
     surpassing the `(a + b)² = 16 a b` pure-degree barrier.
   * **Sharpness (`36 a b < (a + b)²`)**: Whenever `36 a b < (a + b)²`, the anti-diagonal
     Clebsch–Gordan triad `(4 N₀ + 2, ±(4 N₀ + 2), 0) ⊗ (2 N₀ + 2, ∓(2 N₀ + 2), 0) → (2 N₀, ±2 N₀, 0)`
     at the last non-subresonant index `N₀` defeats **every** bounded `(S³, T²)`-subadditive
     schedule above `τ_crit(a, b, q₀)`.
-/

@[expose] public section

noncomputable section

open Classical Real Set

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Combinatorial Last-False Lemma & `(S³, T²)` Harmonic Selection Rules -/

private lemma exists_last_false_of_eventually_true
    {P : ℕ → Prop} {B : ℕ} (h1 : ¬ P 1) (hB : ∀ n : ℕ, B < n → P n) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ¬ P N₀ ∧ ∀ n : ℕ, N₀ < n → P n := by
  induction B with
  | zero =>
    exfalso
    exact h1 (hB 1 (by omega))
  | succ m ih =>
    by_cases hpm : P (m + 1)
    · refine ih fun n hn => ?_
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hgt
      · exact hpm
      · exact hB n hgt
    · exact ⟨m + 1, by omega, hpm, hB⟩

/-- Selection rule for a non-constant spherical harmonic `Y_{k, m₁, m₂}` on `S³` carrying `T²`
weights `(m₁, m₂) ∈ ℤ²` and total `S³` degree `k ≥ 1` (`-Δ_{S³} Y = k(k + 2) Y`):
`|m₁| + |m₂| ≤ k` and `k - (|m₁| + |m₂|)` is even. -/
def isValidS3T2Mode (k : ℕ) (m₁ m₂ : ℤ) : Prop :=
  1 ≤ k ∧ m₁.natAbs + m₂.natAbs ≤ k ∧ Even (k - (m₁.natAbs + m₂.natAbs))

lemma isValidS3T2Mode_even_antidiag (n : ℕ) (hn : 1 ≤ n) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    isValidS3T2Mode (2 * n) (s * (2 * (n : ℤ))) 0 := by
  have hs_abs : (s * (2 * (n : ℤ))).natAbs = 2 * n := by
    rcases hs with rfl | rfl <;> omega
  refine ⟨by omega, ?_, ?_⟩
  · simp [hs_abs]
  · simp [hs_abs]

/-! ### 2. Tier 1: Universal `T²`-Fourier Subadditive No-Go for All Unequal Spins (`a ≠ b`) -/

private lemma t2_fourier_antidiag_contradiction
    {a b q₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hq₀ : 0 < q₀)
    {τ_mode : ℤ → ℤ → ℝ} {N₀ : ℕ} {s : ℤ}
    (hN₀_ge1 : 1 ≤ N₀)
    (hs : s = 1 ∨ s = -1)
    (hβN₀ : 14 * (4 * a * b) < (a - b) ^ 2 * (N₀ : ℝ))
    (hlo : (2 * (N₀ : ℝ) + 1) / (2 * q₀) ≤ τ_mode (s * (N₀ : ℤ)) (-s * (N₀ : ℤ)))
    (hhi1 : τ_mode (s * (2 * (N₀ : ℤ) + 1)) (-s * (2 * (N₀ : ℤ) + 1)) <
      (2 * (2 * (N₀ : ℝ) + 1) + 1) / (2 * q₀))
    (hhi2 : τ_mode (-s * ((N₀ : ℤ) + 1)) (s * ((N₀ : ℤ) + 1)) <
      (2 * ((N₀ : ℝ) + 1) + 1) / (2 * q₀))
    (hsub : ∀ m₁' m₂' m₁'' m₂'' : ℤ,
      (m₁' ≠ 0 ∨ m₂' ≠ 0) → (m₁'' ≠ 0 ∨ m₂'' ≠ 0) →
      (m₁' + m₁'' ≠ 0 ∨ m₂' + m₂'' ≠ 0) →
        τ_mode (m₁' + m₁'') (m₂' + m₂'') ≤ τ_mode m₁' m₂' + τ_mode m₁'' m₂'')
    (hres : ∀ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) → ∀ j : ℕ,
      let k : ℕ := m₁.natAbs + m₂.natAbs + 2 * j
      τ_mode m₁ m₂ < ((k : ℝ) + 1) / (2 * q₀) ∨
        Real.sqrt (4 * a * b * ((k : ℝ) + 1) ^ 2 +
            (a - b) ^ 2 * ((m₁ : ℝ) - (m₂ : ℝ)) ^ 2) /
          (4 * Real.sqrt (a * b) * q₀) < τ_mode m₁ m₂) :
    False := by
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hsqrt_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr hab_pos
  have hsqrt_sq : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt hab_pos.le
  have h2q₀_pos : 0 < 2 * q₀ := by positivity
  let m₁_0 : ℤ := s * (N₀ : ℤ)
  let m₂_0 : ℤ := -s * (N₀ : ℤ)
  let m₁_a : ℤ := s * (2 * (N₀ : ℤ) + 1)
  let m₂_a : ℤ := -s * (2 * (N₀ : ℤ) + 1)
  let m₁_b : ℤ := -s * ((N₀ : ℤ) + 1)
  let m₂_b : ℤ := s * ((N₀ : ℤ) + 1)
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
  have hm0_ne : m₁_0 ≠ 0 ∨ m₂_0 ≠ 0 := Or.inl (mul_ne_zero hs_ne (by omega))
  have hma_ne : m₁_a ≠ 0 ∨ m₂_a ≠ 0 := Or.inl (mul_ne_zero hs_ne (by omega))
  have hmb_ne : m₁_b ≠ 0 ∨ m₂_b ≠ 0 := Or.inl (mul_ne_zero (neg_ne_zero.mpr hs_ne) (by omega))
  have hsum1 : m₁_a + m₁_b = m₁_0 := by dsimp [m₁_a, m₁_b, m₁_0]; ring
  have hsum2 : m₂_a + m₂_b = m₂_0 := by dsimp [m₂_a, m₂_b, m₂_0]; ring
  have hsum_ne : m₁_a + m₁_b ≠ 0 ∨ m₂_a + m₂_b ≠ 0 := by rw [hsum1, hsum2]; exact hm0_ne
  have hτ_ub_div : τ_mode m₁_0 m₂_0 < (6 * (N₀ : ℝ) + 6) / (2 * q₀) := by
    have h1 := hsub m₁_a m₂_a m₁_b m₂_b hma_ne hmb_ne hsum_ne
    rw [hsum1, hsum2] at h1
    have h2 : (2 * (2 * (N₀ : ℝ) + 1) + 1) / (2 * q₀) + (2 * ((N₀ : ℝ) + 1) + 1) / (2 * q₀) =
        (6 * (N₀ : ℝ) + 6) / (2 * q₀) := by
      field_simp [h2q₀_pos.ne']; ring
    linarith
  let X : ℝ := 2 * q₀ * τ_mode m₁_0 m₂_0
  have hX_lo : 2 * (N₀ : ℝ) + 1 ≤ X := by
    dsimp [X]
    have := (div_le_iff₀ h2q₀_pos).mp hlo
    linarith
  have hX_hi : X < 6 * (N₀ : ℝ) + 6 := by
    dsimp [X]
    have := (lt_div_iff₀ h2q₀_pos).mp hτ_ub_div
    linarith
  let J : ℕ := Nat.floor ((X - (2 * (N₀ : ℝ) + 1)) / 2)
  have hhalf_nn : 0 ≤ (X - (2 * (N₀ : ℝ) + 1)) / 2 := by linarith
  have hJ_le : (J : ℝ) ≤ (X - (2 * (N₀ : ℝ) + 1)) / 2 := Nat.floor_le hhalf_nn
  have hJ_gt : (X - (2 * (N₀ : ℝ) + 1)) / 2 < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_abs_sum : m₁_0.natAbs + m₂_0.natAbs = 2 * N₀ := by
    dsimp [m₁_0, m₂_0]
    rcases hs with rfl | rfl <;> omega
  have hm_diff_sq : ((m₁_0 : ℝ) - (m₂_0 : ℝ)) ^ 2 = 4 * (N₀ : ℝ) ^ 2 := by
    dsimp [m₁_0, m₂_0]
    rcases hs with rfl | rfl <;> push_cast <;> ring
  let kJ : ℝ := 2 * (N₀ : ℝ) + 2 * (J : ℝ)
  have hkJ1_le_X : kJ + 1 ≤ X := by dsimp [kJ]; linarith
  have hX_lt_kJ3 : X < kJ + 3 := by dsimp [kJ]; linarith
  have hk_cast : (((m₁_0.natAbs + m₂_0.natAbs + 2 * J : ℕ) : ℝ)) = kJ := by
    rw [hm_abs_sum]; dsimp [kJ]; push_cast; ring
  rcases hres m₁_0 m₂_0 hm0_ne J with hbelow | habove
  · rw [hk_cast] at hbelow
    have := (lt_div_iff₀ h2q₀_pos).mp hbelow
    linarith
  · rw [hk_cast, hm_diff_sq] at habove
    have h4sqrtq_pos : 0 < 4 * Real.sqrt (a * b) * q₀ := by positivity
    have hmul_gt :
        Real.sqrt (4 * a * b * (kJ + 1) ^ 2 + (a - b) ^ 2 * (4 * (N₀ : ℝ) ^ 2)) <
          2 * Real.sqrt (a * b) * X := by
      have h1 := (div_lt_iff₀ h4sqrtq_pos).mp habove
      have hid : τ_mode m₁_0 m₂_0 * (4 * Real.sqrt (a * b) * q₀) =
          2 * Real.sqrt (a * b) * X := by dsimp [X]; ring
      linarith
    have hrad_nn : 0 ≤ 4 * a * b * (kJ + 1) ^ 2 + (a - b) ^ 2 * (4 * (N₀ : ℝ) ^ 2) := by
      positivity
    have hsq_lt :
        4 * a * b * (kJ + 1) ^ 2 + (a - b) ^ 2 * (4 * (N₀ : ℝ) ^ 2) <
          4 * a * b * X ^ 2 := by
      have hlhs_nn : 0 ≤ Real.sqrt (4 * a * b * (kJ + 1) ^ 2 + (a - b) ^ 2 * (4 * (N₀ : ℝ) ^ 2)) :=
        Real.sqrt_nonneg _
      have h1 := pow_lt_pow_left₀ hmul_gt hlhs_nn (by decide : 2 ≠ 0)
      rw [Real.sq_sqrt hrad_nn] at h1
      have hrhs : (2 * Real.sqrt (a * b) * X) ^ 2 = 4 * a * b * X ^ 2 := by
        calc
          (2 * Real.sqrt (a * b) * X) ^ 2 = 4 * (Real.sqrt (a * b)) ^ 2 * X ^ 2 := by ring
          _ = 4 * a * b * X ^ 2 := by rw [hsqrt_sq]; ring
      linarith
    have hX_pos : 0 < X := by
      have : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
      linarith
    have hX2_lt : X ^ 2 < (kJ + 3) ^ 2 :=
      pow_lt_pow_left₀ hX_lt_kJ3 hX_pos.le (by decide)
    have h4ab_X2 : 4 * a * b * X ^ 2 < 4 * a * b * (kJ + 3) ^ 2 :=
      mul_lt_mul_of_pos_left hX2_lt (by positivity)
    have hkJ_lt : kJ + 1 < 6 * (N₀ : ℝ) + 6 := by linarith
    have hdiff_lt :
        (a - b) ^ 2 * (4 * (N₀ : ℝ) ^ 2) < 4 * a * b * (24 * (N₀ : ℝ) + 28) := by
      have hid : (kJ + 3) ^ 2 - (kJ + 1) ^ 2 = 4 * (kJ + 1) + 4 := by ring
      nlinarith [hsq_lt, h4ab_X2, hkJ_lt, hab_pos]
    have hN₀_ge1_real : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
    nlinarith [hβN₀, hdiff_lt, hN₀_ge1_real, hab_pos]

/-- **Tier 1 (`T²`-Fourier Mode-Weight Universal Unequal-Spin Obstruction)**:
Whenever `0 < a`, `0 < b`, `a ≠ b` (`(a + b)² > 4 a b`, **arbitrary** unequal spin ratio on 5D
extremal Myers–Perry `S³`), and `0 < q₀`, there exists an explicit threshold `τ_crit > 0` such that
**no** bounded (`C^∞`-Hadamard admissible), `ℤ²`-convolution-subadditive pure `T²`-Fourier weight
schedule `τ_mode : ℤ → ℤ → ℝ` (`τ_mode ≥ τ_crit` on `ℤ² \ {(0, 0)}`) can avoid all `S³` meridian
harmonic resonant intervals `k_j = |m₁| + |m₂| + 2 j` (`j ∈ ℕ`) over every `(m₁, m₂) ≠ (0, 0)`. -/
theorem t2_fourier_subadditive_unequal_spin_universal_no_go
    {a b q₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hab_ne : a ≠ b) (hq₀ : 0 < q₀) :
    ∃ τ_crit : ℝ, 0 < τ_crit ∧
      ¬ ∃ τ_mode : ℤ → ℤ → ℝ,
          (∀ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) → τ_crit ≤ τ_mode m₁ m₂) ∧
          (∃ M : ℝ, ∀ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) → τ_mode m₁ m₂ ≤ M) ∧
          (∀ m₁' m₂' m₁'' m₂'' : ℤ,
            (m₁' ≠ 0 ∨ m₂' ≠ 0) → (m₁'' ≠ 0 ∨ m₂'' ≠ 0) →
            (m₁' + m₁'' ≠ 0 ∨ m₂' + m₂'' ≠ 0) →
              τ_mode (m₁' + m₁'') (m₂' + m₂'') ≤ τ_mode m₁' m₂' + τ_mode m₁'' m₂'') ∧
          (∀ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) → ∀ j : ℕ,
            let k : ℕ := m₁.natAbs + m₂.natAbs + 2 * j
            τ_mode m₁ m₂ < ((k : ℝ) + 1) / (2 * q₀) ∨
              Real.sqrt (4 * a * b * ((k : ℝ) + 1) ^ 2 +
                  (a - b) ^ 2 * ((m₁ : ℝ) - (m₂ : ℝ)) ^ 2) /
                (4 * Real.sqrt (a * b) * q₀) < τ_mode m₁ m₂) := by
  have hab_diff_pos : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab_ne)
  have h4ab_pos : 0 < 4 * a * b := by positivity
  have h2q₀_pos : 0 < 2 * q₀ := by positivity
  let K : ℕ := Nat.floor (14 * (4 * a * b) / (a - b) ^ 2) + 2
  let τ_crit : ℝ := ((K : ℝ) + 1) / q₀
  have hK_ge2 : 2 ≤ K := by dsimp [K]; omega
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hτ_crit_pos : 0 < τ_crit := by dsimp [τ_crit]; positivity
  refine ⟨τ_crit, hτ_crit_pos, ?_⟩
  rintro ⟨τ_mode, hlo_all, ⟨M, hM_all⟩, hsub, hres⟩
  let P : ℕ → Prop := fun n =>
    τ_mode (n : ℤ) (-(n : ℤ)) < (2 * (n : ℝ) + 1) / (2 * q₀) ∧
      τ_mode (-(n : ℤ)) (n : ℤ) < (2 * (n : ℝ) + 1) / (2 * q₀)
  have hnot_le_K : ∀ n : ℕ, 1 ≤ n → n ≤ K → ¬ P n := by
    intro n hn1 hnK hPn
    have hn_ne : ((n : ℤ) ≠ 0 ∨ (-(n : ℤ)) ≠ 0) := Or.inl (by omega)
    have hτ_ge := hlo_all (n : ℤ) (-(n : ℤ)) hn_ne
    have hn_le_real : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hnK
    have hbound : (2 * (n : ℝ) + 1) / (2 * q₀) < τ_crit := by
      dsimp [τ_crit]
      rw [div_lt_div_iff₀ h2q₀_pos hq₀]
      nlinarith
    linarith [hPn.1]
  let B : ℕ := Nat.floor (q₀ * max M 0) + 1
  have hP_above_B : ∀ n : ℕ, B < n → P n := by
    intro n hnB
    have hn1 : 1 ≤ n := by omega
    have hB_gt : q₀ * max M 0 < (B : ℝ) := by
      dsimp [B]
      have := Nat.lt_floor_add_one (q₀ * max M 0)
      push_cast
      linarith
    have hn_gt : q₀ * M < (n : ℝ) := by
      have h1 : M ≤ max M 0 := le_max_left M 0
      have h2 : q₀ * M ≤ q₀ * max M 0 := mul_le_mul_of_nonneg_left h1 hq₀.le
      have h3 : (B : ℝ) < (n : ℝ) := by exact_mod_cast hnB
      linarith
    have hlt_frac : M < (2 * (n : ℝ) + 1) / (2 * q₀) := by
      rw [lt_div_iff₀ h2q₀_pos]
      linarith
    refine ⟨?_, ?_⟩
    · exact lt_of_le_of_lt (hM_all (n : ℤ) (-(n : ℤ)) (Or.inl (by omega))) hlt_frac
    · exact lt_of_le_of_lt (hM_all (-(n : ℤ)) (n : ℤ) (Or.inl (by omega))) hlt_frac
  obtain ⟨N₀, hN₀_ge1, hnotP_N₀, hP_gt_N₀⟩ :=
    exists_last_false_of_eventually_true (hnot_le_K 1 le_rfl (by omega)) hP_above_B
  have hK_le_N₀ : K ≤ N₀ := by
    by_contra hlt
    have hlt' : N₀ < K := Nat.lt_of_not_le hlt
    exact hnot_le_K K (by omega) le_rfl (hP_gt_N₀ K hlt')
  have hβN₀ : 14 * (4 * a * b) < (a - b) ^ 2 * (N₀ : ℝ) := by
    have hfl : 14 * (4 * a * b) / (a - b) ^ 2 < (K : ℝ) := by
      dsimp [K]
      have := Nat.lt_floor_add_one (14 * (4 * a * b) / (a - b) ^ 2)
      push_cast
      linarith
    have hK_real : (K : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hK_le_N₀
    have hlt_N₀ : 14 * (4 * a * b) / (a - b) ^ 2 < (N₀ : ℝ) := lt_of_lt_of_le hfl hK_real
    have := (div_lt_iff₀ hab_diff_pos).mp hlt_N₀
    linarith
  obtain ⟨hP1_a, hP1_b⟩ := hP_gt_N₀ (2 * N₀ + 1) (by omega)
  obtain ⟨hP2_a, hP2_b⟩ := hP_gt_N₀ (N₀ + 1) (by omega)
  by_cases hcase : (2 * (N₀ : ℝ) + 1) / (2 * q₀) ≤ τ_mode (N₀ : ℤ) (-(N₀ : ℤ))
  · exact t2_fourier_antidiag_contradiction ha hb hq₀ hN₀_ge1 (s := 1) (Or.inl rfl) hβN₀
      (by simpa using hcase)
      (by convert hP1_a using 2 <;> push_cast <;> ring)
      (by convert hP2_b using 2 <;> push_cast <;> ring)
      hsub hres
  · have hcase2 : (2 * (N₀ : ℝ) + 1) / (2 * q₀) ≤ τ_mode (-(N₀ : ℤ)) (N₀ : ℤ) := by
      by_contra hlt2
      exact hnotP_N₀ ⟨lt_of_not_ge hcase, lt_of_not_ge hlt2⟩
    exact t2_fourier_antidiag_contradiction ha hb hq₀ hN₀_ge1 (s := -1) (Or.inr rfl) hβN₀
      (by simpa using hcase2)
      (by convert hP1_b using 2 <;> push_cast <;> ring)
      (by convert hP2_a using 2 <;> push_cast <;> ring)
      hsub hres

/-! ### 3. Tier 3 (Positive): Joint `(S³, T²)` 3-Quantum-Number Subadditive Schedule (`(a + b)² < 36 a b`) -/

/-- Explicit `C^∞`-admissible (uniformly bounded) piecewise-linear 3-quantum-number `(S³, T²)`
Carleman weight schedule `τ_mode(k, m₁, m₂)` resolving the unequal-spin Myers–Perry resonant ring
throughout `(a + b)² < 36 a b` (`17 - 12√2 < a/b < 17 + 12√2`). -/
def jointS3T2Schedule (M : ℕ) (k : ℕ) (m₁ m₂ : ℤ) : ℝ :=
  if k + (m₁ - m₂).natAbs < M then
    ((M : ℝ) + 1 / 2 + (((m₁ - m₂).natAbs : ℕ) : ℝ)) / 2
  else
    min ((k : ℝ) + 1 / 2) (M : ℝ) / 2

lemma jointS3T2Schedule_subadditive_gap
    {M k₁ k₂ k₃ : ℕ} {m₁' m₂' m₁'' m₂'' : ℤ}
    (hM : 4 ≤ M)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (hd₁ : (m₁' - m₂').natAbs ≤ k₁)
    (hd₂ : (m₁'' - m₂'').natAbs ≤ k₂)
    (hd₃ : ((m₁' + m₁'') - (m₂' + m₂'')).natAbs ≤ k₃)
    (hk_sum : k₃ ≤ k₁ + k₂) :
    jointS3T2Schedule M k₃ (m₁' + m₁'') (m₂' + m₂'') + 1 / 4 ≤
      jointS3T2Schedule M k₁ m₁' m₂' + jointS3T2Schedule M k₂ m₁'' m₂'' := by
  let s₁ : ℤ := m₁' - m₂'
  let s₂ : ℤ := m₁'' - m₂''
  have hs₃_eq : (m₁' + m₁'') - (m₂' + m₂'') = s₁ + s₂ := by dsimp [s₁, s₂]; ring
  let d₁ : ℕ := s₁.natAbs
  let d₂ : ℕ := s₂.natAbs
  let d₃ : ℕ := (s₁ + s₂).natAbs
  have hd_tri : d₃ ≤ d₁ + d₂ ∧ d₁ ≤ d₃ + d₂ ∧ d₂ ≤ d₃ + d₁ := by
    dsimp [d₁, d₂, d₃]; omega
  have hd_exact : d₃ = d₁ + d₂ ∨ d₁ = d₃ + d₂ ∨ d₂ = d₃ + d₁ := by
    dsimp [d₁, d₂, d₃]; omega
  unfold jointS3T2Schedule
  rw [hs₃_eq]
  change (if k₃ + d₃ < M then ((M : ℝ) + 1 / 2 + (d₃ : ℝ)) / 2
      else min ((k₃ : ℝ) + 1 / 2) (M : ℝ) / 2) + 1 / 4 ≤
    (if k₁ + d₁ < M then ((M : ℝ) + 1 / 2 + (d₁ : ℝ)) / 2
      else min ((k₁ : ℝ) + 1 / 2) (M : ℝ) / 2) +
    (if k₂ + d₂ < M then ((M : ℝ) + 1 / 2 + (d₂ : ℝ)) / 2
      else min ((k₂ : ℝ) + 1 / 2) (M : ℝ) / 2)
  have hd₁_le : d₁ ≤ k₁ := hd₁
  have hd₂_le : d₂ ≤ k₂ := hd₂
  have hd₃_le : d₃ ≤ k₃ := by simpa only [d₃, hs₃_eq] using hd₃
  have hM_real : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hk₁_real : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
  have hk₂_real : (1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₂
  have hk₃_real : (1 : ℝ) ≤ (k₃ : ℝ) := by exact_mod_cast hk₃
  have hd₁_real : (d₁ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hd₁_le
  have hd₂_real : (d₂ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hd₂_le
  have hd₃_real : (d₃ : ℝ) ≤ (k₃ : ℝ) := by exact_mod_cast hd₃_le
  have hk_sum_real : (k₃ : ℝ) ≤ (k₁ : ℝ) + (k₂ : ℝ) := by exact_mod_cast hk_sum
  have hd_tri1 : (d₃ : ℝ) ≤ (d₁ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hd_tri.1
  split_ifs with h3 h1 h2 h2'
  · -- A, A -> A:
    have h2d3 : 2 * d₃ < M := by omega
    have h2d3_real : 2 * (d₃ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2d3
    have hd1_nn : (0 : ℝ) ≤ (d₁ : ℝ) := Nat.cast_nonneg d₁
    have hd2_nn : (0 : ℝ) ≤ (d₂ : ℝ) := Nat.cast_nonneg d₂
    linarith
  · -- A, B -> A:
    have h2d3 : 2 * d₃ < M := by omega
    have h2d3_real : 2 * (d₃ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2d3
    have hd1_nn : (0 : ℝ) ≤ (d₁ : ℝ) := Nat.cast_nonneg d₁
    by_cases hk2M : (k₂ : ℝ) + 1 / 2 ≤ (M : ℝ)
    · rw [min_eq_left hk2M]; linarith
    · rw [min_eq_right (le_of_not_ge hk2M)]; linarith
  · -- B, A -> A:
    have h2d3 : 2 * d₃ < M := by omega
    have h2d3_real : 2 * (d₃ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2d3
    have hd2_nn : (0 : ℝ) ≤ (d₂ : ℝ) := Nat.cast_nonneg d₂
    by_cases hk1M : (k₁ : ℝ) + 1 / 2 ≤ (M : ℝ)
    · rw [min_eq_left hk1M]; linarith
    · rw [min_eq_right (le_of_not_ge hk1M)]; linarith
  · -- B, B -> A:
    have hk1d1 : M ≤ k₁ + d₁ := Nat.le_of_not_lt h1
    have hk2d2 : M ≤ k₂ + d₂ := Nat.le_of_not_lt h2'
    have h2d3 : 2 * d₃ < M := by omega
    have hk1d1_r : (M : ℝ) ≤ (k₁ : ℝ) + (d₁ : ℝ) := by exact_mod_cast hk1d1
    have hk2d2_r : (M : ℝ) ≤ (k₂ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hk2d2
    have h2d3_r : 2 * (d₃ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2d3
    by_cases hk1M : (k₁ : ℝ) + 1 / 2 ≤ (M : ℝ) <;> by_cases hk2M : (k₂ : ℝ) + 1 / 2 ≤ (M : ℝ)
    · rw [min_eq_left hk1M, min_eq_left hk2M]
      rcases hd_exact with hsame | hopp1 | hopp2
      · have hsame_r : (d₃ : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hsame
        linarith
      · have hopp1_r : (d₁ : ℝ) = (d₃ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hopp1
        linarith
      · have hopp2_r : (d₂ : ℝ) = (d₃ : ℝ) + (d₁ : ℝ) := by exact_mod_cast hopp2
        linarith
    · rw [min_eq_left hk1M, min_eq_right (le_of_not_ge hk2M)]
      linarith
    · rw [min_eq_right (le_of_not_ge hk1M), min_eq_left hk2M]
      linarith
    · rw [min_eq_right (le_of_not_ge hk1M), min_eq_right (le_of_not_ge hk2M)]
      linarith
  · -- A, A -> B:
    have hmin_le : min ((k₃ : ℝ) + 1 / 2) (M : ℝ) ≤ (M : ℝ) := min_le_right _ _
    have hd1_nn : (0 : ℝ) ≤ (d₁ : ℝ) := Nat.cast_nonneg d₁
    have hd2_nn : (0 : ℝ) ≤ (d₂ : ℝ) := Nat.cast_nonneg d₂
    linarith
  · -- A, B -> B:
    have hmin_le : min ((k₃ : ℝ) + 1 / 2) (M : ℝ) ≤ (M : ℝ) := min_le_right _ _
    have hd1_nn : (0 : ℝ) ≤ (d₁ : ℝ) := Nat.cast_nonneg d₁
    have hmin2_ge : (1 : ℝ) ≤ min ((k₂ : ℝ) + 1 / 2) (M : ℝ) := le_min (by linarith) (by linarith)
    linarith
  · -- B, A -> B:
    have hmin_le : min ((k₃ : ℝ) + 1 / 2) (M : ℝ) ≤ (M : ℝ) := min_le_right _ _
    have hd2_nn : (0 : ℝ) ≤ (d₂ : ℝ) := Nat.cast_nonneg d₂
    have hmin1_ge : (1 : ℝ) ≤ min ((k₁ : ℝ) + 1 / 2) (M : ℝ) := le_min (by linarith) (by linarith)
    linarith
  · -- B, B -> B:
    by_cases hk1M : (k₁ : ℝ) + 1 / 2 ≤ (M : ℝ) <;> by_cases hk2M : (k₂ : ℝ) + 1 / 2 ≤ (M : ℝ)
    · rw [min_eq_left hk1M, min_eq_left hk2M]
      have hmin_le : min ((k₃ : ℝ) + 1 / 2) (M : ℝ) ≤ (k₃ : ℝ) + 1 / 2 := min_le_left _ _
      linarith
    · rw [min_eq_left hk1M, min_eq_right (le_of_not_ge hk2M)]
      have hmin_le : min ((k₃ : ℝ) + 1 / 2) (M : ℝ) ≤ (M : ℝ) := min_le_right _ _
      linarith
    · rw [min_eq_right (le_of_not_ge hk1M), min_eq_left hk2M]
      have hmin_le : min ((k₃ : ℝ) + 1 / 2) (M : ℝ) ≤ (M : ℝ) := min_le_right _ _
      linarith
    · rw [min_eq_right (le_of_not_ge hk1M), min_eq_right (le_of_not_ge hk2M)]
      have hmin_le : min ((k₃ : ℝ) + 1 / 2) (M : ℝ) ≤ (M : ℝ) := min_le_right _ _
      linarith

private lemma mpExtRadialCarlemanWeff_complete_sq'
    {a b du τ q k m₁ m₂ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hdu : du ≠ 0) :
    4 * du ^ 2 * mpExtRadialCarlemanWeff a b du τ q k m₁ m₂ =
      -(2 * a * b * (a + b) * (m₁ + m₂) + (a - b) * (m₁ - m₂) * du) ^ 2 / (4 * a * b) -
        (4 * τ ^ 2 * q ^ 2 - (k + 1) ^ 2 - (a - b) ^ 2 * (m₁ - m₂) ^ 2 / (4 * a * b)) * du ^ 2 := by
  unfold mpExtRadialCarlemanWeff
  field_simp [ha, hb, hdu]
  ring

private lemma mpExtRadialCarlemanWeff_deriv_add_id'
    {a b du τ q k m₁ m₂ : ℝ} (hdu : du ≠ 0) :
    (2 * a * b * (a + b) ^ 2 * (m₁ + m₂) ^ 2 / du ^ 2 +
      (a ^ 2 - b ^ 2) * (m₁ ^ 2 - m₂ ^ 2) / du) / 4 +
      mpExtRadialCarlemanWeff a b du τ q k m₁ m₂ =
    (((k + 1) ^ 2 - 4 * τ ^ 2 * q ^ 2) +
      a * b * (a + b) ^ 2 * (m₁ + m₂) ^ 2 / du ^ 2) / 4 := by
  unfold mpExtRadialCarlemanWeff
  field_simp [hdu]
  ring

private lemma mpExt_weff_neg_of_4ab_sq_gt
    {a b du τ q k m₁ m₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdu : 0 < du)
    (hgt : 4 * a * b * (k + 1) ^ 2 + (a - b) ^ 2 * (m₁ - m₂) ^ 2 <
      4 * a * b * (4 * τ ^ 2 * q ^ 2)) :
    mpExtRadialCarlemanWeff a b du τ q k m₁ m₂ < 0 := by
  have h4ab_pos : 0 < 4 * a * b := by positivity
  have hid := mpExtRadialCarlemanWeff_complete_sq' (a := a) (b := b) (du := du)
    (τ := τ) (q := q) (k := k) (m₁ := m₁) (m₂ := m₂) ha.ne' hb.ne' hdu.ne'
  have hdiv := (div_lt_iff₀ h4ab_pos).mpr (show
    (a - b) ^ 2 * (m₁ - m₂) ^ 2 < (4 * τ ^ 2 * q ^ 2 - (k + 1) ^ 2) * (4 * a * b) by linarith)
  have hcore_pos : 0 < 4 * τ ^ 2 * q ^ 2 - (k + 1) ^ 2 - (a - b) ^ 2 * (m₁ - m₂) ^ 2 / (4 * a * b) := by
    linarith
  have hrem_pos :
      0 < (4 * τ ^ 2 * q ^ 2 - (k + 1) ^ 2 - (a - b) ^ 2 * (m₁ - m₂) ^ 2 / (4 * a * b)) * du ^ 2 :=
    mul_pos hcore_pos (sq_pos_of_pos hdu)
  have hsq_nonpos :
      -(2 * a * b * (a + b) * (m₁ + m₂) + (a - b) * (m₁ - m₂) * du) ^ 2 / (4 * a * b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) h4ab_pos.le
  have hprod_neg : 4 * du ^ 2 * mpExtRadialCarlemanWeff a b du τ q k m₁ m₂ < 0 := by
    rw [hid]; linarith
  by_contra hge
  have hnn : 0 ≤ 4 * du ^ 2 * mpExtRadialCarlemanWeff a b du τ q k m₁ m₂ :=
    mul_nonneg (by positivity) (le_of_not_gt hge)
  linarith

private lemma mpExt_bracket_pos_of_2tau_le
    {a b du τ q qp k m₁ m₂ : ℝ}
    (_ha : 0 < a) (_hb : 0 < b) (hdu : 0 < du)
    (hτ : 0 < τ) (hq_pos : 0 < q) (hq_lt1 : q < 1) (hqp_neg : qp < 0)
    (h2τ : 2 * τ ≤ k + 1 / 2) :
    ∀ ξ_t : ℝ,
      mpExtRadialSymbolRe a b du τ q k m₁ m₂ ξ_t = 0 →
      mpExtRadialSymbolIm τ q ξ_t = 0 →
        0 < mpExtRadialHormanderBracket a b du τ q qp m₁ m₂ ξ_t := by
  intro ξ_t hRe hIm
  unfold mpExtRadialSymbolIm at hIm
  have hξ0 : ξ_t = 0 := (mul_eq_zero.mp hIm).resolve_left (by positivity)
  unfold mpExtRadialSymbolRe at hRe
  rw [hξ0] at hRe
  have hW0 : mpExtRadialCarlemanWeff a b du τ q k m₁ m₂ = 0 := by linarith
  have h2τq : 2 * τ * q < k + 1 := by
    have h1 : 2 * τ * q < 2 * τ * 1 := mul_lt_mul_of_pos_left hq_lt1 (by positivity)
    linarith
  have hpos : 0 < 2 * τ * q := by positivity
  have hsq := pow_lt_pow_left₀ h2τq hpos.le (by decide : 2 ≠ 0)
  have hSdiff_pos : 0 < (k + 1) ^ 2 - 4 * τ ^ 2 * q ^ 2 := by
    linarith [show (2 * τ * q) ^ 2 = 4 * τ ^ 2 * q ^ 2 by ring]
  have hrad_id := mpExtRadialCarlemanWeff_deriv_add_id' (a := a) (b := b)
    (τ := τ) (q := q) (k := k) (m₁ := m₁) (m₂ := m₂) hdu.ne'
  rw [hW0, add_zero] at hrad_id
  have hC_nn : 0 ≤ a * b * (a + b) ^ 2 * (m₁ + m₂) ^ 2 / du ^ 2 := by positivity
  have hrad_pos :
      0 < (2 * a * b * (a + b) ^ 2 * (m₁ + m₂) ^ 2 / du ^ 2 +
        (a ^ 2 - b ^ 2) * (m₁ ^ 2 - m₂ ^ 2) / du) / 4 := by
    rw [hrad_id]; linarith
  have hqqp_pos : 0 < -2 * τ ^ 2 * q * qp := by
    have h1 : 0 < 2 * τ ^ 2 * q := by positivity
    have h2 : 0 < -qp := neg_pos.mpr hqp_neg
    linarith [mul_pos h1 h2]
  have hWp_pos : 0 < mpExtRadialCarlemanWeffDerivT a b du τ q qp m₁ m₂ := by
    unfold mpExtRadialCarlemanWeffDerivT; linarith
  unfold mpExtRadialHormanderBracket
  rw [hξ0]
  have h1 : 0 < 2 * τ * (q * mpExtRadialCarlemanWeffDerivT a b du τ q qp m₁ m₂) :=
    mul_pos (by positivity) (mul_pos hq_pos hWp_pos)
  linarith

/-- **Tier 3 (Positive — Joint `(S³, T²)` 3-Quantum-Number Subadditive Schedule under `(a + b)² < 36 a b`)**:
For **every** 5D extremal Myers–Perry spin pair `0 < a, 0 < b` in the expanded unequal-spin window
`(a + b)² < 36 a b` (`17 - 12√2 < a/b < 17 + 12√2`, strictly exceeding the `(a + b)² = 16 a b`
barrier of `clebsch_gordan_degree_subadditive_spin_ratio_obstruction` for degree-only schedules)
and **every** target threshold `τ_min > 0`, there exist a collar cutoff `t₀ ≤ 0` and an integer
truncation `M ≥ 10` such that `τ_mode := jointS3T2Schedule M` satisfies:
1. **Uniform `C^∞`-Hadamard admissibility**: `τ_min ≤ τ_mode k m₁ m₂ ≤ (3 M + 1) / 4` for all
   valid `(S³, T²)` harmonics `(k, m₁, m₂)`;
2. **Strict Banach-algebra subadditivity & uniform exponential product damping**: across **all**
   `(S³, T²)` Clebsch–Gordan triads (`k₃ ≤ k₁ + k₂`, `(m₁''', m₂''') = (m₁' + m₁'', m₂' + m₂'')`),
   `τ_mode k₃ (m₁' + m₁'') (m₂' + m₂'') + 1 / 4 ≤ τ_mode k₁ m₁' m₂' + τ_mode k₂ m₁'' m₂''` and
   `exp((τ_mode k₁ m₁' m₂' + τ_mode k₂ m₁'' m₂'' - τ_mode k₃ (m₁' + m₁'') (m₂' + m₂'')) ψ(t)) < 1`
   for all `t ≤ t₀`;
3. **Complete elimination of the Hörmander resonant ring across ALL `(S³, T²)` harmonics**:
   for every valid `(k, m₁, m₂)` and every `t ≤ t₀`, either `k + |m₁ - m₂| < M` and `W_eff < 0`
   (strictly elliptic, empty characteristic set), or `M ≤ k + |m₁ - m₂|` and `0 < {Re p, Im p}` at
   every complex characteristic root. -/
theorem joint_s3_t2_subadditive_schedule_under_36ab
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab36 : (a + b) ^ 2 < 36 * a * b)
    {τ_min : ℝ} (hτ_min : 0 < τ_min) :
    ∃ (t₀ : ℝ) (M : ℕ),
      t₀ ≤ 0 ∧
      10 ≤ M ∧
      (∀ k : ℕ, ∀ m₁ m₂ : ℤ, isValidS3T2Mode k m₁ m₂ →
        τ_min ≤ jointS3T2Schedule M k m₁ m₂ ∧
          jointS3T2Schedule M k m₁ m₂ ≤ (3 * (M : ℝ) + 1) / 4) ∧
      (∀ k₁ k₂ k₃ : ℕ, ∀ m₁' m₂' m₁'' m₂'' : ℤ,
        isValidS3T2Mode k₁ m₁' m₂' →
        isValidS3T2Mode k₂ m₁'' m₂'' →
        isValidS3T2Mode k₃ (m₁' + m₁'') (m₂' + m₂'') →
        k₃ ≤ k₁ + k₂ →
          jointS3T2Schedule M k₃ (m₁' + m₁'') (m₂' + m₂'') + 1 / 4 ≤
            jointS3T2Schedule M k₁ m₁' m₂' + jointS3T2Schedule M k₂ m₁'' m₂'' ∧
          ∀ t ≤ t₀,
            Real.exp ((jointS3T2Schedule M k₁ m₁' m₂' + jointS3T2Schedule M k₂ m₁'' m₂'' -
              jointS3T2Schedule M k₃ (m₁' + m₁'') (m₂' + m₂'')) * carlemanPsi5 t) < 1) ∧
      (∀ k : ℕ, ∀ m₁ m₂ : ℤ, isValidS3T2Mode k m₁ m₂ → ∀ t ≤ t₀,
        let du := Real.exp t
        let q := carlemanQ5 t
        let qp := carlemanQp5 t
        let τ := jointS3T2Schedule M k m₁ m₂
        ((k + (m₁ - m₂).natAbs < M ∧
            mpExtRadialCarlemanWeff a b du τ q (k : ℝ) (m₁ : ℝ) (m₂ : ℝ) < 0) ∨
         (M ≤ k + (m₁ - m₂).natAbs ∧ ∀ ξ_t : ℝ,
            mpExtRadialSymbolRe a b du τ q (k : ℝ) (m₁ : ℝ) (m₂ : ℝ) ξ_t = 0 →
            mpExtRadialSymbolIm τ q ξ_t = 0 →
              0 < mpExtRadialHormanderBracket a b du τ q qp (m₁ : ℝ) (m₂ : ℝ) ξ_t)) ∧
        (∀ ξ_t : ℝ,
          mpExtRadialSymbolRe a b du τ q (k : ℝ) (m₁ : ℝ) (m₂ : ℝ) ξ_t = 0 →
          mpExtRadialSymbolIm τ q ξ_t = 0 →
            0 < mpExtRadialHormanderBracket a b du τ q qp (m₁ : ℝ) (m₂ : ℝ) ξ_t)) := by
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hab_diff32 : (a - b) ^ 2 < 32 * a * b := by
    have hid : (a + b) ^ 2 - (a - b) ^ 2 = 4 * a * b := by ring
    linarith
  let M : ℕ := max 10 (Nat.floor (4 * τ_min) + 4)
  have hM_ge10 : 10 ≤ M := le_max_left _ _
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_gt_4τ : 4 * τ_min + 3 < (M : ℝ) := by
    have h1 : Nat.floor (4 * τ_min) + 4 ≤ M := le_max_right _ _
    have h1_r : ((Nat.floor (4 * τ_min) + 4 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
    have hfl := Nat.lt_floor_add_one (4 * τ_min)
    push_cast at h1_r
    linarith
  let δq : ℝ := 1 / (16 * (M : ℝ))
  have hδq_pos : 0 < δq := by dsimp [δq]; positivity
  have h2δq_pos : 0 < 2 * δq := by positivity
  have h2δq_lt1 : 2 * δq < 1 := by
    dsimp [δq]
    have hM10 : (10 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge10
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  let t₀ : ℝ := 2 * Real.log (2 * δq)
  have ht₀_neg : t₀ < 0 := by
    dsimp [t₀]
    have hlog : Real.log (2 * δq) < 0 := Real.log_neg h2δq_pos h2δq_lt1
    linarith
  let q_min : ℝ := 1 - δq
  have hq_min_pos : 0 < q_min := by dsimp [q_min]; linarith
  have hq_on_collar : ∀ t ≤ t₀, q_min ≤ carlemanQ5 t ∧ carlemanQ5 t < 1 ∧ carlemanQp5 t < 0 := by
    intro t ht
    have ht0 : t ≤ 0 := le_trans ht ht₀_neg.le
    obtain ⟨_, hq_lt1, hqp_neg⟩ := carlemanQ5_bounds ht0
    have hexp_le : Real.exp (t / 2) ≤ 2 * δq := by
      have h1 : t / 2 ≤ Real.log (2 * δq) := by dsimp [t₀] at ht; linarith
      rw [← Real.exp_log h2δq_pos]
      exact Real.exp_le_exp.mpr h1
    have hq_ge : q_min ≤ carlemanQ5 t := by
      unfold carlemanQ5; dsimp [q_min]; linarith
    exact ⟨hq_ge, hq_lt1, hqp_neg⟩
  have hnatAbs_le_sum : ∀ m₁ m₂ : ℤ, (m₁ - m₂).natAbs ≤ m₁.natAbs + m₂.natAbs := by
    intro m₁ m₂; omega
  have hschedule_bds : ∀ k : ℕ, ∀ m₁ m₂ : ℤ, isValidS3T2Mode k m₁ m₂ →
      τ_min ≤ jointS3T2Schedule M k m₁ m₂ ∧
        jointS3T2Schedule M k m₁ m₂ ≤ (3 * (M : ℝ) + 1) / 4 := by
    intro k m₁ m₂ ⟨hk1, hsum_le, _⟩
    have hd_le_k : (m₁ - m₂).natAbs ≤ k := le_trans (hnatAbs_le_sum m₁ m₂) hsum_le
    unfold jointS3T2Schedule
    split_ifs with hbranch
    · have h2d : 2 * (m₁ - m₂).natAbs < M := by omega
      have h2d_r : 2 * (((m₁ - m₂).natAbs : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2d
      have hd_nn : (0 : ℝ) ≤ (((m₁ - m₂).natAbs : ℕ) : ℝ) := Nat.cast_nonneg _
      exact ⟨by linarith, by linarith⟩
    · have hkd_ge : M ≤ k + (m₁ - m₂).natAbs := Nat.le_of_not_lt hbranch
      have h2k_ge : M ≤ 2 * k := by omega
      have h2k_r : (M : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h2k_ge
      have hmin_le : min ((k : ℝ) + 1 / 2) (M : ℝ) ≤ (M : ℝ) := min_le_right _ _
      have hmin_ge : 2 * τ_min ≤ min ((k : ℝ) + 1 / 2) (M : ℝ) :=
        le_min (by linarith) (by linarith)
      exact ⟨by linarith, by linarith⟩
  refine ⟨t₀, M, ht₀_neg.le, hM_ge10, hschedule_bds, ?_, ?_⟩
  · intro k₁ k₂ k₃ m₁' m₂' m₁'' m₂'' hv₁ hv₂ hv₃ hk_sum
    have hgap := jointS3T2Schedule_subadditive_gap (M := M) (by omega)
      hv₁.1 hv₂.1 hv₃.1
      (le_trans (hnatAbs_le_sum m₁' m₂') hv₁.2.1)
      (le_trans (hnatAbs_le_sum m₁'' m₂'') hv₂.2.1)
      (le_trans (hnatAbs_le_sum (m₁' + m₁'') (m₂' + m₂'')) hv₃.2.1)
      hk_sum
    refine ⟨hgap, fun t ht => ?_⟩
    have ht0 : t ≤ 0 := le_trans ht ht₀_neg.le
    have hpsi_neg : carlemanPsi5 t < 0 := by
      unfold carlemanPsi5
      have : 0 < Real.exp (t / 2) := Real.exp_pos _
      linarith
    have hdiff_pos : 0 < jointS3T2Schedule M k₁ m₁' m₂' + jointS3T2Schedule M k₂ m₁'' m₂'' -
        jointS3T2Schedule M k₃ (m₁' + m₁'') (m₂' + m₂'') := by linarith
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hdiff_pos hpsi_neg)
  · intro k m₁ m₂ hv t ht
    obtain ⟨hq_ge, hq_lt1, hqp_neg⟩ := hq_on_collar t ht
    have hq_pos : 0 < carlemanQ5 t := lt_of_lt_of_le hq_min_pos hq_ge
    have hdu_pos : 0 < Real.exp t := Real.exp_pos t
    have hτ_pos : 0 < jointS3T2Schedule M k m₁ m₂ :=
      lt_of_lt_of_le hτ_min (hschedule_bds k m₁ m₂ hv).1
    have hd_le_k : (m₁ - m₂).natAbs ≤ k := le_trans (hnatAbs_le_sum m₁ m₂) hv.2.1
    let d_nat : ℕ := (m₁ - m₂).natAbs
    let d : ℝ := (d_nat : ℝ)
    have hd_nn : 0 ≤ d := Nat.cast_nonneg d_nat
    have hd_sq : ((m₁ : ℝ) - (m₂ : ℝ)) ^ 2 = d ^ 2 := by
      dsimp [d, d_nat]
      have h1 : (((m₁ - m₂).natAbs : ℕ) : ℝ) = (((m₁ - m₂).natAbs : ℤ) : ℝ) := by
        rw [Int.cast_natCast]
      rw [h1]
      have h2 : (((m₁ - m₂).natAbs : ℤ) : ℝ) ^ 2 = ((m₁ - m₂ : ℤ) : ℝ) ^ 2 := by
        exact_mod_cast Int.natAbs_sq (m₁ - m₂)
      rw [h2]
      push_cast
      ring
    by_cases hbranch : k + d_nat < M
    · -- Branch A: k + d_nat < M ==> 2 τ = M + 1/2 + d ==> W_eff < 0:
      have h2τ_eq : 2 * jointS3T2Schedule M k m₁ m₂ = (M : ℝ) + 1 / 2 + d := by
        unfold jointS3T2Schedule
        change 2 * (if k + d_nat < M then ((M : ℝ) + 1 / 2 + d) / 2
          else min ((k : ℝ) + 1 / 2) (M : ℝ) / 2) = (M : ℝ) + 1 / 2 + d
        simp only [hbranch, ↓reduceIte]
        ring
      have hk1_le : (k : ℝ) + 1 ≤ (M : ℝ) - d := by
        have h1 : k + 1 + d_nat ≤ M := by omega
        have h1_r : ((k + 1 + d_nat : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
        dsimp [d]
        push_cast at h1_r
        linarith
      have h2d_lt : 2 * d < (M : ℝ) := by
        have h1 : 2 * d_nat < M := by omega
        have h1_r : ((2 * d_nat : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast h1
        dsimp [d]; push_cast at h1_r; linarith
      have hk1_pos : 0 < (k : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hk1_sq : ((k : ℝ) + 1) ^ 2 ≤ ((M : ℝ) - d) ^ 2 :=
        pow_le_pow_left₀ hk1_pos.le hk1_le 2
      have hgap_4abM :
          4 * a * b * ((k : ℝ) + 1) ^ 2 + (a - b) ^ 2 * d ^ 2 + 4 * a * b * (M : ℝ) ≤
            4 * a * b * ((M : ℝ) + 1 / 2 + d) ^ 2 := by
        have h1 : 4 * a * b * ((k : ℝ) + 1) ^ 2 ≤ 4 * a * b * ((M : ℝ) - d) ^ 2 :=
          mul_le_mul_of_nonneg_left hk1_sq (by positivity)
        have h2 : (a - b) ^ 2 * d ^ 2 ≤ 32 * a * b * d ^ 2 :=
          mul_le_mul_of_nonneg_right hab_diff32.le (sq_nonneg d)
        have h8d2 : 8 * d ^ 2 ≤ 4 * (M : ℝ) * d := by
          have h3 : 4 * (d * (2 * d)) ≤ 4 * (d * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2d_lt.le hd_nn) (by norm_num)
          linarith [show 4 * (d * (2 * d)) = 8 * d ^ 2 by ring,
            show 4 * (d * (M : ℝ)) = 4 * (M : ℝ) * d by ring]
        have hid_alg :
            ((M : ℝ) + 1 / 2 + d) ^ 2 - (((M : ℝ) - d) ^ 2 + 8 * d ^ 2 + (M : ℝ)) =
              (4 * (M : ℝ) * d - 8 * d ^ 2) + d + 1 / 4 := by ring
        have hpoly : ((M : ℝ) - d) ^ 2 + 8 * d ^ 2 + (M : ℝ) ≤ ((M : ℝ) + 1 / 2 + d) ^ 2 := by
          linarith [h8d2, hd_nn, hid_alg]
        have h4ab_poly := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 4 * a * b by positivity)
        linarith [h1, h2, h4ab_poly,
          show 4 * a * b * (((M : ℝ) - d) ^ 2 + 8 * d ^ 2 + (M : ℝ)) =
            4 * a * b * ((M : ℝ) - d) ^ 2 + 32 * a * b * d ^ 2 + 4 * a * b * (M : ℝ) by ring]
      have hqmin_loss :
          4 * a * b * (1 - q_min ^ 2) * ((M : ℝ) + 1 / 2 + d) ^ 2 < 4 * a * b * (M : ℝ) := by
        have hMd_lt : (M : ℝ) + 1 / 2 + d < 2 * (M : ℝ) := by
          have hM10 : (10 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge10
          linarith
        have hMd_sq : ((M : ℝ) + 1 / 2 + d) ^ 2 < 4 * (M : ℝ) ^ 2 := by
          have hpos : 0 ≤ (M : ℝ) + 1 / 2 + d := by linarith [hM_pos_real, hd_nn]
          have hsq := pow_lt_pow_left₀ hMd_lt hpos (by decide : 2 ≠ 0)
          linarith [show (2 * (M : ℝ)) ^ 2 = 4 * (M : ℝ) ^ 2 by ring]
        have h1mq2_id : 1 - q_min ^ 2 = 2 * δq - δq ^ 2 := by dsimp [q_min]; ring
        have h1mq2 : 1 - q_min ^ 2 < 2 * δq := by
          rw [h1mq2_id]
          linarith [sq_pos_of_pos hδq_pos]
        have h1mq2_nn : 0 ≤ 1 - q_min ^ 2 := by
          have hfac : 1 - q_min ^ 2 = δq * (2 - δq) := by dsimp [q_min]; ring
          rw [hfac]
          exact mul_nonneg hδq_pos.le (by linarith [h2δq_lt1, hδq_pos])
        have hprod_lt : (1 - q_min ^ 2) * ((M : ℝ) + 1 / 2 + d) ^ 2 < (2 * δq) * (4 * (M : ℝ) ^ 2) :=
          mul_lt_mul'' h1mq2 hMd_sq h1mq2_nn (sq_nonneg _)
        have h2δq_4M2 : (2 * δq) * (4 * (M : ℝ) ^ 2) = (M : ℝ) / 2 := by
          dsimp [δq]; field_simp [hM_pos_real.ne']; ring
        rw [h2δq_4M2] at hprod_lt
        have hmul := mul_lt_mul_of_pos_left hprod_lt (show 0 < 4 * a * b by positivity)
        have hhalf_lt : 4 * a * b * ((M : ℝ) / 2) < 4 * a * b * (M : ℝ) :=
          mul_lt_mul_of_pos_left (by linarith [hM_pos_real]) (show 0 < 4 * a * b by positivity)
        linarith [hmul, hhalf_lt,
          show (4 * a * b) * ((1 - q_min ^ 2) * ((M : ℝ) + 1 / 2 + d) ^ 2) =
            4 * a * b * (1 - q_min ^ 2) * ((M : ℝ) + 1 / 2 + d) ^ 2 by ring]
      have hq2_ge : q_min ^ 2 ≤ (carlemanQ5 t) ^ 2 :=
        pow_le_pow_left₀ hq_min_pos.le hq_ge 2
      have h4τ2_eq : 4 * (jointS3T2Schedule M k m₁ m₂) ^ 2 = ((M : ℝ) + 1 / 2 + d) ^ 2 := by
        calc
          4 * (jointS3T2Schedule M k m₁ m₂) ^ 2 = (2 * jointS3T2Schedule M k m₁ m₂) ^ 2 := by ring
          _ = ((M : ℝ) + 1 / 2 + d) ^ 2 := by rw [h2τ_eq]
      have h4ab_strict :
          4 * a * b * ((k : ℝ) + 1) ^ 2 + (a - b) ^ 2 * ((m₁ : ℝ) - (m₂ : ℝ)) ^ 2 <
            4 * a * b * (4 * (jointS3T2Schedule M k m₁ m₂) ^ 2 * (carlemanQ5 t) ^ 2) := by
        rw [hd_sq, h4τ2_eq]
        have hq_mono :
            4 * a * b * (((M : ℝ) + 1 / 2 + d) ^ 2 * q_min ^ 2) ≤
              4 * a * b * (((M : ℝ) + 1 / 2 + d) ^ 2 * (carlemanQ5 t) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hq2_ge (sq_nonneg _)) (by positivity)
        have hsplit :
            4 * a * b * (((M : ℝ) + 1 / 2 + d) ^ 2 * q_min ^ 2) =
              4 * a * b * ((M : ℝ) + 1 / 2 + d) ^ 2 -
                4 * a * b * (1 - q_min ^ 2) * ((M : ℝ) + 1 / 2 + d) ^ 2 := by ring
        linarith [hgap_4abM, hqmin_loss, hq_mono, hsplit]
      have hWeff_neg :
          mpExtRadialCarlemanWeff a b (Real.exp t) (jointS3T2Schedule M k m₁ m₂)
            (carlemanQ5 t) (k : ℝ) (m₁ : ℝ) (m₂ : ℝ) < 0 :=
        mpExt_weff_neg_of_4ab_sq_gt ha hb hdu_pos h4ab_strict
      have hvac : ∀ ξ_t : ℝ,
          mpExtRadialSymbolRe a b (Real.exp t) (jointS3T2Schedule M k m₁ m₂) (carlemanQ5 t)
            (k : ℝ) (m₁ : ℝ) (m₂ : ℝ) ξ_t = 0 →
          mpExtRadialSymbolIm (jointS3T2Schedule M k m₁ m₂) (carlemanQ5 t) ξ_t = 0 →
            0 < mpExtRadialHormanderBracket a b (Real.exp t) (jointS3T2Schedule M k m₁ m₂)
              (carlemanQ5 t) (carlemanQp5 t) (m₁ : ℝ) (m₂ : ℝ) ξ_t := by
        intro ξ_t hRe hIm
        unfold mpExtRadialSymbolIm at hIm
        have hξ0 : ξ_t = 0 := (mul_eq_zero.mp hIm).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hτ_pos.ne') hq_pos.ne')
        unfold mpExtRadialSymbolRe at hRe
        rw [hξ0] at hRe
        linarith [hWeff_neg, hRe]
      exact ⟨Or.inl ⟨hbranch, hWeff_neg⟩, hvac⟩
    · -- Branch B: M ≤ k + d_nat ==> 2 τ ≤ k + 1/2 < k + 1 ==> {Re p, Im p} > 0:
      have hge_M : M ≤ k + d_nat := Nat.le_of_not_lt hbranch
      have h2τ_le : 2 * jointS3T2Schedule M k m₁ m₂ ≤ (k : ℝ) + 1 / 2 := by
        unfold jointS3T2Schedule
        change 2 * (if k + d_nat < M then ((M : ℝ) + 1 / 2 + d) / 2
          else min ((k : ℝ) + 1 / 2) (M : ℝ) / 2) ≤ (k : ℝ) + 1 / 2
        simp only [hbranch, ↓reduceIte]
        have := min_le_left ((k : ℝ) + 1 / 2) (M : ℝ)
        linarith
      have hbr_pos := mpExt_bracket_pos_of_2tau_le (a := a) (b := b) (du := Real.exp t)
        (τ := jointS3T2Schedule M k m₁ m₂) (q := carlemanQ5 t) (qp := carlemanQp5 t)
        (k := (k : ℝ)) (m₁ := (m₁ : ℝ)) (m₂ := (m₂ : ℝ))
        ha hb hdu_pos hτ_pos hq_pos hq_lt1 hqp_neg h2τ_le
      exact ⟨Or.inr ⟨hge_M, hbr_pos⟩, hbr_pos⟩

/-! ### 4. Tier 3 (Sharpness): Joint `(S³, T²)` Spin-Ratio Obstruction for `36 a b < (a + b)²` -/

private lemma joint_s3_t2_antidiag_contradiction
    {a b q₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hq₀ : 0 < q₀)
    {τ_mode : ℕ → ℤ → ℤ → ℝ} {N₀ : ℕ} {s : ℤ}
    (hN₀_ge1 : 1 ≤ N₀)
    (hs : s = 1 ∨ s = -1)
    (h36_gap : 108 * a * b < ((a + b) ^ 2 - 36 * a * b) * (N₀ : ℝ))
    (hlo : (2 * (N₀ : ℝ) + 1) / (2 * q₀) ≤ τ_mode (2 * N₀) (s * (2 * (N₀ : ℤ))) 0)
    (hhi1 : τ_mode (2 * (2 * N₀ + 1)) (s * (2 * ((2 * N₀ + 1 : ℕ) : ℤ))) 0 <
      (2 * ((2 * N₀ + 1 : ℕ) : ℝ) + 1) / (2 * q₀))
    (hhi2 : τ_mode (2 * (N₀ + 1)) (-s * (2 * ((N₀ + 1 : ℕ) : ℤ))) 0 <
      (2 * ((N₀ + 1 : ℕ) : ℝ) + 1) / (2 * q₀))
    (hsub : ∀ k₁ k₂ k₃ : ℕ, ∀ m₁' m₂' m₁'' m₂'' : ℤ,
      isValidS3T2Mode k₁ m₁' m₂' →
      isValidS3T2Mode k₂ m₁'' m₂'' →
      isValidS3T2Mode k₃ (m₁' + m₁'') (m₂' + m₂'') →
      (k₁ ≤ k₂ + k₃ ∧ k₂ ≤ k₁ + k₃ ∧ k₃ ≤ k₁ + k₂ ∧ Even (k₁ + k₂ + k₃)) →
        τ_mode k₃ (m₁' + m₁'') (m₂' + m₂'') ≤ τ_mode k₁ m₁' m₂' + τ_mode k₂ m₁'' m₂'')
    (hres : ∀ k : ℕ, ∀ m₁ m₂ : ℤ, isValidS3T2Mode k m₁ m₂ →
      τ_mode k m₁ m₂ < ((k : ℝ) + 1) / (2 * q₀) ∨
        Real.sqrt (4 * a * b * ((k : ℝ) + 1) ^ 2 +
            (a - b) ^ 2 * ((m₁ : ℝ) - (m₂ : ℝ)) ^ 2) /
          (4 * Real.sqrt (a * b) * q₀) < τ_mode k m₁ m₂) :
    False := by
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hsqrt_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr hab_pos
  have hsqrt_sq : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt hab_pos.le
  have h2q₀_pos : 0 < 2 * q₀ := by positivity
  let n₁ : ℕ := 2 * N₀ + 1
  let n₂ : ℕ := N₀ + 1
  have hv0 : isValidS3T2Mode (2 * N₀) (s * (2 * (N₀ : ℤ))) 0 :=
    isValidS3T2Mode_even_antidiag N₀ hN₀_ge1 s hs
  have hv1 : isValidS3T2Mode (2 * n₁) (s * (2 * (n₁ : ℤ))) 0 :=
    isValidS3T2Mode_even_antidiag n₁ (by dsimp [n₁]; omega) s hs
  have hv2 : isValidS3T2Mode (2 * n₂) (-s * (2 * (n₂ : ℤ))) 0 :=
    isValidS3T2Mode_even_antidiag n₂ (by dsimp [n₂]; omega) (-s)
      (by rcases hs with rfl | rfl; exact Or.inr rfl; exact Or.inl (by ring))
  have hm_sum : s * (2 * (n₁ : ℤ)) + -s * (2 * (n₂ : ℤ)) = s * (2 * (N₀ : ℤ)) := by
    dsimp [n₁, n₂]; ring
  have hv3 : isValidS3T2Mode (2 * N₀) (s * (2 * (n₁ : ℤ)) + -s * (2 * (n₂ : ℤ))) (0 + 0) := by
    rw [hm_sum, add_zero]; exact hv0
  have hcg :
      2 * n₁ ≤ 2 * n₂ + 2 * N₀ ∧
      2 * n₂ ≤ 2 * n₁ + 2 * N₀ ∧
      2 * N₀ ≤ 2 * n₁ + 2 * n₂ ∧
      Even (2 * n₁ + 2 * n₂ + 2 * N₀) := by
    dsimp [n₁, n₂]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact ⟨4 * N₀ + 2, by omega⟩
  have hsub_step := hsub (2 * n₁) (2 * n₂) (2 * N₀)
    (s * (2 * (n₁ : ℤ))) 0 (-s * (2 * (n₂ : ℤ))) 0 hv1 hv2 hv3 hcg
  rw [hm_sum, add_zero] at hsub_step
  let X : ℝ := 2 * q₀ * τ_mode (2 * N₀) (s * (2 * (N₀ : ℤ))) 0
  have hX_hi : X < 6 * (N₀ : ℝ) + 6 := by
    dsimp [X]
    have h1 := (lt_div_iff₀ h2q₀_pos).mp hhi1
    have h2 := (lt_div_iff₀ h2q₀_pos).mp hhi2
    have h3 : τ_mode (2 * N₀) (s * (2 * (N₀ : ℤ))) 0 * (2 * q₀) ≤
        τ_mode (2 * n₁) (s * (2 * (n₁ : ℤ))) 0 * (2 * q₀) +
          τ_mode (2 * n₂) (-s * (2 * (n₂ : ℤ))) 0 * (2 * q₀) := by
      nlinarith [hsub_step, h2q₀_pos]
    dsimp [n₁, n₂] at h1 h2 h3
    push_cast at h1 h2 h3
    linarith
  have hk0_cast : (((2 * N₀ : ℕ) : ℝ) + 1) = 2 * (N₀ : ℝ) + 1 := by push_cast; ring
  rcases hres (2 * N₀) (s * (2 * (N₀ : ℤ))) 0 hv0 with hbelow | habove
  · rw [hk0_cast] at hbelow
    linarith
  · rw [hk0_cast] at habove
    have hm_diff_sq : (((s * (2 * (N₀ : ℤ)) : ℤ) : ℝ) - ((0 : ℤ) : ℝ)) ^ 2 = 4 * (N₀ : ℝ) ^ 2 := by
      rcases hs with rfl | rfl <;> push_cast <;> ring
    rw [hm_diff_sq] at habove
    have h4sqrtq_pos : 0 < 4 * Real.sqrt (a * b) * q₀ := by positivity
    have hmul_gt :
        Real.sqrt (4 * a * b * (2 * (N₀ : ℝ) + 1) ^ 2 + (a - b) ^ 2 * (4 * (N₀ : ℝ) ^ 2)) <
          2 * Real.sqrt (a * b) * X := by
      have h1 := (div_lt_iff₀ h4sqrtq_pos).mp habove
      have hid : τ_mode (2 * N₀) (s * (2 * (N₀ : ℤ))) 0 * (4 * Real.sqrt (a * b) * q₀) =
          2 * Real.sqrt (a * b) * X := by dsimp [X]; ring
      linarith
    have hrad_nn : 0 ≤ 4 * a * b * (2 * (N₀ : ℝ) + 1) ^ 2 + (a - b) ^ 2 * (4 * (N₀ : ℝ) ^ 2) := by
      positivity
    have hsq_gt :
        4 * (a + b) ^ 2 * (N₀ : ℝ) ^ 2 < 4 * a * b * X ^ 2 := by
      have hlhs_nn : 0 ≤ Real.sqrt (4 * a * b * (2 * (N₀ : ℝ) + 1) ^ 2 +
          (a - b) ^ 2 * (4 * (N₀ : ℝ) ^ 2)) := Real.sqrt_nonneg _
      have h1 := pow_lt_pow_left₀ hmul_gt hlhs_nn (by decide : 2 ≠ 0)
      rw [Real.sq_sqrt hrad_nn] at h1
      have hrhs : (2 * Real.sqrt (a * b) * X) ^ 2 = 4 * a * b * X ^ 2 := by
        calc
          (2 * Real.sqrt (a * b) * X) ^ 2 = 4 * (Real.sqrt (a * b)) ^ 2 * X ^ 2 := by ring
          _ = 4 * a * b * X ^ 2 := by rw [hsqrt_sq]; ring
      have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
      have hpoly : 4 * (a + b) ^ 2 * (N₀ : ℝ) ^ 2 <
          4 * a * b * (2 * (N₀ : ℝ) + 1) ^ 2 + (a - b) ^ 2 * (4 * (N₀ : ℝ) ^ 2) := by
        nlinarith [hab_pos, hN₀_pos]
      linarith
    have hX_pos : 0 < X := by
      dsimp [X]
      have := (div_le_iff₀ h2q₀_pos).mp hlo
      have hN₀_nn : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
      linarith
    have hX2_lt : X ^ 2 < (6 * (N₀ : ℝ) + 6) ^ 2 :=
      pow_lt_pow_left₀ hX_hi hX_pos.le (by decide)
    have hN₀_ge1_r : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
    nlinarith [hsq_gt, hX2_lt, hab_pos, hN₀_ge1_r, h36_gap]

/-- **Tier 3 (Sharpness — Joint `(S³, T²)` 3-Quantum-Number Spin-Ratio Obstruction for `36 a b < (a + b)²`)**:
Whenever `0 < a`, `0 < b`, `36 a b < (a + b)²`, and `0 < q₀`, there exists an explicit threshold
`τ_crit > 0` such that **no** bounded (`C^∞`-Hadamard admissible) 3-quantum-number `(S³, T²)`
schedule `τ_mode : ℕ → ℤ → ℤ → ℝ` (`τ_mode ≥ τ_crit` on all valid harmonics) can simultaneously
satisfy `(S³, T²)` Clebsch–Gordan subadditivity and avoid the Hörmander resonant interval across
all valid `(S³, T²)` spherical harmonics. Together with `joint_s3_t2_subadditive_schedule_under_36ab`,
this establishes `(a + b)² = 36 a b` (`a/b = 17 ± 12√2`) as the exact spin-ratio phase transition
for joint `(S³, T²)` mode-dependent Carleman schedules on 5D extremal Myers–Perry `S³`. -/
theorem joint_s3_t2_subadditive_spin_ratio_36ab_obstruction
    {a b q₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hab36 : 36 * a * b < (a + b) ^ 2) (hq₀ : 0 < q₀) :
    ∃ τ_crit : ℝ, 0 < τ_crit ∧
      ¬ ∃ τ_mode : ℕ → ℤ → ℤ → ℝ,
          (∀ k : ℕ, ∀ m₁ m₂ : ℤ, isValidS3T2Mode k m₁ m₂ → τ_crit ≤ τ_mode k m₁ m₂) ∧
          (∃ M : ℝ, ∀ k : ℕ, ∀ m₁ m₂ : ℤ, isValidS3T2Mode k m₁ m₂ → τ_mode k m₁ m₂ ≤ M) ∧
          (∀ k₁ k₂ k₃ : ℕ, ∀ m₁' m₂' m₁'' m₂'' : ℤ,
            isValidS3T2Mode k₁ m₁' m₂' →
            isValidS3T2Mode k₂ m₁'' m₂'' →
            isValidS3T2Mode k₃ (m₁' + m₁'') (m₂' + m₂'') →
            (k₁ ≤ k₂ + k₃ ∧ k₂ ≤ k₁ + k₃ ∧ k₃ ≤ k₁ + k₂ ∧ Even (k₁ + k₂ + k₃)) →
              τ_mode k₃ (m₁' + m₁'') (m₂' + m₂'') ≤ τ_mode k₁ m₁' m₂' + τ_mode k₂ m₁'' m₂'') ∧
          (∀ k : ℕ, ∀ m₁ m₂ : ℤ, isValidS3T2Mode k m₁ m₂ →
            τ_mode k m₁ m₂ < ((k : ℝ) + 1) / (2 * q₀) ∨
              Real.sqrt (4 * a * b * ((k : ℝ) + 1) ^ 2 +
                  (a - b) ^ 2 * ((m₁ : ℝ) - (m₂ : ℝ)) ^ 2) /
                (4 * Real.sqrt (a * b) * q₀) < τ_mode k m₁ m₂) := by
  have hgap_pos : 0 < (a + b) ^ 2 - 36 * a * b := sub_pos.mpr hab36
  have hab_pos : 0 < a * b := mul_pos ha hb
  have h2q₀_pos : 0 < 2 * q₀ := by positivity
  let K : ℕ := Nat.floor (108 * a * b / ((a + b) ^ 2 - 36 * a * b)) + 2
  let τ_crit : ℝ := ((K : ℝ) + 1) / q₀
  have hK_ge2 : 2 ≤ K := by dsimp [K]; omega
  have hτ_crit_pos : 0 < τ_crit := by
    dsimp [τ_crit]
    have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    positivity
  refine ⟨τ_crit, hτ_crit_pos, ?_⟩
  rintro ⟨τ_mode, hlo_all, ⟨M, hM_all⟩, hsub, hres⟩
  let P : ℕ → Prop := fun n =>
    τ_mode (2 * n) (2 * (n : ℤ)) 0 < (2 * (n : ℝ) + 1) / (2 * q₀) ∧
      τ_mode (2 * n) (-(2 * (n : ℤ))) 0 < (2 * (n : ℝ) + 1) / (2 * q₀)
  have hnot_le_K : ∀ n : ℕ, 1 ≤ n → n ≤ K → ¬ P n := by
    intro n hn1 hnK hPn
    have hv : isValidS3T2Mode (2 * n) (2 * (n : ℤ)) 0 := by
      simpa using isValidS3T2Mode_even_antidiag n hn1 1 (Or.inl rfl)
    have hτ_ge := hlo_all (2 * n) (2 * (n : ℤ)) 0 hv
    have hn_le_r : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hnK
    have hbound : (2 * (n : ℝ) + 1) / (2 * q₀) < τ_crit := by
      dsimp [τ_crit]
      rw [div_lt_div_iff₀ h2q₀_pos hq₀]
      nlinarith
    linarith [hPn.1]
  let B : ℕ := Nat.floor (q₀ * max M 0) + 1
  have hP_above_B : ∀ n : ℕ, B < n → P n := by
    intro n hnB
    have hn1 : 1 ≤ n := by omega
    have hB_gt : q₀ * max M 0 < (B : ℝ) := by
      dsimp [B]
      have := Nat.lt_floor_add_one (q₀ * max M 0)
      push_cast; linarith
    have hn_gt : q₀ * M < (n : ℝ) := by
      have h1 : M ≤ max M 0 := le_max_left M 0
      have h2 : q₀ * M ≤ q₀ * max M 0 := mul_le_mul_of_nonneg_left h1 hq₀.le
      have h3 : (B : ℝ) < (n : ℝ) := by exact_mod_cast hnB
      linarith
    have hlt_frac : M < (2 * (n : ℝ) + 1) / (2 * q₀) := by
      rw [lt_div_iff₀ h2q₀_pos]; linarith
    have hv_pos : isValidS3T2Mode (2 * n) (2 * (n : ℤ)) 0 := by
      simpa using isValidS3T2Mode_even_antidiag n hn1 1 (Or.inl rfl)
    have hv_neg : isValidS3T2Mode (2 * n) (-(2 * (n : ℤ))) 0 := by
      simpa using isValidS3T2Mode_even_antidiag n hn1 (-1) (Or.inr rfl)
    exact ⟨lt_of_le_of_lt (hM_all _ _ _ hv_pos) hlt_frac,
      lt_of_le_of_lt (hM_all _ _ _ hv_neg) hlt_frac⟩
  obtain ⟨N₀, hN₀_ge1, hnotP_N₀, hP_gt_N₀⟩ :=
    exists_last_false_of_eventually_true (hnot_le_K 1 le_rfl (by omega)) hP_above_B
  have hK_le_N₀ : K ≤ N₀ := by
    by_contra hlt
    exact hnot_le_K K (by omega) le_rfl (hP_gt_N₀ K (Nat.lt_of_not_le hlt))
  have h36_gap : 108 * a * b < ((a + b) ^ 2 - 36 * a * b) * (N₀ : ℝ) := by
    have hfl : 108 * a * b / ((a + b) ^ 2 - 36 * a * b) < (K : ℝ) := by
      dsimp [K]
      have := Nat.lt_floor_add_one (108 * a * b / ((a + b) ^ 2 - 36 * a * b))
      push_cast; linarith
    have hK_r : (K : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hK_le_N₀
    have hlt_N₀ : 108 * a * b / ((a + b) ^ 2 - 36 * a * b) < (N₀ : ℝ) := lt_of_lt_of_le hfl hK_r
    have := (div_lt_iff₀ hgap_pos).mp hlt_N₀
    linarith
  obtain ⟨hP1_a, hP1_b⟩ := hP_gt_N₀ (2 * N₀ + 1) (by omega)
  obtain ⟨hP2_a, hP2_b⟩ := hP_gt_N₀ (N₀ + 1) (by omega)
  by_cases hcase : (2 * (N₀ : ℝ) + 1) / (2 * q₀) ≤ τ_mode (2 * N₀) (2 * (N₀ : ℤ)) 0
  · exact joint_s3_t2_antidiag_contradiction ha hb hq₀ hN₀_ge1 (s := 1) (Or.inl rfl) h36_gap
      (by simpa using hcase)
      (by convert hP1_a using 2; simp)
      (by convert hP2_b using 2; ring)
      hsub hres
  · have hcase2 : (2 * (N₀ : ℝ) + 1) / (2 * q₀) ≤ τ_mode (2 * N₀) (-(2 * (N₀ : ℤ))) 0 := by
      by_contra hlt2
      exact hnotP_N₀ ⟨lt_of_not_ge hcase, lt_of_not_ge hlt2⟩
    exact joint_s3_t2_antidiag_contradiction ha hb hq₀ hN₀_ge1 (s := -1) (Or.inr rfl) h36_gap
      (by simpa using hcase2)
      (by convert hP1_b using 2; ring)
      (by convert hP2_a using 2; ring)
      hsub hres

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
