/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.LittlewoodConjecture.SturmLiouvilleGreensOperatorAndCarryAutomaton

/-!
# Non-Periodic Gauss–Ostrowski Skew-Product Renormalization, Homoclinic Tail-Coalescence, Pell-Unit Digit Shifts on `ℚ(√2, √3)`, and 4-State Binary Addition Carry Automata

This module establishes the renormalization, homoclinic synchronization, and additive carry
structure of inhomogeneous Ostrowski–Descombes expansions for the 1930 real Littlewood conjecture
campaign (`(√2, √3)`, `Bad(ℝ)²`, and universal `(ℝ \ ℚ) × ℝ`):

1. **Universal Gauss-Shift Multiplicative Cocycle & Non-Periodic Skew-Product Renormalization**:
   for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero `Bad(ℝ)` hypothesis),
   every shift `r ≥ 1`, and every `m : ℕ`, we prove the exact multiplicative cocycle identity
   `cfAbsErr b (r + m) = cfAbsErr b (r - 1) * cfAbsErr (cfShift b r) m`
   (`cfAbsErr_gauss_shift_cocycle`), and deduce that at every even shift `2 s ≥ 2` with
   `d_{2s-1}(β) ≠ 0`, the renormalized fiber coordinate
   `β_{2s} = z_{2s}(β) / cfAbsErr b (2 s - 1)` satisfies exact digit-by-digit shift conjugacy
   `∀ m : ℕ, inhomOstrowskiDigit (cfShift b (2 s)) β_{2s} m = inhomOstrowskiDigit b β (2 s + m)`
   across **all** `m ∈ ℕ` without exception (`inhomOstrowski_even_shift_renormalization`).
2. **Homoclinic Tail-Coalescence (Exact Synchronization of `β + M θ + K` to Infinity)**:
   adding any integer `K ∈ ℤ` leaves every inhomogeneous Ostrowski remainder and digit invariant
   (`inhomOstrowskiDigit_add_int`), while adding any integer multiple `M · cfReal b + K`
   (`M, K ∈ ℤ`) coalesces **with literal real equality** (`z_m(β') = z_m(β)` and
   `d_m(β') = d_m(β)` for **all** `m ≥ N` to infinity!) as soon as `0 ≤ q_N(β) + M < Q_N` at any
   3-zero buffer `d_N(β) = d_{N+1}(β) = d_{N+2}(β) = 0`
   (`inhomOstrowski_homoclinic_tail_coalescence`).
3. **Universal `ℤα + ℤ` Gauss-Window Invariance & Pell-Unit `(3 + 2 √2)^s` Digit-Shift Conjugacy
   on `(√2, √3)`**:
   for **every** `α ∈ ℝ \ ℚ`, `β ∈ ℝ`, and `M, K ∈ ℤ`, 2D Gauss-window clustering is strictly
   invariant modulo `ℤα + ℤ` (`gaussWindowOriginCluster_add_int_linear_iff`), and for base `1 + √2`
   every positive-norm Pell unit `(3 + 2 √2)^s` (`s ≥ 1`, `d_{2s-1}(β) ≠ 0`) shifts the entire
   inhomogeneous Ostrowski digit stream of `β` (including `β = √3`, mapping `(3 + 2 √2)^s √3` into
   `ℤ√3 + ℤ√6 ⊂ ℤ[√2, √3]`) by `2 s` places modulo `ℤ[√2]`, synchronizing directly onto the pure
   unit multiple `(3 + 2 √2)^s β` for all `m ≥ N` after any homoclinic buffer
   (`sqrt2_pell_unit_exact_digit_shift_renormalization`).
4. **Universal 4-State Binary Addition Carry Automaton (`(β₁, β₂) ↦ β₁ + β₂`)**:
   for **every** `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`) and **every** pair `(β₁, β₂) ∈ ℝ²`, the binary
   addition carry `α_N(β₁, β₂) = (-1)^N (R_N(β₁ + β₂) - R_N(β₁) - R_N(β₂)) = E_N(β₁) + E_N(β₂) - E_N(β₁ + β₂)`
   stays uniformly bounded in `{-2, -1, 0, 1, 2}` — and in the **4-element alphabet `{-1, 0, 1, 2}`**
   whenever `∀ n, 2 ≤ b n` (including `√2`) — while satisfying the exact height-independent
   tridiagonal addition-carry law
   `d_N(β₁) + d_N(β₂) - d_N(β₁ + β₂) = α_{N+1} + b_N α_N - α_{N-1}` for all `N ≥ 1`
   (`ostrowskiAddCarry_exact_automaton`).
-/

namespace TruthMines.LittlewoodConjecture

open scoped BigOperators

/-! ## Section 1: Universal Gauss-Shift Multiplicative Cocycle & Non-Periodic Skew-Product Renormalization -/

private lemma cfAbsErr_rec_rn (b : ℕ → ℕ) (n : ℕ) :
    cfAbsErr b n = (b (n + 1) : ℝ) * cfAbsErr b (n + 1) + cfAbsErr b (n + 2) := by
  have hsrec : cfSignedErr b (n + 2) =
      (b (n + 1) : ℝ) * cfSignedErr b (n + 1) + cfSignedErr b n := by
    dsimp [cfSignedErr, cfDen, cfNum]; push_cast; ring
  dsimp [cfAbsErr]
  rw [hsrec, pow_succ (-1 : ℝ) (n + 1), pow_succ (-1 : ℝ) n]
  ring

private lemma cfAbsErr_pos_rn {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    0 < cfAbsErr b n := by
  have hnn : 0 ≤ cfAbsErr b n :=
    le_trans (abs_nonneg _) ((inhomOstrowskiDigit_spec hb 0).2.2.2.2 (n + 1) (by omega)).1
  have h1_lt : cfAbsErr b (n + 1) < 1 / (cfDen b (n + 2) : ℝ) :=
    ((inhomOstrowskiDigit_spec hb 0).2.2.2.2 (n + 2) (by omega)).2
  have hQn_lt_Qn2 : (cfDen b n : ℝ) < (cfDen b (n + 2) : ℝ) := by
    have hrec : cfDen b (n + 2) = b (n + 1) * cfDen b (n + 1) + cfDen b n := rfl
    have hpos : 1 ≤ b (n + 1) * cfDen b (n + 1) :=
      Nat.mul_pos (hb (n + 1)) (cfDen_pos hb (n + 1)).1
    exact_mod_cast (by rw [hrec]; omega : cfDen b n < cfDen b (n + 2))
  have hQn_pos : (0 : ℝ) < (cfDen b n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb n).1
  have hQn2_pos : (0 : ℝ) < (cfDen b (n + 2) : ℝ) := lt_trans hQn_pos hQn_lt_Qn2
  have hprod_lt1 : (cfDen b n : ℝ) * cfAbsErr b (n + 1) < 1 := by
    calc (cfDen b n : ℝ) * cfAbsErr b (n + 1)
        < (cfDen b n : ℝ) * (1 / (cfDen b (n + 2) : ℝ)) :=
          mul_lt_mul_of_pos_left h1_lt hQn_pos
      _ = (cfDen b n : ℝ) / (cfDen b (n + 2) : ℝ) := mul_one_div _ _
      _ < 1 := (div_lt_one hQn2_pos).mpr hQn_lt_Qn2
  have hdet := cfDen_cfAbsErr_fundamental_det b n
  by_contra hle
  have hz : cfAbsErr b n = 0 := le_antisymm (not_lt.mp hle) hnn
  rw [hz, mul_zero, zero_add] at hdet
  linarith

private lemma cfAbsErr_one_step_cocycle {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ m : ℕ, cfAbsErr b (1 + m) = cfAbsErr b 0 * cfAbsErr (cfShift b 1) m := by
  let b' : ℕ → ℕ := cfShift b 1
  have hb' : ∀ n, 1 ≤ b' n := fun n => hb (1 + n)
  have h0_eq : cfAbsErr b 0 = cfReal b := by
    dsimp [cfAbsErr, cfSignedErr, cfDen, cfNum]; ring
  have h0'_eq : cfAbsErr b' 0 = cfReal b' := by
    dsimp [cfAbsErr, cfSignedErr, cfDen, cfNum]; ring
  -- Relate `cfReal b` and `cfReal b'` via `cfReal_mobius` at `n = 0`
  have hmob : (b 0 : ℝ) * cfAbsErr b 0 + cfAbsErr b 0 * cfAbsErr b' 0 = 1 := by
    have hm := cfReal_mobius hb 0
    change cfReal b = (((1 : ℕ) : ℝ) + cfReal b' * ((0 : ℕ) : ℝ)) /
      (((b 0 : ℕ) : ℝ) + cfReal b' * ((1 : ℕ) : ℝ)) at hm
    push_cast at hm
    simp only [mul_zero, add_zero, mul_one] at hm
    have hθ'_pos : 0 < cfReal b' := (cfReal_pos_and_lt_one hb').1
    have hden_pos : 0 < (b 0 : ℝ) + cfReal b' := by
      have : (0 : ℝ) < (b 0 : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one (hb 0)
      linarith
    rw [eq_div_iff (ne_of_gt hden_pos)] at hm
    rw [h0_eq, h0'_eq]
    linarith [show cfReal b * ((b 0 : ℝ) + cfReal b') =
      (b 0 : ℝ) * cfReal b + cfReal b * cfReal b' by ring]
  have hbase0 : cfAbsErr b 1 = cfAbsErr b 0 * cfAbsErr b' 0 := by
    have hdet0 := cfDen_cfAbsErr_fundamental_det b 0
    have hQ0 : cfDen b 0 = 1 := rfl
    have hQ1 : cfDen b 1 = b 0 := rfl
    rw [hQ0, hQ1] at hdet0
    push_cast at hdet0
    linarith
  have hbase1 : cfAbsErr b 2 = cfAbsErr b 0 * cfAbsErr b' 1 := by
    have hrec0 := cfAbsErr_rec_rn b 0
    have hdet0' := cfDen_cfAbsErr_fundamental_det b' 0
    have hQ0' : cfDen b' 0 = 1 := rfl
    have hQ1' : cfDen b' 1 = b 1 := rfl
    rw [hQ0', hQ1'] at hdet0'
    push_cast at hdet0'
    have hmul := congrArg (cfAbsErr b 0 * ·) hdet0'
    rw [hbase0] at hrec0
    linarith [show cfAbsErr b 0 * ((b 1 : ℝ) * cfAbsErr b' 0 + 1 * cfAbsErr b' 1) =
      (b 1 : ℝ) * (cfAbsErr b 0 * cfAbsErr b' 0) + cfAbsErr b 0 * cfAbsErr b' 1 by ring]
  have hpair :
      ∀ m : ℕ,
        cfAbsErr b (1 + m) = cfAbsErr b 0 * cfAbsErr b' m ∧
          cfAbsErr b (1 + (m + 1)) = cfAbsErr b 0 * cfAbsErr b' (m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨hbase0, hbase1⟩
    | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have hrec_b := cfAbsErr_rec_rn b (1 + k)
        have hrec_b' := cfAbsErr_rec_rn b' k
        have hb'_val : b' (k + 1) = b (1 + k + 1) := by
          dsimp [b', cfShift]; rw [show 1 + (k + 1) = 1 + k + 1 by omega]
        rw [hb'_val] at hrec_b'
        have hidx1 : 1 + (k + 1) = 1 + k + 1 := by omega
        have hidx2 : 1 + (k + 1 + 1) = 1 + k + 2 := by omega
        rw [hidx1] at ih
        rw [hidx2]
        have hmul := congrArg (cfAbsErr b 0 * ·) hrec_b'
        rw [ih.1, ih.2] at hrec_b
        linarith [show cfAbsErr b 0 * ((b (1 + k + 1) : ℝ) * cfAbsErr b' (k + 1) + cfAbsErr b' (k + 2)) =
          (b (1 + k + 1) : ℝ) * (cfAbsErr b 0 * cfAbsErr b' (k + 1)) +
            cfAbsErr b 0 * cfAbsErr b' (k + 2) by ring]
  exact fun m => (hpair m).1

/-- **Universal Gauss-Shift Multiplicative Cocycle for `cfAbsErr`**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero `Bad(ℝ)` hypothesis),
every shift `r ≥ 1`, and every `m : ℕ`,
`cfAbsErr b (r + m) = cfAbsErr b (r - 1) * cfAbsErr (cfShift b r) m`. -/
theorem cfAbsErr_gauss_shift_cocycle {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    cfAbsErr b (r + m) = cfAbsErr b (r - 1) * cfAbsErr (cfShift b r) m := by
  have hall :
      ∀ (k : ℕ) {f : ℕ → ℕ}, (∀ n, 1 ≤ f n) → ∀ m : ℕ,
        cfAbsErr f (k + 1 + m) = cfAbsErr f k * cfAbsErr (cfShift f (k + 1)) m := by
    intro k
    induction k with
    | zero =>
        intro f hf m
        simp only [zero_add]
        exact cfAbsErr_one_step_cocycle hf m
    | succ j ih =>
        intro f hf m
        have hsh_comp : cfShift (cfShift f 1) (j + 1) = cfShift f (j + 1 + 1) := by
          funext n
          dsimp [cfShift]
          congr 1; omega
        have h1 := cfAbsErr_one_step_cocycle hf (j + 1 + m)
        have h2 := ih (f := cfShift f 1) (fun n => hf (1 + n)) m
        have h3 := cfAbsErr_one_step_cocycle hf j
        rw [hsh_comp] at h2
        rw [show j + 1 + 1 + m = 1 + (j + 1 + m) by omega, h1, h2, ← mul_assoc,
          show j + 1 = 1 + j by omega, ← h3]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 1 + k = k + 1 by omega]
  simp only [Nat.add_sub_cancel]
  exact hall k hb m

private lemma inhomOstrowskiRem_parity_bounds {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (β : ℝ) :
    ∀ m : ℕ,
      let cap : ℕ :=
        if m = 0 then b 0 - 1
        else if inhomOstrowskiDigit b β (m - 1) = 0 then b m else b m - 1
      if m % 2 = 0 then
        -cfAbsErr b m ≤ inhomOstrowskiRem b β m ∧
          inhomOstrowskiRem b β m < (cap : ℝ) * cfAbsErr b m + cfAbsErr b (m + 1)
      else
        -cfAbsErr b m < inhomOstrowskiRem b β m ∧
          inhomOstrowskiRem b β m ≤ (cap : ℝ) * cfAbsErr b m + cfAbsErr b (m + 1) := by
  intro m
  induction m with
  | zero =>
      dsimp only
      simp only [Nat.zero_mod, ↓reduceIte]
      have hdet0 := cfDen_cfAbsErr_fundamental_det b 0
      have hQ0 : cfDen b 0 = 1 := rfl
      have hQ1 : cfDen b 1 = b 0 := rfl
      rw [hQ0, hQ1] at hdet0
      push_cast at hdet0
      have hcap0 : ((b 0 - 1 : ℕ) : ℝ) * cfAbsErr b 0 + cfAbsErr b 1 = 1 - cfAbsErr b 0 := by
        rw [Nat.cast_sub (hb 0), Nat.cast_one]; linarith
      dsimp [inhomOstrowskiRem]
      exact ⟨by linarith [Int.fract_nonneg (β + cfAbsErr b 0)],
        by linarith [Int.fract_lt_one (β + cfAbsErr b 0)]⟩
  | succ k ih =>
      dsimp only at ih ⊢
      have hDk_pos := cfAbsErr_pos_rn hb k
      have hrec_k := cfAbsErr_rec_rn b k
      have hsub_k :
          ((b (k + 1) - 1 : ℕ) : ℝ) * cfAbsErr b (k + 1) + cfAbsErr b (k + 2) =
            cfAbsErr b k - cfAbsErr b (k + 1) := by
        rw [Nat.cast_sub (hb (k + 1)), Nat.cast_one, hrec_k]; ring
      let z : ℝ := inhomOstrowskiRem b β k
      change (if (k + 1) % 2 = 0 then _ else _)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hev : k % 2 = 0
      · have hod : (k + 1) % 2 ≠ 0 := by omega
        simp only [hev, ↓reduceIte] at ih
        simp only [hod, ↓reduceIte]
        change -cfAbsErr b (k + 1) < (inhomOstrowskiDigitAt b k z : ℝ) * cfAbsErr b k - z ∧
          (inhomOstrowskiDigitAt b k z : ℝ) * cfAbsErr b k - z ≤
            ((if inhomOstrowskiDigitAt b k z = 0 then b (k + 1) else b (k + 1) - 1 : ℕ) : ℝ) *
              cfAbsErr b (k + 1) + cfAbsErr b (k + 2)
        dsimp [inhomOstrowskiDigitAt]
        simp only [hev, ↓reduceIte]
        by_cases hlt : z < cfAbsErr b (k + 1)
        · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_mul, zero_sub]
          exact ⟨by linarith, by linarith [ih.1, hrec_k]⟩
        · simp only [hlt, ↓reduceIte]
          push Not at hlt
          let t : ℝ := (z - cfAbsErr b (k + 1)) / cfAbsErr b k
          have ht_nn : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hDk_pos)
          have hfl_le : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht_nn
          have ht_lt : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
          have hz_lo : (Nat.floor t : ℝ) * cfAbsErr b k + cfAbsErr b (k + 1) ≤ z := by
            have := (le_div_iff₀ hDk_pos).mp hfl_le; linarith
          have hz_hi : z < ((Nat.floor t : ℝ) + 1) * cfAbsErr b k + cfAbsErr b (k + 1) := by
            have := (div_lt_iff₀ hDk_pos).mp ht_lt; linarith
          have hne : Nat.floor ((z - cfAbsErr b (k + 1)) / cfAbsErr b k) + 1 ≠ 0 := by omega
          dsimp [t] at hz_lo hz_hi
          simp only [hne, ↓reduceIte]
          rw [hsub_k]; push_cast
          exact ⟨by linarith, by linarith⟩
      · have hev1 : (k + 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte] at ih
        simp only [hev1, ↓reduceIte]
        change -cfAbsErr b (k + 1) ≤ (inhomOstrowskiDigitAt b k z : ℝ) * cfAbsErr b k - z ∧
          (inhomOstrowskiDigitAt b k z : ℝ) * cfAbsErr b k - z <
            ((if inhomOstrowskiDigitAt b k z = 0 then b (k + 1) else b (k + 1) - 1 : ℕ) : ℝ) *
              cfAbsErr b (k + 1) + cfAbsErr b (k + 2)
        dsimp [inhomOstrowskiDigitAt]
        simp only [hev, ↓reduceIte]
        by_cases hle : z ≤ cfAbsErr b (k + 1)
        · simp only [hle, ↓reduceIte, Nat.cast_zero, zero_mul, zero_sub]
          exact ⟨by linarith, by linarith [ih.1, hrec_k]⟩
        · simp only [hle, ↓reduceIte]
          push Not at hle
          let t : ℝ := (z - cfAbsErr b (k + 1)) / cfAbsErr b k
          have ht_pos : 0 < t := div_pos (by linarith) hDk_pos
          have ht_le_c : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
          have hc_lt : (Nat.ceil t : ℝ) < t + 1 := Nat.ceil_lt_add_one (le_of_lt ht_pos)
          have hz_hi : z ≤ (Nat.ceil t : ℝ) * cfAbsErr b k + cfAbsErr b (k + 1) := by
            have := (div_le_iff₀ hDk_pos).mp ht_le_c; linarith
          have hz_lo : ((Nat.ceil t : ℝ) - 1) * cfAbsErr b k + cfAbsErr b (k + 1) < z := by
            have h1 : (Nat.ceil t : ℝ) - 1 < t := by linarith
            have := (lt_div_iff₀ hDk_pos).mp h1; linarith
          have hne : Nat.ceil ((z - cfAbsErr b (k + 1)) / cfAbsErr b k) ≠ 0 :=
            ne_of_gt (Nat.ceil_pos.mpr ht_pos)
          dsimp [t] at hz_lo hz_hi
          simp only [hne, ↓reduceIte]
          rw [hsub_k]
          exact ⟨by linarith, by linarith⟩

/-- **Non-Periodic Skew-Product Gauss–Ostrowski Even-Shift Renormalization Theorem**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero `Bad(ℝ)` hypothesis),
every `β ∈ ℝ`, and every `s ≥ 1` with `inhomOstrowskiDigit b β (2 * s - 1) ≠ 0`, setting
`β_{2s} = inhomOstrowskiRem b β (2 * s) / cfAbsErr b (2 * s - 1)`:
- `∀ m : ℕ, inhomOstrowskiRem (cfShift b (2 * s)) β_{2s} m = inhomOstrowskiRem b β (2 * s + m) / cfAbsErr b (2 * s - 1)`, and
- **Exact Digit Shift Conjugacy**:
  `∀ m : ℕ, inhomOstrowskiDigit (cfShift b (2 * s)) β_{2s} m = inhomOstrowskiDigit b β (2 * s + m)`. -/
theorem inhomOstrowski_even_shift_renormalization {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hd_prev : inhomOstrowskiDigit b β (2 * s - 1) ≠ 0) :
    let β_sh : ℝ := inhomOstrowskiRem b β (2 * s) / cfAbsErr b (2 * s - 1)
    (∀ m : ℕ,
      inhomOstrowskiRem (cfShift b (2 * s)) β_sh m =
        inhomOstrowskiRem b β (2 * s + m) / cfAbsErr b (2 * s - 1)) ∧
      (∀ m : ℕ,
        inhomOstrowskiDigit (cfShift b (2 * s)) β_sh m =
          inhomOstrowskiDigit b β (2 * s + m)) := by
  intro β_sh
  let b' : ℕ → ℕ := cfShift b (2 * s)
  let c : ℝ := cfAbsErr b (2 * s - 1)
  have h2s_pos : 1 ≤ 2 * s := by omega
  have hc_pos : 0 < c := cfAbsErr_pos_rn hb (2 * s - 1)
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hcoc : ∀ m : ℕ, cfAbsErr b (2 * s + m) = c * cfAbsErr b' m :=
    fun m => cfAbsErr_gauss_shift_cocycle hb h2s_pos m
  -- Scaling invariance of `inhomOstrowskiDigitAt` at matching parity `(2 * s + m) % 2 = m % 2`
  have hdigit_scale :
      ∀ (m : ℕ) (z : ℝ),
        inhomOstrowskiDigitAt b' m (z / c) = inhomOstrowskiDigitAt b (2 * s + m) z := by
    intro m z
    have hpar : (2 * s + m) % 2 = m % 2 := by omega
    have hD0 : cfAbsErr b (2 * s + m) = c * cfAbsErr b' m := hcoc m
    have hD1 : cfAbsErr b (2 * s + m + 1) = c * cfAbsErr b' (m + 1) := hcoc (m + 1)
    have hlt_iff : (z / c < cfAbsErr b' (m + 1)) ↔ (z < cfAbsErr b (2 * s + m + 1)) := by
      rw [div_lt_iff₀ hc_pos, hD1, mul_comm]
    have hle_iff : (z / c ≤ cfAbsErr b' (m + 1)) ↔ (z ≤ cfAbsErr b (2 * s + m + 1)) := by
      rw [div_le_iff₀ hc_pos, hD1, mul_comm]
    have hquot_eq :
        (z / c - cfAbsErr b' (m + 1)) / cfAbsErr b' m =
          (z - cfAbsErr b (2 * s + m + 1)) / cfAbsErr b (2 * s + m) := by
      rw [hD0, hD1]
      have hDm_ne : cfAbsErr b' m ≠ 0 := ne_of_gt (cfAbsErr_pos_rn (fun n => hb (2 * s + n)) m)
      field_simp [hc_ne, hDm_ne]
    dsimp [inhomOstrowskiDigitAt]
    rw [hpar]
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte]
      by_cases hlt : z < cfAbsErr b (2 * s + m + 1)
      · simp only [hlt_iff.mpr hlt, hlt, ↓reduceIte]
      · have hnot : ¬ (z / c < cfAbsErr b' (m + 1)) := fun h => hlt (hlt_iff.mp h)
        simp only [hnot, hlt, ↓reduceIte, hquot_eq]
    · simp only [hm, ↓reduceIte]
      by_cases hle : z ≤ cfAbsErr b (2 * s + m + 1)
      · simp only [hle_iff.mpr hle, hle, ↓reduceIte]
      · have hnot : ¬ (z / c ≤ cfAbsErr b' (m + 1)) := fun h => hle (hle_iff.mp h)
        simp only [hnot, hle, ↓reduceIte, hquot_eq]
  -- Base case `m = 0`: `0 ≤ β_sh + cfAbsErr b' 0 < 1`
  have hrem_all :
      ∀ m : ℕ, inhomOstrowskiRem b' β_sh m = inhomOstrowskiRem b β (2 * s + m) / c := by
    intro m
    induction m with
    | zero =>
        simp only [Nat.add_zero]
        have hinv := inhomOstrowskiRem_parity_bounds hb β (2 * s)
        dsimp only at hinv
        have h2s_ne0 : 2 * s ≠ 0 := by omega
        have h2s_ev : (2 * s) % 2 = 0 := by omega
        simp only [h2s_ne0, hd_prev, h2s_ev, ↓reduceIte] at hinv
        have hrec_prev := cfAbsErr_rec_rn b (2 * s - 1)
        have hidx1 : 2 * s - 1 + 1 = 2 * s := by omega
        have hidx2 : 2 * s - 1 + 2 = 2 * s + 1 := by omega
        rw [hidx1, hidx2] at hrec_prev
        have hsub :
            ((b (2 * s) - 1 : ℕ) : ℝ) * cfAbsErr b (2 * s) + cfAbsErr b (2 * s + 1) =
              c - cfAbsErr b (2 * s) := by
          dsimp [c]; rw [Nat.cast_sub (hb (2 * s)), Nat.cast_one, hrec_prev]; ring
        rw [hsub] at hinv
        have hD0 : cfAbsErr b (2 * s) = c * cfAbsErr b' 0 := by simpa using hcoc 0
        have hsum_nn : 0 ≤ β_sh + cfAbsErr b' 0 := by
          dsimp [β_sh]
          have h1 : -cfAbsErr b' 0 ≤ inhomOstrowskiRem b β (2 * s) / c := by
            rw [le_div_iff₀ hc_pos]
            linarith [hinv.1, hD0]
          linarith
        have hsum_lt1 : β_sh + cfAbsErr b' 0 < 1 := by
          dsimp [β_sh]
          have h1 : inhomOstrowskiRem b β (2 * s) / c < 1 - cfAbsErr b' 0 := by
            rw [div_lt_iff₀ hc_pos]
            linarith [hinv.2, hD0]
          linarith
        have hfract : Int.fract (β_sh + cfAbsErr b' 0) = β_sh + cfAbsErr b' 0 :=
          Int.fract_eq_iff.mpr ⟨hsum_nn, hsum_lt1, ⟨0, by simp⟩⟩
        dsimp [inhomOstrowskiRem]
        change Int.fract (β_sh + cfAbsErr b' 0) - cfAbsErr b' 0 = β_sh
        rw [hfract]; ring
    | succ k ih =>
        change (inhomOstrowskiDigitAt b' k (inhomOstrowskiRem b' β_sh k) : ℝ) * cfAbsErr b' k -
          inhomOstrowskiRem b' β_sh k = _
        rw [ih, hdigit_scale k (inhomOstrowskiRem b β (2 * s + k))]
        have hstep :
            inhomOstrowskiRem b β (2 * s + (k + 1)) =
              (inhomOstrowskiDigitAt b (2 * s + k) (inhomOstrowskiRem b β (2 * s + k)) : ℝ) *
                cfAbsErr b (2 * s + k) - inhomOstrowskiRem b β (2 * s + k) := by
          rw [show 2 * s + (k + 1) = (2 * s + k) + 1 by omega]; rfl
        rw [hstep, hcoc k]
        field_simp [hc_ne]
  refine ⟨hrem_all, fun m => ?_⟩
  change inhomOstrowskiDigitAt b' m (inhomOstrowskiRem b' β_sh m) =
    inhomOstrowskiDigitAt b (2 * s + m) (inhomOstrowskiRem b β (2 * s + m))
  rw [hrem_all m]
  exact hdigit_scale m (inhomOstrowskiRem b β (2 * s + m))

/-! ## Section 2: Homoclinic Tail-Coalescence (Exact Synchronization of `β + M θ + K` to Infinity) -/

/-- **Exact Integer-Shift Invariance of Inhomogeneous Ostrowski Remainders and Digits**:
for **every** `b : ℕ → ℕ`, every `β ∈ ℝ`, every `K : ℤ`, and every `m : ℕ`, adding `(K : ℝ)` leaves
both `inhomOstrowskiRem` and `inhomOstrowskiDigit` identically unchanged. -/
theorem inhomOstrowskiDigit_add_int (b : ℕ → ℕ) (β : ℝ) (K : ℤ) :
    (∀ m : ℕ, inhomOstrowskiRem b (β + (K : ℝ)) m = inhomOstrowskiRem b β m) ∧
      (∀ m : ℕ, inhomOstrowskiDigit b (β + (K : ℝ)) m = inhomOstrowskiDigit b β m) := by
  have hrem : ∀ m : ℕ, inhomOstrowskiRem b (β + (K : ℝ)) m = inhomOstrowskiRem b β m := by
    intro m
    induction m with
    | zero =>
        dsimp [inhomOstrowskiRem]
        congr 1
        rw [Int.fract_eq_iff]
        refine ⟨Int.fract_nonneg _, Int.fract_lt_one _, ⟨⌊β + cfAbsErr b 0⌋ + K, ?_⟩⟩
        push_cast
        linarith [Int.fract_add_floor (β + cfAbsErr b 0)]
    | succ k ih =>
        dsimp [inhomOstrowskiRem]
        rw [ih]
  exact ⟨hrem, fun m => by dsimp [inhomOstrowskiDigit]; rw [hrem m]⟩

/-- **Homoclinic Tail-Coalescence Theorem (`β + M · cfReal b + K`)**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero `Bad(ℝ)` hypothesis),
every `β ∈ ℝ`, every `M K : ℤ`, and every scale `N ≥ 1`, if at index `N`:
- `0 ≤ (inhomOstrowskiConv b β N : ℤ) + M` and `(inhomOstrowskiConv b β N : ℤ) + M < (cfDen b N : ℤ)`,
- `d_N(β) = 0`, `d_{N+1}(β) = 0`, and `d_{N+2}(β) = 0`,
then for `β' = β + (M : ℝ) * cfReal b + (K : ℝ)`:
1. `(inhomOstrowskiConv b β' N : ℤ) = (inhomOstrowskiConv b β N : ℤ) + M`,
2. `inhomOstrowskiRem b β' N = inhomOstrowskiRem b β N` (**literal real equality**), and
3. **Exact Synchronization to Infinity**:
   `∀ m ≥ N, inhomOstrowskiRem b β' m = inhomOstrowskiRem b β m ∧ inhomOstrowskiDigit b β' m = inhomOstrowskiDigit b β m`! -/
theorem inhomOstrowski_homoclinic_tail_coalescence {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) (M K : ℤ) {N : ℕ} (hN : 1 ≤ N)
    (hlo : 0 ≤ (inhomOstrowskiConv b β N : ℤ) + M)
    (hhi : (inhomOstrowskiConv b β N : ℤ) + M < (cfDen b N : ℤ))
    (hz0 : inhomOstrowskiDigit b β N = 0)
    (hz1 : inhomOstrowskiDigit b β (N + 1) = 0)
    (hz2 : inhomOstrowskiDigit b β (N + 2) = 0) :
    let β' : ℝ := β + (M : ℝ) * cfReal b + (K : ℝ)
    (inhomOstrowskiConv b β' N : ℤ) = (inhomOstrowskiConv b β N : ℤ) + M ∧
      inhomOstrowskiRem b β' N = inhomOstrowskiRem b β N ∧
      (∀ m : ℕ, N ≤ m →
        inhomOstrowskiRem b β' m = inhomOstrowskiRem b β m ∧
          inhomOstrowskiDigit b β' m = inhomOstrowskiDigit b β m) := by
  intro β'
  let q_star : ℕ := ((inhomOstrowskiConv b β N : ℤ) + M).toNat
  have hq_star_z : (q_star : ℤ) = (inhomOstrowskiConv b β N : ℤ) + M :=
    Int.toNat_of_nonneg hlo
  have hq_star_r : (q_star : ℝ) = (inhomOstrowskiConv b β N : ℝ) + (M : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) hq_star_z
    push_cast at this; exact this
  have hq_star_lt : q_star < cfDen b N := by
    have : (q_star : ℤ) < (cfDen b N : ℤ) := by rwa [hq_star_z]
    exact_mod_cast this
  -- Exact telescoping at `N` for `β` gives `(q_star * θ - β') - (K_N(β) - K) = (-1)^{N+1} z_N(β)`
  have htel_β := (inhomOstrowskiDigit_spec hb β).2.2.2.1 N
  let K_star : ℤ := inhomOstrowskiShift b β N - K
  have hid_star :
      ((q_star : ℝ) * cfReal b - β') - (K_star : ℝ) =
        (-1 : ℝ) ^ (N + 1) * inhomOstrowskiRem b β N := by
    dsimp [β', K_star]
    rw [hq_star_r]
    push_cast
    linarith
  -- Bound `|z_N(β)| ≤ cfAbsErr b (N + 2) < cfAbsErr b (N + 1)` via the 3-zero buffer
  have hzero3 : ∀ k, N ≤ k → k < N + 3 → inhomOstrowskiDigit b β k = 0 := by
    intro k hk1 hk2
    have : k = N ∨ k = N + 1 ∨ k = N + 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact hz0
    · exact hz1
    · exact hz2
  have hrem_abs_eq := (inhomOstrowski_approx_of_zero_run hb β (by omega : 1 ≤ N + 3) hzero3).1
  have hz3_bd := (inhomOstrowskiDigit_spec hb β).2.2.2.2 (N + 3) (by omega)
  have hzN_le_D2 : |inhomOstrowskiRem b β N| ≤ cfAbsErr b (N + 2) := by
    rw [hrem_abs_eq]
    simpa using hz3_bd.1
  have hD2_lt_D1 : cfAbsErr b (N + 2) < cfAbsErr b (N + 1) := by
    have hrec := cfAbsErr_rec_rn b (N + 1)
    have h2_pos := cfAbsErr_pos_rn hb (N + 2)
    have h3_pos := cfAbsErr_pos_rn hb (N + 3)
    have hb_ge1 : (1 : ℝ) ≤ (b (N + 2) : ℝ) := by exact_mod_cast hb (N + 2)
    have hmul : cfAbsErr b (N + 2) ≤ (b (N + 2) : ℝ) * cfAbsErr b (N + 2) :=
      le_mul_of_one_le_left (le_of_lt h2_pos) hb_ge1
    linarith
  have hnd_star : nearestIntDist ((q_star : ℝ) * cfReal b - β') < cfAbsErr b (N + 1) := by
    have hle := nearestIntDist_le_abs_sub_int ((q_star : ℝ) * cfReal b - β') K_star
    rw [hid_star, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hle
    exact lt_of_le_of_lt (le_trans hle hzN_le_D2) hD2_lt_D1
  -- Apply Phase 21's `inhomOstrowskiDigit_match_and_zero_run_of_approx` at `K_idx = N - 1`, `L = 1`
  let K_idx : ℕ := N - 1
  have hK1 : K_idx + 1 = N := by omega
  have hK11 : K_idx + 1 + 1 = N + 1 := by omega
  have hq_K : q_star < cfDen b (K_idx + 1) := by rwa [hK1]
  have hnd_K : nearestIntDist ((q_star : ℝ) * cfReal b - β') < cfAbsErr b (K_idx + 1 + 1) := by
    rwa [hK11]
  obtain ⟨hmatch_low, hzero_N'⟩ :=
    inhomOstrowskiDigit_match_and_zero_run_of_approx hb β' hq_K le_rfl hnd_K
  -- Therefore `inhomOstrowskiConv b β' N = q_star`!
  have hconv_eq : inhomOstrowskiConv b β' N = q_star := by
    obtain ⟨habove_q, hsum_q, _, _, _⟩ := ostrowskiDigit_spec hb q_star
    -- For `m ≥ N`, `ostrowskiDigit b q_star m = 0` since `q_star < cfDen b N`
    have hhigh_q : ∀ m, N ≤ m → ostrowskiDigit b q_star m = 0 := by
      intro m hm
      by_cases hgt : q_star + 1 < m
      · exact habove_q m hgt
      · by_contra hne
        have hd1 : 1 ≤ ostrowskiDigit b q_star m := Nat.one_le_iff_ne_zero.mpr hne
        have hm_mem : m ∈ Finset.range (q_star + 2) := Finset.mem_range.mpr (by omega)
        have hle_sum := Finset.single_le_sum
          (f := fun k => ostrowskiDigit b q_star k * cfDen b k)
          (fun _ _ => Nat.zero_le _) hm_mem
        rw [hsum_q] at hle_sum
        have hQ_mono_all : ∀ k : ℕ, cfDen b N ≤ cfDen b (N + k) := by
          intro k
          induction k with
          | zero => simp
          | succ s ih =>
              have hstep : cfDen b (N + s) ≤ cfDen b (N + s + 1) := by
                rcases eq_zero_or_pos (N + s) with hz | hp
                · rw [hz]; dsimp [cfDen]; exact hb 0
                · let j : ℕ := N + s - 1
                  have hj1 : N + s = j + 1 := by omega
                  rw [hj1]
                  have hr : cfDen b (j + 2) = b (j + 1) * cfDen b (j + 1) + cfDen b j := rfl
                  have hm1 : cfDen b (j + 1) ≤ b (j + 1) * cfDen b (j + 1) :=
                    Nat.le_mul_of_pos_left _ (hb (j + 1))
                  rw [hr]; omega
              rw [show N + (s + 1) = N + s + 1 by omega]
              exact le_trans ih hstep
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hm
        have hQ_mono : cfDen b N ≤ cfDen b m := ht ▸ hQ_mono_all t
        have hmul_ge : cfDen b m ≤ ostrowskiDigit b q_star m * cfDen b m :=
          Nat.le_mul_of_pos_left _ hd1
        omega
    let W : ℕ := max N (q_star + 2)
    have h1 :
        inhomOstrowskiConv b β' N = ∑ m ∈ Finset.range N, ostrowskiDigit b q_star m * cfDen b m := by
      dsimp [inhomOstrowskiConv]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_range] at hm
      rw [hmatch_low m (by omega)]
    have h2 :
        (∑ m ∈ Finset.range N, ostrowskiDigit b q_star m * cfDen b m) =
          ∑ m ∈ Finset.range W, ostrowskiDigit b q_star m * cfDen b m := by
      apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
      intro x _ hx_not
      rw [Finset.mem_range] at hx_not
      rw [hhigh_q x (by omega), zero_mul]
    have h3 :
        (∑ m ∈ Finset.range (q_star + 2), ostrowskiDigit b q_star m * cfDen b m) =
          ∑ m ∈ Finset.range W, ostrowskiDigit b q_star m * cfDen b m := by
      apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
      intro x _ hx_not
      rw [Finset.mem_range] at hx_not
      rw [habove_q x (by omega), zero_mul]
    rw [h1, h2, ← h3, hsum_q]
  -- Compare `htel_β'` with `hid_star`: since `|z_N(β')| < 1 / 2` and `|z_N(β)| < 1 / 2`, `z_N(β') = z_N(β)`!
  have htel_β' := (inhomOstrowskiDigit_spec hb β').2.2.2.1 N
  rw [hconv_eq] at htel_β'
  have hdN'_zero : inhomOstrowskiDigit b β' N = 0 := hzero_N' N (by omega) (by omega)
  have hzN'_abs_eq : |inhomOstrowskiRem b β' N| = |inhomOstrowskiRem b β' (N + 1)| := by
    have hstep : inhomOstrowskiRem b β' (N + 1) =
        (inhomOstrowskiDigit b β' N : ℝ) * cfAbsErr b N - inhomOstrowskiRem b β' N := rfl
    rw [hstep, hdN'_zero, Nat.cast_zero, zero_mul, zero_sub, abs_neg]
  have hzN1'_bd := (inhomOstrowskiDigit_spec hb β').2.2.2.2 (N + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hzN1'_bd
  have hQN1_ge2 : (2 : ℝ) ≤ (cfDen b (N + 1) : ℝ) := by
    have hge : ∀ k : ℕ, 2 ≤ cfDen b (k + 2) := by
      intro k
      induction k with
      | zero =>
          change 2 ≤ b 1 * b 0 + 1
          have : 1 ≤ b 1 * b 0 := Nat.mul_pos (hb 1) (hb 0)
          omega
      | succ s ih =>
          have hrec : cfDen b (s + 1 + 2) = b (s + 2) * cfDen b (s + 2) + cfDen b (s + 1) := rfl
          have hm1 : cfDen b (s + 2) ≤ b (s + 2) * cfDen b (s + 2) :=
            Nat.le_mul_of_pos_left _ (hb (s + 2))
          rw [hrec]; omega
    have hN2 : 2 ≤ cfDen b (N + 1) := by
      rw [show N + 1 = (N - 1) + 2 by omega]
      exact hge (N - 1)
    exact_mod_cast hN2
  have hzN'_lt_half : |inhomOstrowskiRem b β' N| < 1 / 2 := by
    rw [hzN'_abs_eq]
    have hlt_inv : |inhomOstrowskiRem b β' (N + 1)| < 1 / (cfDen b (N + 1) : ℝ) :=
      lt_of_le_of_lt hzN1'_bd.1 hzN1'_bd.2
    exact lt_of_lt_of_le hlt_inv (one_div_le_one_div_of_le two_pos hQN1_ge2)
  have hzN_lt_half : |inhomOstrowskiRem b β N| < 1 / 2 := by
    have hD1_lt : cfAbsErr b (N + 1) < 1 / (cfDen b (N + 2) : ℝ) :=
      ((inhomOstrowskiDigit_spec hb β).2.2.2.2 (N + 2) (by omega)).2
    have hQN2_ge2 : (2 : ℝ) ≤ (cfDen b (N + 2) : ℝ) := by
      have hrec : cfDen b (N + 2) = b (N + 1) * cfDen b (N + 1) + cfDen b N := rfl
      have hm1 : cfDen b (N + 1) ≤ b (N + 1) * cfDen b (N + 1) :=
        Nat.le_mul_of_pos_left _ (hb (N + 1))
      have hle : (cfDen b (N + 1) : ℝ) ≤ (cfDen b (N + 2) : ℝ) := by
        exact_mod_cast (by rw [hrec]; omega : cfDen b (N + 1) ≤ cfDen b (N + 2))
      exact le_trans hQN1_ge2 hle
    exact lt_trans (lt_of_le_of_lt hzN_le_D2 hD2_lt_D1)
      (lt_of_lt_of_le hD1_lt (one_div_le_one_div_of_le two_pos hQN2_ge2))
  have hrem_eq_N : inhomOstrowskiRem b β' N = inhomOstrowskiRem b β N := by
    let ΔK : ℤ := (-1 : ℤ) ^ (N + 1) * (K_star - inhomOstrowskiShift b β' N)
    have hdiff_int : inhomOstrowskiRem b β' N - inhomOstrowskiRem b β N = (ΔK : ℝ) := by
      have hev : ((-1 : ℝ) ^ (N + 1)) * ((-1 : ℝ) ^ (N + 1)) = 1 := by
        rw [← pow_add, show (N + 1) + (N + 1) = 2 * (N + 1) by omega, pow_mul]; norm_num
      dsimp [ΔK]
      push_cast
      calc inhomOstrowskiRem b β' N - inhomOstrowskiRem b β N
          = ((-1 : ℝ) ^ (N + 1) * (-1 : ℝ) ^ (N + 1)) *
              (inhomOstrowskiRem b β' N - inhomOstrowskiRem b β N) := by rw [hev, one_mul]
        _ = (-1 : ℝ) ^ (N + 1) *
              ((-1 : ℝ) ^ (N + 1) * inhomOstrowskiRem b β' N -
                (-1 : ℝ) ^ (N + 1) * inhomOstrowskiRem b β N) := by ring
        _ = (-1 : ℝ) ^ (N + 1) * ((K_star : ℝ) - (inhomOstrowskiShift b β' N : ℝ)) := by
              rw [← htel_β', ← hid_star]; ring
    have habs_lt1 : |(ΔK : ℝ)| < 1 := by
      rw [← hdiff_int]
      have htri := abs_add_le (inhomOstrowskiRem b β' N) (-inhomOstrowskiRem b β N)
      rw [← sub_eq_add_neg, abs_neg] at htri
      linarith
    have hΔK_0 : ΔK = 0 := by
      have hlt_z : |ΔK| < 1 := by
        have hr : ((|ΔK| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; exact habs_lt1
        exact_mod_cast hr
      have hbounds := abs_lt.mp hlt_z
      omega
    rw [hΔK_0, Int.cast_zero] at hdiff_int
    linarith
  have hconv_z : (inhomOstrowskiConv b β' N : ℤ) = (inhomOstrowskiConv b β N : ℤ) + M := by
    rw [hconv_eq, hq_star_z]
  refine ⟨hconv_z, hrem_eq_N, fun m hm => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsync_t : inhomOstrowskiRem b β' (N + t) = inhomOstrowskiRem b β (N + t) := by
    induction t with
    | zero => simpa using hrem_eq_N
    | succ s ih =>
        have ih_s := ih (Nat.le_add_right N s)
        change (inhomOstrowskiDigitAt b (N + s) (inhomOstrowskiRem b β' (N + s)) : ℝ) *
            cfAbsErr b (N + s) - inhomOstrowskiRem b β' (N + s) =
          (inhomOstrowskiDigitAt b (N + s) (inhomOstrowskiRem b β (N + s)) : ℝ) *
            cfAbsErr b (N + s) - inhomOstrowskiRem b β (N + s)
        rw [ih_s]
  exact ⟨hsync_t, by dsimp [inhomOstrowskiDigit]; rw [hsync_t]⟩

/-! ## Section 3: Universal `ℤα + ℤ` Gauss-Window Invariance & Pell-Unit `(3 + 2 √2)^s` Digit-Shift Conjugacy -/

/-- **Universal `Bad(ℝ)`-Free `ℤα + ℤ` Invariance of 2D Gauss-Window Origin Clustering**:
for **every** irrational `α ∈ ℝ \\ ℚ`, **every** `β ∈ ℝ`, and **every** `M, K ∈ ℤ`,
`GaussWindowOriginCluster α (β + M α + K) ↔ GaussWindowOriginCluster α β`. -/
theorem gaussWindowOriginCluster_add_int_linear_iff
    {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (β : ℝ) (M K : ℤ) :
    GaussWindowOriginCluster α (β + (M : ℝ) * α + (K : ℝ)) ↔
      GaussWindowOriginCluster α β := by
  have hdir :
      ∀ (γ : ℝ) (M' K' : ℤ),
        GaussWindowOriginCluster α γ →
          GaussWindowOriginCluster α (γ + (M' : ℝ) * α + (K' : ℝ)) := by
    intro γ M' K' hcl δ hδ K₀
    have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
      intro r hr; apply hirr (r + (⌊α⌋ : ℚ)); push_cast; rw [hr]; exact Int.fract_add_floor α
    have hf0 : 0 < Int.fract α :=
      lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
    have hf1 : Int.fract α < 1 := Int.fract_lt_one α
    let b : ℕ → ℕ := gaussPQ (Int.fract α)
    have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
    have hcf : cfReal b = Int.fract α := cfReal_gaussPQ_eq hfirr hf0 hf1
    let C_M : ℝ := |(M' : ℝ)| + 1
    have hCM_pos : 0 < C_M := by positivity
    let K₁ : ℕ := max K₀ (Nat.ceil (2 * C_M / δ) + 1)
    obtain ⟨k, hk_ge, hmax_lt⟩ := hcl (δ / 2) (half_pos hδ) K₁
    have hk_ge_K0 : K₀ ≤ k := le_trans (le_max_left _ _) hk_ge
    have hk_ge_thr : Nat.ceil (2 * C_M / δ) + 1 ≤ k := le_trans (le_max_right _ _) hk_ge
    have hstep_idx :
        ∀ j : ℕ, k ≤ j →
          nearestIntDist ((gaussConvDen α j : ℝ) * (γ + (M' : ℝ) * α + (K' : ℝ))) <
            nearestIntDist ((gaussConvDen α j : ℝ) * γ) + δ / 2 := by
      intro j hj
      let Q_j : ℕ := gaussConvDen α j
      have hQj_ge_j : j ≤ Q_j := by
        suffices hrec_ge : ∀ n : ℕ, n ≤ cfDen b n ∧ n + 1 ≤ cfDen b (n + 1) from (hrec_ge j).1
        intro n
        induction n with
        | zero => exact ⟨Nat.zero_le _, by dsimp [cfDen]; exact hb 0⟩
        | succ m ih =>
            refine ⟨ih.2, ?_⟩
            have hr : cfDen b (m + 2) = b (m + 1) * cfDen b (m + 1) + cfDen b m := rfl
            have hp : 1 ≤ cfDen b m := (cfDen_pos hb m).1
            have hm : m + 1 ≤ b (m + 1) * cfDen b (m + 1) :=
              le_trans ih.2 (Nat.le_mul_of_pos_left _ (hb (m + 1)))
            rw [hr]; omega
      have hQj_gt : 2 * C_M / δ < (Q_j : ℝ) := by
        have h1 := Nat.le_ceil (2 * C_M / δ)
        have h2 : Nat.ceil (2 * C_M / δ) + 1 ≤ Q_j := le_trans hk_ge_thr (le_trans hj hQj_ge_j)
        have h2r : (Nat.ceil (2 * C_M / δ) : ℝ) + 1 ≤ (Q_j : ℝ) := by exact_mod_cast h2
        linarith
      have hQj_pos : (0 : ℝ) < (Q_j : ℝ) :=
        lt_trans (div_pos (mul_pos two_pos hCM_pos) hδ) hQj_gt
      -- Bound `‖(Q_j : ℝ) * α‖ < 1 / Q_j`
      have hQj_α_lt : nearestIntDist ((Q_j : ℝ) * α) < 1 / (Q_j : ℝ) := by
        have hdet := cfDen_cfAbsErr_fundamental_det b j
        have hDj_pos := cfAbsErr_pos_rn hb j
        have hDj1_pos := cfAbsErr_pos_rn hb (j + 1)
        let P_j : ℤ := ⌊α⌋ * (Q_j : ℤ) + (cfNum b j : ℤ)
        have herr : |(Q_j : ℝ) * α - (P_j : ℝ)| = cfAbsErr b j := by
          have hid : (Q_j : ℝ) * α - (P_j : ℝ) = (cfDen b j : ℝ) * cfReal b - (cfNum b j : ℝ) := by
            have h1 := Int.fract_add_floor α
            rw [← hcf] at h1
            dsimp [P_j, Q_j, gaussConvDen, b]; push_cast
            linarith [congrArg ((cfDen b j : ℝ) * ·) h1]
          rw [hid]
          have hs : cfAbsErr b j = (-1 : ℝ) ^ j * ((cfDen b j : ℝ) * cfReal b - (cfNum b j : ℝ)) := rfl
          have hev : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
            rw [← pow_add, show j + j = 2 * j by omega, pow_mul]; norm_num
          have hmul : (-1 : ℝ) ^ j * cfAbsErr b j = (cfDen b j : ℝ) * cfReal b - (cfNum b j : ℝ) := by
            rw [hs, ← mul_assoc, hev, one_mul]
          rw [← hmul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hDj_pos]
        have hle1 := nearestIntDist_le_abs_sub_int ((Q_j : ℝ) * α) P_j
        rw [herr] at hle1
        have hQj_le : (cfDen b j : ℝ) ≤ (cfDen b (j + 1) : ℝ) := by
          rcases j with _ | m
          · dsimp [cfDen]; exact_mod_cast hb 0
          · have hr : cfDen b (m + 2) = b (m + 1) * cfDen b (m + 1) + cfDen b m := rfl
            have hm1 : cfDen b (m + 1) ≤ b (m + 1) * cfDen b (m + 1) :=
              Nat.le_mul_of_pos_left _ (hb (m + 1))
            exact_mod_cast (by rw [hr]; omega : cfDen b (m + 1) ≤ cfDen b (m + 2))
        have hQD_lt1 : (Q_j : ℝ) * cfAbsErr b j < 1 := by
          have hcf_pos : (0 : ℝ) < (cfDen b j : ℝ) := hQj_pos
          dsimp [Q_j, gaussConvDen, b]
          calc (cfDen b j : ℝ) * cfAbsErr b j
              ≤ (cfDen b (j + 1) : ℝ) * cfAbsErr b j :=
                mul_le_mul_of_nonneg_right hQj_le (le_of_lt hDj_pos)
            _ < 1 := by nlinarith [mul_pos hcf_pos hDj1_pos]
        exact lt_of_le_of_lt hle1 ((lt_div_iff₀ hQj_pos).mpr (by rwa [mul_comm]))
      -- Triangle inequality for `nearestIntDist`
      let R_γ : ℤ := round ((Q_j : ℝ) * γ)
      let R_α : ℤ := round ((Q_j : ℝ) * α)
      let R_tot : ℤ := R_γ + M' * R_α + (Q_j : ℤ) * K'
      have hid_tot :
          (Q_j : ℝ) * (γ + (M' : ℝ) * α + (K' : ℝ)) - (R_tot : ℝ) =
            ((Q_j : ℝ) * γ - (R_γ : ℝ)) + (M' : ℝ) * ((Q_j : ℝ) * α - (R_α : ℝ)) := by
        dsimp [R_tot]; push_cast; ring
      have hle_tot := nearestIntDist_le_abs_sub_int
        ((Q_j : ℝ) * (γ + (M' : ℝ) * α + (K' : ℝ))) R_tot
      rw [hid_tot] at hle_tot
      have htri := abs_add_le ((Q_j : ℝ) * γ - (R_γ : ℝ))
        ((M' : ℝ) * ((Q_j : ℝ) * α - (R_α : ℝ)))
      rw [abs_mul] at htri
      have hnd_γ : |(Q_j : ℝ) * γ - (R_γ : ℝ)| = nearestIntDist ((Q_j : ℝ) * γ) := rfl
      have hnd_α : |(Q_j : ℝ) * α - (R_α : ℝ)| = nearestIntDist ((Q_j : ℝ) * α) := rfl
      rw [hnd_γ, hnd_α] at htri
      have hM_err : |(M' : ℝ)| * nearestIntDist ((Q_j : ℝ) * α) < δ / 2 := by
        have h1 : |(M' : ℝ)| * nearestIntDist ((Q_j : ℝ) * α) < C_M * (1 / (Q_j : ℝ)) := by
          have hM_lt : |(M' : ℝ)| < C_M := by dsimp [C_M]; linarith
          exact mul_lt_mul_of_nonneg_of_pos' (le_of_lt hM_lt) hQj_α_lt (abs_nonneg _) hCM_pos
        have h2 : C_M / (Q_j : ℝ) < δ / 2 := by
          rw [div_lt_iff₀ hQj_pos]
          have := (div_lt_iff₀ hδ).mp hQj_gt
          linarith
        rw [mul_one_div] at h1
        exact lt_trans h1 h2
      dsimp [Q_j] at hle_tot htri hM_err
      linarith
    have h0 := hstep_idx k le_rfl
    have h1 := hstep_idx (k + 1) (Nat.le_succ k)
    have hk0_lt : nearestIntDist ((gaussConvDen α k : ℝ) * γ) < δ / 2 :=
      lt_of_le_of_lt (le_max_left _ _) hmax_lt
    have hk1_lt : nearestIntDist ((gaussConvDen α (k + 1) : ℝ) * γ) < δ / 2 :=
      lt_of_le_of_lt (le_max_right _ _) hmax_lt
    exact ⟨k, hk_ge_K0, max_lt (by linarith) (by linarith)⟩
  constructor
  · intro h
    have hback := hdir (β + (M : ℝ) * α + (K : ℝ)) (-M) (-K) h
    have hid : (β + (M : ℝ) * α + (K : ℝ)) + ((-M : ℤ) : ℝ) * α + ((-K : ℤ) : ℝ) = β := by
      push_cast; ring
    rwa [hid] at hback
  · exact hdir β M K

/-- **Pell-Unit `(3 + 2 √2)^s` Exact Digit-Shift Renormalization & Homoclinic Synchronization**:
for **every** `β ∈ ℝ` (in particular `β = √3`, where `(3 + 2 √2)^s √3 ∈ ℤ√3 + ℤ√6 ⊂ ℤ[√2, √3]`)
and every `s ≥ 1` with `inhomOstrowskiDigitReal (Real.sqrt 2) β (2 * s - 1) ≠ 0`, there exist
integers `M, A ∈ ℤ` such that for `β_{2s} = (3 + 2 √2)^s β + M (√2 - 1) + A`:
1. **Exact Global Digit Shift**:
   `∀ m : ℕ, inhomOstrowskiDigitReal (Real.sqrt 2) β_{2s} m = inhomOstrowskiDigitReal (Real.sqrt 2) β (2 * s + m)`,
2. **Direct Synchronization to Pure Unit Product `(3 + 2 √2)^s β`**:
   for every `N ≥ 1` with `0 ≤ q_N(β_{2s}) - M < Q_N(√2)` and
   `d_{2s + N}(β) = d_{2s + N + 1}(β) = d_{2s + N + 2}(β) = 0`,
   `∀ m ≥ N, inhomOstrowskiDigitReal (Real.sqrt 2) ((3 + 2 * Real.sqrt 2) ^ s * β) m = inhomOstrowskiDigitReal (Real.sqrt 2) β (2 * s + m)`! -/
theorem sqrt2_pell_unit_exact_digit_shift_renormalization
    (β : ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hd_prev : inhomOstrowskiDigitReal (Real.sqrt 2) β (2 * s - 1) ≠ 0) :
    let b₂ : ℕ → ℕ := gaussPQ (Int.fract (Real.sqrt 2))
    ∃ M A : ℤ,
      let β_sh : ℝ := (3 + 2 * Real.sqrt 2) ^ s * β + (M : ℝ) * (Real.sqrt 2 - 1) + (A : ℝ)
      (∀ m : ℕ,
        inhomOstrowskiDigitReal (Real.sqrt 2) β_sh m =
          inhomOstrowskiDigitReal (Real.sqrt 2) β (2 * s + m)) ∧
      (∀ N : ℕ, 1 ≤ N →
        0 ≤ (inhomOstrowskiConv b₂ β_sh N : ℤ) - M →
        (inhomOstrowskiConv b₂ β_sh N : ℤ) - M < (cfDen b₂ N : ℤ) →
        inhomOstrowskiDigitReal (Real.sqrt 2) β (2 * s + N) = 0 →
        inhomOstrowskiDigitReal (Real.sqrt 2) β (2 * s + N + 1) = 0 →
        inhomOstrowskiDigitReal (Real.sqrt 2) β (2 * s + N + 2) = 0 →
        ∀ m : ℕ, N ≤ m →
          inhomOstrowskiDigitReal (Real.sqrt 2) ((3 + 2 * Real.sqrt 2) ^ s * β) m =
            inhomOstrowskiDigitReal (Real.sqrt 2) β (2 * s + m)) := by
  intro b₂
  have hb₂_eq : b₂ = fun _ => 2 := by
    funext n
    have h1 := gaussPQ_fract_sqrt_sq_add_one (a := 1) le_rfl n
    norm_num at h1; exact h1
  have hb₂ : ∀ n, 1 ≤ b₂ n := fun n => by rw [hb₂_eq]; norm_num
  have hshift_eq : cfShift b₂ (2 * s) = b₂ := by
    funext n; rw [hb₂_eq]; rfl
  obtain ⟨hθ_eq, herr_pow, _⟩ :=
    metallic_ostrowski_greens_kernel_closed_form (c := 2) (by norm_num)
  have hsqrt8 : Real.sqrt (((2 : ℕ) : ℝ) ^ 2 + 4) = 2 * Real.sqrt 2 := by
    have h1 : (((2 : ℕ) : ℝ) ^ 2 + 4 : ℝ) = (2 : ℝ) ^ 2 * 2 := by norm_num
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  let θ : ℝ := Real.sqrt 2 - 1
  have hθ_cf : cfReal b₂ = θ := by
    rw [hb₂_eq, hθ_eq, hsqrt8]; dsimp [θ]; ring
  have hD_2s1 : cfAbsErr b₂ (2 * s - 1) = θ ^ (2 * s) := by
    rw [hb₂_eq, herr_pow (2 * s - 1), ← hb₂_eq, hθ_cf, show 2 * s - 1 + 1 = 2 * s by omega]
  have hunit_inv : (3 + 2 * Real.sqrt 2) * θ ^ 2 = 1 := by
    dsimp [θ]
    calc (3 + 2 * Real.sqrt 2) * (Real.sqrt 2 - 1) ^ 2
        = (3 + 2 * Real.sqrt 2) * (Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1) := by ring
      _ = (3 + 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) := by
          rw [Real.sq_sqrt (by norm_num)]; ring
      _ = 9 - 4 * Real.sqrt 2 ^ 2 := by ring
      _ = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hpow_inv : (3 + 2 * Real.sqrt 2) ^ s * θ ^ (2 * s) = 1 := by
    rw [show 2 * s = 2 * s by rfl, pow_mul θ 2 s, ← mul_pow, hunit_inv, one_pow]
  have hθ_ne : θ ^ (2 * s) ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hpow_inv; norm_num at hpow_inv
  have hdiv_eq_mul :
      inhomOstrowskiRem b₂ β (2 * s) / cfAbsErr b₂ (2 * s - 1) =
        (3 + 2 * Real.sqrt 2) ^ s * inhomOstrowskiRem b₂ β (2 * s) := by
    rw [hD_2s1, div_eq_iff hθ_ne]
    symm
    calc (3 + 2 * Real.sqrt 2) ^ s * inhomOstrowskiRem b₂ β (2 * s) * θ ^ (2 * s)
        = ((3 + 2 * Real.sqrt 2) ^ s * θ ^ (2 * s)) * inhomOstrowskiRem b₂ β (2 * s) := by ring
      _ = inhomOstrowskiRem b₂ β (2 * s) := by rw [hpow_inv, one_mul]
  -- Express `z_{2s}(β) = β + K_{2s}(β) - q_{2s}(β) θ`
  have htel := (inhomOstrowskiDigit_spec hb₂ β).2.2.2.1 (2 * s)
  rw [hθ_cf] at htel
  have hod_pow : (-1 : ℝ) ^ (2 * s + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [hod_pow] at htel
  have hz_expr :
      inhomOstrowskiRem b₂ β (2 * s) =
        β + -(inhomOstrowskiConv b₂ β (2 * s) : ℝ) * θ +
          (inhomOstrowskiShift b₂ β (2 * s) : ℝ) := by
    linarith
  -- Closure of `ℤθ + ℤ` under multiplication by `(3 + 2 √2)^s = (5 + 2 θ)^s`
  have hθ_quad : θ ^ 2 = 1 - 2 * θ := by
    dsimp [θ]
    calc (Real.sqrt 2 - 1) ^ 2 = Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1 := by ring
      _ = 1 - 2 * (Real.sqrt 2 - 1) := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hunit_θ : 3 + 2 * Real.sqrt 2 = 5 + 2 * θ := by dsimp [θ]; ring
  have hmod_pow :
      ∀ (k : ℕ) (x y : ℤ),
        ∃ M A : ℤ, (3 + 2 * Real.sqrt 2) ^ k * ((x : ℝ) * θ + (y : ℝ)) =
          (M : ℝ) * θ + (A : ℝ) := by
    intro k
    induction k with
    | zero =>
        intro x y; exact ⟨x, y, by simp⟩
    | succ r ih =>
        intro x y
        obtain ⟨M₀, A₀, h₀⟩ := ih x y
        refine ⟨M₀ + 2 * A₀, 5 * A₀ + 2 * M₀, ?_⟩
        rw [pow_succ', mul_assoc, h₀, hunit_θ]
        push_cast
        calc (5 + 2 * θ) * ((M₀ : ℝ) * θ + (A₀ : ℝ))
            = 5 * (M₀ : ℝ) * θ + 5 * (A₀ : ℝ) + 2 * (M₀ : ℝ) * θ ^ 2 + 2 * (A₀ : ℝ) * θ := by ring
          _ = 5 * (M₀ : ℝ) * θ + 5 * (A₀ : ℝ) + 2 * (M₀ : ℝ) * (1 - 2 * θ) + 2 * (A₀ : ℝ) * θ := by
              rw [hθ_quad]
          _ = ((M₀ : ℝ) + 2 * (A₀ : ℝ)) * θ + (5 * (A₀ : ℝ) + 2 * (M₀ : ℝ)) := by ring
  obtain ⟨M, A, hMA⟩ :=
    hmod_pow s (-(inhomOstrowskiConv b₂ β (2 * s) : ℤ)) (inhomOstrowskiShift b₂ β (2 * s))
  push_cast at hMA
  let β_sh : ℝ := (3 + 2 * Real.sqrt 2) ^ s * β + (M : ℝ) * θ + (A : ℝ)
  have hβ_sh_eq :
      inhomOstrowskiRem b₂ β (2 * s) / cfAbsErr b₂ (2 * s - 1) = β_sh := by
    rw [hdiv_eq_mul, hz_expr]
    dsimp [β_sh]
    calc (3 + 2 * Real.sqrt 2) ^ s *
            (β + -(inhomOstrowskiConv b₂ β (2 * s) : ℝ) * θ +
              (inhomOstrowskiShift b₂ β (2 * s) : ℝ))
        = (3 + 2 * Real.sqrt 2) ^ s * β +
            (3 + 2 * Real.sqrt 2) ^ s *
              (-(inhomOstrowskiConv b₂ β (2 * s) : ℝ) * θ +
                (inhomOstrowskiShift b₂ β (2 * s) : ℝ)) := by ring
      _ = (3 + 2 * Real.sqrt 2) ^ s * β + (M : ℝ) * θ + (A : ℝ) := by rw [hMA]; ring
  have hren := (inhomOstrowski_even_shift_renormalization hb₂ β hs hd_prev).2
  rw [hshift_eq, hβ_sh_eq] at hren
  refine ⟨M, A, hren, ?_⟩
  intro N hN hlo hhi hz0 hz1 hz2 m hm
  have hz0' : inhomOstrowskiDigit b₂ β_sh N = 0 := by
    rw [hren N]; exact hz0
  have hz1' : inhomOstrowskiDigit b₂ β_sh (N + 1) = 0 := by
    rw [hren (N + 1), show 2 * s + (N + 1) = 2 * s + N + 1 by omega]; exact hz1
  have hz2' : inhomOstrowskiDigit b₂ β_sh (N + 2) = 0 := by
    rw [hren (N + 2), show 2 * s + (N + 2) = 2 * s + N + 2 by omega]; exact hz2
  have hlo' : 0 ≤ (inhomOstrowskiConv b₂ β_sh N : ℤ) + (-M) := by dsimp only [β_sh, θ]; omega
  have hhi' : (inhomOstrowskiConv b₂ β_sh N : ℤ) + (-M) < (cfDen b₂ N : ℤ) := by dsimp only [β_sh, θ]; omega
  have hcoal :=
    (inhomOstrowski_homoclinic_tail_coalescence hb₂ β_sh (-M) (-A) hN hlo' hhi' hz0' hz1' hz2').2.2
      m hm
  have htarget_eq :
      β_sh + ((-M : ℤ) : ℝ) * cfReal b₂ + ((-A : ℤ) : ℝ) = (3 + 2 * Real.sqrt 2) ^ s * β := by
    dsimp [β_sh]; rw [hθ_cf]; push_cast; ring
  rw [htarget_eq] at hcoal
  change inhomOstrowskiDigit b₂ ((3 + 2 * Real.sqrt 2) ^ s * β) m = _
  rw [hcoal.2]
  exact hren m

/-! ## Section 4: Universal 4-State Binary Addition Carry Automaton (`(β₁, β₂) ↦ β₁ + β₂`) -/

/-- Canonical integer carry stream
`α_N(β₁, β₂) = (-1)^N (R_N(β₁ + β₂) - R_N(β₁) - R_N(β₂)) = E_N(β₁) + E_N(β₂) - E_N(β₁ + β₂)`
governing binary addition `(β₁, β₂) ↦ β₁ + β₂` in the base-`b` inhomogeneous Ostrowski–Descombes
expansion. -/
noncomputable def ostrowskiAddCarry (b : ℕ → ℕ) (β₁ β₂ : ℝ) (N : ℕ) : ℤ :=
  (-1 : ℤ) ^ N *
    (inhomOstrowskiConvRound b (β₁ + β₂) N -
      inhomOstrowskiConvRound b β₁ N -
      inhomOstrowskiConvRound b β₂ N)

private lemma twoSidedErr_gt_neg_half_rn {b : ℕ → ℕ} (hb2 : ∀ n, 2 ≤ b n)
    (γ : ℝ) (N : ℕ) :
    -(1 : ℝ) / 2 < inhomOstrowskiTwoSidedErr b γ N := by
  have hb1 : ∀ n, 1 ≤ b n := fun n => le_trans (by norm_num) (hb2 n)
  have hlo := (inhomOstrowskiTwoSidedErr_sandwich_and_digit_forcing hb1 γ N).1.1
  have h2Q : 2 * cfDen b N ≤ cfDen b (N + 1) := by
    rcases N with _ | m
    · dsimp [cfDen]; have := hb2 0; omega
    · have hr : cfDen b (m + 2) = b (m + 1) * cfDen b (m + 1) + cfDen b m := rfl
      have hm : 2 * cfDen b (m + 1) ≤ b (m + 1) * cfDen b (m + 1) :=
        Nat.mul_le_mul_right _ (hb2 (m + 1))
      rw [hr]; omega
  have hQN_pos : (0 : ℝ) < (cfDen b N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb1 N).1
  have hQN1_pos : (0 : ℝ) < (cfDen b (N + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb1 (N + 1)).1
  have hdet := cfDen_cfAbsErr_fundamental_det b N
  have hDN1_pos := cfAbsErr_pos_rn hb1 (N + 1)
  have hDN_lt : cfAbsErr b N < 1 / (cfDen b (N + 1) : ℝ) := by
    rw [lt_div_iff₀ hQN1_pos]
    nlinarith [mul_pos hQN_pos hDN1_pos]
  have h2Q_r : 2 * (cfDen b N : ℝ) ≤ (cfDen b (N + 1) : ℝ) := by exact_mod_cast h2Q
  have hQD_lt_half : (cfDen b N : ℝ) * cfAbsErr b N < 1 / 2 := by
    calc (cfDen b N : ℝ) * cfAbsErr b N
        < (cfDen b N : ℝ) * (1 / (cfDen b (N + 1) : ℝ)) :=
          mul_lt_mul_of_pos_left hDN_lt hQN_pos
      _ = (cfDen b N : ℝ) / (cfDen b (N + 1) : ℝ) := mul_one_div _ _
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hQN1_pos two_pos]; linarith
  linarith

/-- **Universal Height-Independent Binary Addition Carry Automaton (`(β₁, β₂) ↦ β₁ + β₂`)**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`) and **every** pair
`(β₁, β₂) ∈ ℝ²`, setting `α_N = ostrowskiAddCarry b β₁ β₂ N`:
1. `(α_N : ℝ) = E_N(β₁) + E_N(β₂) - E_N(β₁ + β₂)` and `|α_N| ≤ 2` (`α_N ∈ {-2, -1, 0, 1, 2}`)
   for all `N : ℕ`,
2. **4-State Alphabet on `b_n ≥ 2` (including `√2`)**: whenever `∀ n, 2 ≤ b n`,
   `-1 ≤ α_N ∧ α_N ≤ 2` (`α_N ∈ {-1, 0, 1, 2}` for all `N : ℕ`!),
3. **Exact Past Sum Identity**:
   `q_{N+1}(β₁) + q_{N+1}(β₂) - q_{N+1}(β₁ + β₂) = α_{N+1} Q_N + α_N Q_{N+1}`,
4. **Exact Tridiagonal Addition Carry-Digit Law**:
   `d_0(β₁) + d_0(β₂) - d_0(β₁ + β₂) = α_1 + b_0 α_0` and, for all `N ≥ 1`,
   `d_N(β₁) + d_N(β₂) - d_N(β₁ + β₂) = α_{N+1} + b_N α_N - α_{N-1}`. -/
theorem ostrowskiAddCarry_exact_automaton {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β₁ β₂ : ℝ) :
    (∀ N : ℕ,
      (ostrowskiAddCarry b β₁ β₂ N : ℝ) =
        inhomOstrowskiTwoSidedErr b β₁ N +
          inhomOstrowskiTwoSidedErr b β₂ N -
          inhomOstrowskiTwoSidedErr b (β₁ + β₂) N ∧
        |ostrowskiAddCarry b β₁ β₂ N| ≤ 2) ∧
      ((∀ n, 2 ≤ b n) → ∀ N : ℕ,
        -1 ≤ ostrowskiAddCarry b β₁ β₂ N ∧ ostrowskiAddCarry b β₁ β₂ N ≤ 2) ∧
      (∀ N : ℕ,
        (inhomOstrowskiConv b β₁ (N + 1) : ℤ) +
            (inhomOstrowskiConv b β₂ (N + 1) : ℤ) -
            (inhomOstrowskiConv b (β₁ + β₂) (N + 1) : ℤ) =
          ostrowskiAddCarry b β₁ β₂ (N + 1) * (cfDen b N : ℤ) +
            ostrowskiAddCarry b β₁ β₂ N * (cfDen b (N + 1) : ℤ)) ∧
      ((inhomOstrowskiDigit b β₁ 0 : ℤ) +
          (inhomOstrowskiDigit b β₂ 0 : ℤ) -
          (inhomOstrowskiDigit b (β₁ + β₂) 0 : ℤ) =
        ostrowskiAddCarry b β₁ β₂ 1 + (b 0 : ℤ) * ostrowskiAddCarry b β₁ β₂ 0) ∧
      (∀ N : ℕ, 1 ≤ N →
        (inhomOstrowskiDigit b β₁ N : ℤ) +
            (inhomOstrowskiDigit b β₂ N : ℤ) -
            (inhomOstrowskiDigit b (β₁ + β₂) N : ℤ) =
          ostrowskiAddCarry b β₁ β₂ (N + 1) +
            (b N : ℤ) * ostrowskiAddCarry b β₁ β₂ N -
            ostrowskiAddCarry b β₁ β₂ (N - 1)) := by
  have hreal_and_bd :
      ∀ N : ℕ,
        (ostrowskiAddCarry b β₁ β₂ N : ℝ) =
          inhomOstrowskiTwoSidedErr b β₁ N +
            inhomOstrowskiTwoSidedErr b β₂ N -
            inhomOstrowskiTwoSidedErr b (β₁ + β₂) N ∧
          |ostrowskiAddCarry b β₁ β₂ N| ≤ 2 := by
    intro N
    have h1 := (inhomOstrowski_twoSided_convergent_identity hb β₁ N).1
    have h2 := (inhomOstrowski_twoSided_convergent_identity hb β₂ N).1
    have h12 := (inhomOstrowski_twoSided_convergent_identity hb (β₁ + β₂) N).1
    have hdiff_R :
        (inhomOstrowskiConvRound b (β₁ + β₂) N : ℝ) -
            (inhomOstrowskiConvRound b β₁ N : ℝ) -
            (inhomOstrowskiConvRound b β₂ N : ℝ) =
          (-1 : ℝ) ^ N *
            (inhomOstrowskiTwoSidedErr b β₁ N +
              inhomOstrowskiTwoSidedErr b β₂ N -
              inhomOstrowskiTwoSidedErr b (β₁ + β₂) N) := by linarith
    have hev : ((-1 : ℝ) ^ N) * ((-1 : ℝ) ^ N) = 1 := by
      rw [← pow_add, show N + N = 2 * N by omega, pow_mul]; norm_num
    have hcast :
        (ostrowskiAddCarry b β₁ β₂ N : ℝ) =
          inhomOstrowskiTwoSidedErr b β₁ N +
            inhomOstrowskiTwoSidedErr b β₂ N -
            inhomOstrowskiTwoSidedErr b (β₁ + β₂) N := by
      dsimp [ostrowskiAddCarry]
      push_cast
      rw [hdiff_R, ← mul_assoc, hev, one_mul]
    have hb1_lt := abs_lt.mp (inhomOstrowskiTwoSidedErr_sandwich_and_digit_forcing hb β₁ N).1.2.2.1
    have hb2_lt := abs_lt.mp (inhomOstrowskiTwoSidedErr_sandwich_and_digit_forcing hb β₂ N).1.2.2.1
    have hb12_lt :=
      abs_lt.mp (inhomOstrowskiTwoSidedErr_sandwich_and_digit_forcing hb (β₁ + β₂) N).1.2.2.1
    have habs_lt3 : |(ostrowskiAddCarry b β₁ β₂ N : ℝ)| < 3 := by
      rw [hcast]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hlt3_z : |ostrowskiAddCarry b β₁ β₂ N| < 3 := by
      have hr : ((|ostrowskiAddCarry b β₁ β₂ N| : ℤ) : ℝ) < ((3 : ℤ) : ℝ) := by
        push_cast; exact habs_lt3
      exact_mod_cast hr
    exact ⟨hcast, by omega⟩
  have hfour_state :
      (∀ n, 2 ≤ b n) → ∀ N : ℕ,
        -1 ≤ ostrowskiAddCarry b β₁ β₂ N ∧ ostrowskiAddCarry b β₁ β₂ N ≤ 2 := by
    intro hb2 N
    obtain ⟨hcast, habs⟩ := hreal_and_bd N
    have hlo1 := twoSidedErr_gt_neg_half_rn hb2 β₁ N
    have hlo2 := twoSidedErr_gt_neg_half_rn hb2 β₂ N
    have hhi12 :=
      (abs_lt.mp (inhomOstrowskiTwoSidedErr_sandwich_and_digit_forcing hb (β₁ + β₂) N).1.2.2.1).2
    have hgt_neg2 : (-2 : ℝ) < (ostrowskiAddCarry b β₁ β₂ N : ℝ) := by
      rw [hcast]; linarith
    have hgt_z : (-2 : ℤ) < ostrowskiAddCarry b β₁ β₂ N := by
      have hr : ((-2 : ℤ) : ℝ) < (ostrowskiAddCarry b β₁ β₂ N : ℝ) := by push_cast; exact hgt_neg2
      exact_mod_cast hr
    exact ⟨by omega, (abs_le.mp habs).2⟩
  have hpast_sum :
      ∀ N : ℕ,
        (inhomOstrowskiConv b β₁ (N + 1) : ℤ) +
            (inhomOstrowskiConv b β₂ (N + 1) : ℤ) -
            (inhomOstrowskiConv b (β₁ + β₂) (N + 1) : ℤ) =
          ostrowskiAddCarry b β₁ β₂ (N + 1) * (cfDen b N : ℤ) +
            ostrowskiAddCarry b β₁ β₂ N * (cfDen b (N + 1) : ℤ) := by
    intro N
    have hd1 := (inhomOstrowski_twoSided_convergent_identity hb β₁ N).2.2.2.2
    have hd2 := (inhomOstrowski_twoSided_convergent_identity hb β₂ N).2.2.2.2
    have hd12 := (inhomOstrowski_twoSided_convergent_identity hb (β₁ + β₂) N).2.2.2.2
    rw [← hd1, ← hd2, ← hd12]
    dsimp [ostrowskiAddCarry]
    rw [pow_succ (-1 : ℤ) N]
    ring
  have hdig0 :
      (inhomOstrowskiDigit b β₁ 0 : ℤ) +
          (inhomOstrowskiDigit b β₂ 0 : ℤ) -
          (inhomOstrowskiDigit b (β₁ + β₂) 0 : ℤ) =
        ostrowskiAddCarry b β₁ β₂ 1 + (b 0 : ℤ) * ostrowskiAddCarry b β₁ β₂ 0 := by
    have hp0 := hpast_sum 0
    have hq1_eq : ∀ γ : ℝ, inhomOstrowskiConv b γ 1 = inhomOstrowskiDigit b γ 0 := by
      intro γ
      dsimp [inhomOstrowskiConv]
      rw [Finset.sum_singleton]
      have : cfDen b 0 = 1 := rfl
      rw [this, mul_one]
    have hQ0 : cfDen b 0 = 1 := rfl
    have hQ1 : cfDen b 1 = b 0 := rfl
    rw [hq1_eq β₁, hq1_eq β₂, hq1_eq (β₁ + β₂), hQ0, hQ1] at hp0
    push_cast at hp0
    linarith
  have hdigN :
      ∀ N : ℕ, 1 ≤ N →
        (inhomOstrowskiDigit b β₁ N : ℤ) +
            (inhomOstrowskiDigit b β₂ N : ℤ) -
            (inhomOstrowskiDigit b (β₁ + β₂) N : ℤ) =
          ostrowskiAddCarry b β₁ β₂ (N + 1) +
            (b N : ℤ) * ostrowskiAddCarry b β₁ β₂ N -
            ostrowskiAddCarry b β₁ β₂ (N - 1) := by
    intro N hN1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN1
    rw [show 1 + m = m + 1 by omega]
    simp only [Nat.add_sub_cancel]
    have h_curr := hpast_sum (m + 1)
    have h_prev := hpast_sum m
    have hq_step : ∀ γ : ℝ,
        (inhomOstrowskiConv b γ (m + 2) : ℤ) =
          (inhomOstrowskiConv b γ (m + 1) : ℤ) +
            (inhomOstrowskiDigit b γ (m + 1) : ℤ) * (cfDen b (m + 1) : ℤ) := by
      intro γ
      have : inhomOstrowskiConv b γ (m + 2) =
          inhomOstrowskiConv b γ (m + 1) + inhomOstrowskiDigit b γ (m + 1) * cfDen b (m + 1) := by
        dsimp [inhomOstrowskiConv]; rw [Finset.sum_range_succ]
      exact_mod_cast this
    have hQ_rec : (cfDen b (m + 2) : ℤ) =
        (b (m + 1) : ℤ) * (cfDen b (m + 1) : ℤ) + (cfDen b m : ℤ) := by
      have : cfDen b (m + 2) = b (m + 1) * cfDen b (m + 1) + cfDen b m := rfl
      exact_mod_cast this
    have hsub := congrArg₂ (· - ·) h_curr h_prev
    rw [hq_step β₁, hq_step β₂, hq_step (β₁ + β₂), hQ_rec] at hsub
    have hQ_ne : (cfDen b (m + 1) : ℤ) ≠ 0 := by
      exact_mod_cast ne_of_gt (lt_of_lt_of_le zero_lt_one (cfDen_pos hb (m + 1)).1)
    apply mul_right_cancel₀ hQ_ne
    linarith
  exact ⟨hreal_and_bd, hfour_state, hpast_sum, hdig0, hdigN⟩

end TruthMines.LittlewoodConjecture
