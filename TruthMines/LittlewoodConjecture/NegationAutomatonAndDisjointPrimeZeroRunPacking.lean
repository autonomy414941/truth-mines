import TruthMines.LittlewoodConjecture.CoprimeCarryPhaseLockingAndMetallicCubicCeiling

/-!
# Two-State Boolean Negation Automaton, Single-Stream `(+√3)` Ostrowski Equivalence, Maximal-Alternating Wave Invariant, and Disjoint Prime Zero-Run Cesàro Packing

Building directly on `CoprimeCarryPhaseLockingAndMetallicCubicCeiling.lean` (Phase 27), this module
eliminates the negated expansion `-β` from the Ostrowski zero-run theory via a 2-state `{0, 1}`
Boolean carry automaton and establishes the Cesàro / Besicovitch prime zero-run packing obstruction
on putative counterexamples:

1. **Exact Two-State `{0, 1}` Boolean Negation Carry Automaton (`β ↦ -β`)**:
   proves that `0 ∈ ℝ` has identically zero inhomogeneous Ostrowski remainders, digits, and
   two-sided errors (`inhomOstrowski_at_zero`), so specializing the binary addition carry stream
   `κ_N(β) = ostrowskiAddCarry b β (-β) N` yields `(κ_N : ℝ) = E_N(β) + E_N(-β)`,
   `q_{N+1}(β) + q_{N+1}(-β) = κ_{N+1} Q_N + κ_N Q_{N+1}`, and
   `d_N(β) + d_N(-β) = κ_{N+1} + b_N κ_N - κ_{N-1}` (`N ≥ 1`), with **`κ_N ∈ {0, 1}`** (a 2-state
   Boolean automaton!) whenever `∀ n, 2 ≤ b n` (including `√2` and every `√(a² + 1)`)
   (`ostrowskiNegationCarry_two_state_boolean_automaton`).
2. **Exact Single-Stream Dichotomy Across `-β` Zero Runs & Maximal-Alternating Wave Invariant**:
   whenever `∀ n, 2 ≤ b n` and `-β` vanishes on `[A, B]` (`1 ≤ A`, `A + 4 ≤ B`), Markov
   admissibility forbids both adjacent `(1, 1)` carries and phase transitions `(0, 0, 1)` on
   `[A + 1, B - 1]`, proving that on `[A + 2, B - 2]` **either** `+β` itself has all zero digits
   `(0, 0, 0, ...)` **or** `+β` exhibits a **strictly alternating maximal-digit wave**
   `(b_k, 0, b_{k+2}, 0, ...)` (`negation_zero_run_exact_single_stream_dichotomy`). Conversely, for
   **every** `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero `Bad(ℝ)` hypothesis), any maximal-alternating wave
   `d_{A + 2t}(β) = b(A + 2 t), d_{A + 2t + 1}(β) = 0` (`A ≥ 1`) preserves the **exact remainder
   invariant** `z_{A + 2t}(β) - D_{A + 2t - 1} = z_A(β) - D_{A - 1}`, producing an explicit integer
   `1 ≤ q^* = Q_{A - 1} - q_A(β) ≤ Q_{A - 1}` with `‖q^* · cfReal b + β‖ < 2 / Q_{A + 2 R}`
   (`maximal_alternating_wave_exact_invariant_and_approx`).
3. **Complete Single-Stream `+√3` Ostrowski Equivalence for `(√2, √3)` (`-√3` Eliminated!)**:
   combines the dichotomy and wave invariant with irrationality of `(1, √2, √3)` over `ℤ` to prove
   that `TwistedInhomogeneousDecay 2 (Real.sqrt 3)` holds **if and only if** the **single** base-`√2`
   digit stream of `+√3` contains arbitrarily long `(0, 0, ...)` runs **or** arbitrarily long
   `(2, 0, 2, 0, ...)` maximal-alternating runs — and either forces
   `LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)` unconditionally
   (`sqrt2_sqrt3_single_stream_plus_sqrt3_equivalence`).
4. **Universal Disjoint Prime / Coprime Zero-Run Cesàro Packing Obstruction**:
   under any uniform lower bound `∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q α‖ ‖q β‖` (`η₀ > 0`), for any finite
   pairwise-coprime multiplier family `P_set : Finset ℕ` (in particular any finite set of primes)
   with `1 ≤ η₀ p²` and `4 p ≤ 2^{⌊L / 2⌋}` (or `8 p ≤ (1 + √2)^L` on `(√2, √3)`), the zero-run
   start sets `Z_L(p) ⊆ [N₀, M)` are **100% pairwise disjoint** and obey both the exact Cesàro
   density sum bound `∑_{p ∈ P_set} |Z_L(p)| ≤ M - N₀` and the `(Δ + 1)`-amplified excess-run
   packing bound `(Δ + 1) ∑_{p ∈ P_set} |S_p| ≤ M + Δ - N₀`
   (`disjoint_coprime_zero_run_cesaro_packing_bound`,
   `sqrt2_sqrt3_prime_zero_run_cesaro_packing`).
-/

namespace TruthMines.LittlewoodConjecture

open scoped BigOperators Classical

/-! ## Section 1: Exact Two-State `{0, 1}` Boolean Negation Carry Automaton (`β ↦ -β`) -/

/-- Canonical integer carry stream `κ_N(β) = ostrowskiAddCarry b β (-β) N` governing negation
`β ↦ -β` in the base-`b` inhomogeneous Ostrowski–Descombes expansion. -/
noncomputable def ostrowskiNegationCarry (b : ℕ → ℕ) (β : ℝ) (N : ℕ) : ℤ :=
  ostrowskiAddCarry b β (-β) N

private lemma cfDen_pos_na {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ n : ℕ, 1 ≤ cfDen b n ∧ (0 : ℝ) < (cfDen b n : ℝ)
  | 0 => ⟨le_rfl, by norm_num [cfDen]⟩
  | 1 => ⟨hb 0, by exact_mod_cast (hb 0)⟩
  | n + 2 => by
      have ih1 := (cfDen_pos_na hb (n + 1)).1
      have ih0 := (cfDen_pos_na hb n).1
      have hge : 1 ≤ cfDen b (n + 2) := by
        change 1 ≤ b (n + 1) * cfDen b (n + 1) + cfDen b n
        omega
      exact ⟨hge, by exact_mod_cast hge⟩

private lemma cfAbsErr_pos_and_lt_inv_na {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    0 < cfAbsErr b n ∧ cfAbsErr b n < 1 / (cfDen b (n + 1) : ℝ) := by
  have hspec := (inhomOstrowskiDigit_spec hb 0).2.2.2.2 (n + 1) (by omega)
  have hlt : cfAbsErr b n < 1 / (cfDen b (n + 1) : ℝ) := hspec.2
  have hdet := cfDen_cfAbsErr_fundamental_det b n
  have hD_nn : 0 ≤ cfAbsErr b n := le_trans (abs_nonneg _) hspec.1
  rcases eq_or_lt_of_le hD_nn with hz | hpos
  · exfalso
    rw [← hz, mul_zero, zero_add] at hdet
    have hlt1 := ((inhomOstrowskiDigit_spec hb 0).2.2.2.2 (n + 2) (by omega)).2
    have hQn2_pos : (0 : ℝ) < (cfDen b (n + 2) : ℝ) := (cfDen_pos_na hb (n + 2)).2
    have hle : (cfDen b n : ℝ) < (cfDen b (n + 2) : ℝ) := by
      have hrec : cfDen b (n + 2) = b (n + 1) * cfDen b (n + 1) + cfDen b n := rfl
      have h1 : 1 ≤ b (n + 1) * cfDen b (n + 1) :=
        Nat.mul_pos (hb (n + 1)) (cfDen_pos_na hb (n + 1)).1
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

/-- **Exact Vanishing of the Inhomogeneous Ostrowski Expansion at `0 ∈ ℝ`**:
for **every** `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`) and **every** `N : ℕ`,
`inhomOstrowskiRem b 0 N = 0`, `inhomOstrowskiDigit b 0 N = 0`,
`inhomOstrowskiConv b 0 N = 0`, and `inhomOstrowskiTwoSidedErr b 0 N = 0`. -/
theorem inhomOstrowski_at_zero {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    (∀ m : ℕ, inhomOstrowskiRem b 0 m = 0 ∧ inhomOstrowskiDigit b 0 m = 0) ∧
      (∀ N : ℕ, inhomOstrowskiConv b 0 N = 0 ∧ inhomOstrowskiTwoSidedErr b 0 N = 0) := by
  have hdigitAt_zero : ∀ m : ℕ, inhomOstrowskiDigitAt b m 0 = 0 := by
    intro m
    have hDm1_pos := (cfAbsErr_pos_and_lt_inv_na hb (m + 1)).1
    have hDm1_nn : 0 ≤ cfAbsErr b (m + 1) := le_of_lt hDm1_pos
    dsimp [inhomOstrowskiDigitAt]
    by_cases hev : m % 2 = 0
    · simp only [hev, hDm1_pos, ↓reduceIte]
    · simp only [hev, hDm1_nn, ↓reduceIte]
  have hrem : ∀ m : ℕ, inhomOstrowskiRem b 0 m = 0 := by
    intro m
    induction m with
    | zero =>
        dsimp [inhomOstrowskiRem]
        have hD0_pos := (cfAbsErr_pos_and_lt_inv_na hb 0).1
        have hD0_lt1 : cfAbsErr b 0 < 1 := by
          have hlt := (cfAbsErr_pos_and_lt_inv_na hb 0).2
          have hQ1 : (1 : ℝ) ≤ (cfDen b 1 : ℝ) := by exact_mod_cast (hb 0)
          exact lt_of_lt_of_le hlt (by simpa using one_div_le_one_div_of_le one_pos hQ1)
        have hfr : Int.fract (0 + cfAbsErr b 0) = cfAbsErr b 0 := by
          rw [zero_add]
          exact Int.fract_eq_iff.mpr ⟨le_of_lt hD0_pos, hD0_lt1, ⟨0, by simp⟩⟩
        rw [hfr, sub_self]
    | succ k ih =>
        change (inhomOstrowskiDigitAt b k (inhomOstrowskiRem b 0 k) : ℝ) * cfAbsErr b k -
          inhomOstrowskiRem b 0 k = 0
        rw [ih, hdigitAt_zero k]; simp
  have hdig : ∀ m : ℕ, inhomOstrowskiDigit b 0 m = 0 := by
    intro m
    change inhomOstrowskiDigitAt b m (inhomOstrowskiRem b 0 m) = 0
    rw [hrem m]; exact hdigitAt_zero m
  have hconv : ∀ N : ℕ, inhomOstrowskiConv b 0 N = 0 := by
    intro N
    dsimp [inhomOstrowskiConv]
    apply Finset.sum_eq_zero
    intro k _; rw [hdig k, zero_mul]
  refine ⟨fun m => ⟨hrem m, hdig m⟩, fun N => ⟨hconv N, ?_⟩⟩
  dsimp [inhomOstrowskiTwoSidedErr]
  rw [hconv N, hrem N]; simp

private lemma twoSidedErr_gt_neg_half_na {b : ℕ → ℕ} (hb2 : ∀ n, 2 ≤ b n)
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
  have hQN_pos : (0 : ℝ) < (cfDen b N : ℝ) := (cfDen_pos_na hb1 N).2
  have hQN1_pos : (0 : ℝ) < (cfDen b (N + 1) : ℝ) := (cfDen_pos_na hb1 (N + 1)).2
  have hDN_lt := (cfAbsErr_pos_and_lt_inv_na hb1 N).2
  have h2Q_r : 2 * (cfDen b N : ℝ) ≤ (cfDen b (N + 1) : ℝ) := by exact_mod_cast h2Q
  have hQD_lt_half : (cfDen b N : ℝ) * cfAbsErr b N < 1 / 2 := by
    calc (cfDen b N : ℝ) * cfAbsErr b N
        < (cfDen b N : ℝ) * (1 / (cfDen b (N + 1) : ℝ)) :=
          mul_lt_mul_of_pos_left hDN_lt hQN_pos
      _ = (cfDen b N : ℝ) / (cfDen b (N + 1) : ℝ) := mul_one_div _ _
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hQN1_pos two_pos]; linarith
  linarith

/-- **Exact Two-State `{0, 1}` Boolean Negation Carry Automaton (`β ↦ -β`)**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`) and **every** `β ∈ ℝ`,
setting `κ_N = ostrowskiNegationCarry b β N`:
1. `(κ_N : ℝ) = E_N(β) + E_N(-β)` and `|κ_N| ≤ 2` for all `N : ℕ`,
2. **2-State `{0, 1}` Boolean Alphabet when `∀ n, 2 ≤ b n`** (covering `√2` and all `√(a² + 1)`):
   `κ_N = 0 ∨ κ_N = 1` for **every** `N : ℕ`!
3. **Exact Past Sum**: `q_{N+1}(β) + q_{N+1}(-β) = κ_{N+1} Q_N + κ_N Q_{N+1}`,
4. **Exact Tridiagonal Negation Carry-Digit Law**:
   `d_0(β) + d_0(-β) = κ_1 + b_0 κ_0` and, for all `N ≥ 1`,
   `d_N(β) + d_N(-β) = κ_{N+1} + b_N κ_N - κ_{N-1}`. -/
theorem ostrowskiNegationCarry_two_state_boolean_automaton {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) :
    (∀ N : ℕ,
      (ostrowskiNegationCarry b β N : ℝ) =
        inhomOstrowskiTwoSidedErr b β N + inhomOstrowskiTwoSidedErr b (-β) N ∧
        |ostrowskiNegationCarry b β N| ≤ 2) ∧
      ((∀ n, 2 ≤ b n) → ∀ N : ℕ,
        ostrowskiNegationCarry b β N = 0 ∨ ostrowskiNegationCarry b β N = 1) ∧
      (∀ N : ℕ,
        (inhomOstrowskiConv b β (N + 1) : ℤ) + (inhomOstrowskiConv b (-β) (N + 1) : ℤ) =
          ostrowskiNegationCarry b β (N + 1) * (cfDen b N : ℤ) +
            ostrowskiNegationCarry b β N * (cfDen b (N + 1) : ℤ)) ∧
      ((inhomOstrowskiDigit b β 0 : ℤ) + (inhomOstrowskiDigit b (-β) 0 : ℤ) =
        ostrowskiNegationCarry b β 1 + (b 0 : ℤ) * ostrowskiNegationCarry b β 0) ∧
      (∀ N : ℕ, 1 ≤ N →
        (inhomOstrowskiDigit b β N : ℤ) + (inhomOstrowskiDigit b (-β) N : ℤ) =
          ostrowskiNegationCarry b β (N + 1) +
            (b N : ℤ) * ostrowskiNegationCarry b β N -
            ostrowskiNegationCarry b β (N - 1)) := by
  have hadd := ostrowskiAddCarry_exact_automaton hb β (-β)
  have hzero := inhomOstrowski_at_zero hb
  have hsum0 : β + -β = 0 := add_neg_cancel β
  have hpart1 :
      ∀ N : ℕ,
        (ostrowskiNegationCarry b β N : ℝ) =
          inhomOstrowskiTwoSidedErr b β N + inhomOstrowskiTwoSidedErr b (-β) N ∧
          |ostrowskiNegationCarry b β N| ≤ 2 := by
    intro N
    obtain ⟨hc, hbd⟩ := hadd.1 N
    rw [hsum0, (hzero.2 N).2, sub_zero] at hc
    exact ⟨hc, hbd⟩
  refine ⟨hpart1, ?_, ?_, ?_, ?_⟩
  · intro hb2 N
    have hc := (hpart1 N).1
    have hlo1 := twoSidedErr_gt_neg_half_na hb2 β N
    have hlo2 := twoSidedErr_gt_neg_half_na hb2 (-β) N
    have hhi1 :=
      (abs_lt.mp (inhomOstrowskiTwoSidedErr_sandwich_and_digit_forcing hb β N).1.2.2.1).2
    have hhi2 :=
      (abs_lt.mp (inhomOstrowskiTwoSidedErr_sandwich_and_digit_forcing hb (-β) N).1.2.2.1).2
    have hgt : (-1 : ℝ) < (ostrowskiNegationCarry b β N : ℝ) := by rw [hc]; linarith
    have hlt : (ostrowskiNegationCarry b β N : ℝ) < 2 := by rw [hc]; linarith
    have hgt_z : (-1 : ℤ) < ostrowskiNegationCarry b β N := by
      have hr : ((-1 : ℤ) : ℝ) < (ostrowskiNegationCarry b β N : ℝ) := by push_cast; exact hgt
      exact_mod_cast hr
    have hlt_z : ostrowskiNegationCarry b β N < 2 := by
      have hr : (ostrowskiNegationCarry b β N : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; exact hlt
      exact_mod_cast hr
    omega
  · intro N
    have hp := hadd.2.2.1 N
    rw [hsum0, (hzero.2 (N + 1)).1, Nat.cast_zero, sub_zero] at hp
    exact hp
  · have hd0 := hadd.2.2.2.1
    rw [hsum0, (hzero.1 0).2, Nat.cast_zero, sub_zero] at hd0
    exact hd0
  · intro N hN
    have hdN := hadd.2.2.2.2 N hN
    rw [hsum0, (hzero.1 N).2, Nat.cast_zero, sub_zero] at hdN
    exact hdN

/-! ## Section 2: Single-Stream Dichotomy Across `-β` Zero Runs & Maximal-Alternating Wave Invariant -/

/-- **Exact Single-Stream Dichotomy Across Any `-β` Zero Run (`(0, 0, ...)` vs `(b, 0, b, 0, ...)`)**:
for **every** `b : ℕ → ℕ` with `∀ n, 2 ≤ b n` (including `√2` and all `√(a² + 1)`) and **every**
`β ∈ ℝ`, whenever `-β` has zero digits `d_k(-β) = 0` on `[A, B]` (`1 ≤ A`, `A + 4 ≤ B`):
1. No two consecutive negation carries on `[A + 1, B - 1]` can both equal `1`,
2. **Exact Single-Stream Dichotomy on `[A + 2, B - 2]`**:
   - **either** `d_k(β) = 0` for **all** `k ∈ [A + 2, B - 2]` (`+β` also has a zero run!),
   - **or** `d_{A + 2 + 2t}(β) = b(A + 2 + 2 t)` and `d_{A + 3 + 2t}(β) = 0` across `[A + 2, B - 2]`,
   - **or** `d_{A + 2 + 2t}(β) = 0` and `d_{A + 3 + 2t}(β) = b(A + 3 + 2 t)` across `[A + 2, B - 2]`! -/
theorem negation_zero_run_exact_single_stream_dichotomy {b : ℕ → ℕ} (hb2 : ∀ n, 2 ≤ b n)
    (β : ℝ) {A B : ℕ} (hA : 1 ≤ A) (hAB4 : A + 4 ≤ B)
    (hzero_neg : ∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b (-β) k = 0) :
    let κ := ostrowskiNegationCarry b β
    (∀ k : ℕ, A + 1 ≤ k → k + 1 ≤ B - 1 → ¬ (κ k = 1 ∧ κ (k + 1) = 1)) ∧
      ((∀ k ∈ Finset.Icc (A + 2) (B - 2), inhomOstrowskiDigit b β k = 0) ∨
        (∀ k ∈ Finset.Icc (A + 2) (B - 2),
          if (k - (A + 2)) % 2 = 0 then inhomOstrowskiDigit b β k = b k
          else inhomOstrowskiDigit b β k = 0) ∨
        (∀ k ∈ Finset.Icc (A + 2) (B - 2),
          if (k - (A + 2)) % 2 = 0 then inhomOstrowskiDigit b β k = 0
          else inhomOstrowskiDigit b β k = b k)) := by
  intro κ
  have hb1 : ∀ n, 1 ≤ b n := fun n => le_trans (by norm_num) (hb2 n)
  have hspec := inhomOstrowskiDigit_spec hb1 β
  have hauto := ostrowskiNegationCarry_two_state_boolean_automaton hb1 β
  have hbool : ∀ n : ℕ, κ n = 0 ∨ κ n = 1 := hauto.2.1 hb2
  have hbool_bd : ∀ n : ℕ, 0 ≤ κ n ∧ κ n ≤ 1 := by
    intro n; rcases hbool n with h0 | h1 <;> omega
  have hlaw :
      ∀ k : ℕ, A ≤ k → k ≤ B →
        (inhomOstrowskiDigit b β k : ℤ) = κ (k + 1) + (b k : ℤ) * κ k - κ (k - 1) := by
    intro k hkA hkB
    have hd := hauto.2.2.2.2 k (le_trans hA hkA)
    have hz := hzero_neg k (Finset.mem_Icc.mpr ⟨hkA, hkB⟩)
    rw [hz, Nat.cast_zero, add_zero] at hd
    exact hd
  -- Step 1: No adjacent `(1, 1)` carries on `[A, B - 1]` for `k ≥ A + 1`!
  -- In fact `(κ m = 1 ∧ κ (m + 1) = 1)` is impossible for EVERY `m ∈ [A + 1, B - 1]`!
  have hno_adj1 : ∀ m : ℕ, A + 1 ≤ m → m ≤ B - 1 → ¬ (κ m = 1 ∧ κ (m + 1) = 1) := by
    intro m hmA hmB ⟨hm1, hm2⟩
    have hlaw_m := hlaw m (by omega) (by omega)
    rw [hm1, hm2, mul_one] at hlaw_m
    have hd_le_m : inhomOstrowskiDigit b β m ≤ b m := hspec.2.1 m (by omega)
    have hkm1_bd := hbool_bd (m - 1)
    have hkm1_eq1 : κ (m - 1) = 1 ∧ inhomOstrowskiDigit b β m = b m := by omega
    have hmarkov : inhomOstrowskiDigit b β (m - 1) = 0 := by
      have hm_succ : m - 1 + 1 = m := by omega
      have hdm : inhomOstrowskiDigit b β (m - 1 + 1) = b (m - 1 + 1) := by
        rw [hm_succ]; exact hkm1_eq1.2
      exact hspec.2.2.1 (m - 1) hdm
    have hlaw_prev := hlaw (m - 1) (by omega) (by omega)
    rw [show m - 1 + 1 = m by omega, hmarkov, Nat.cast_zero] at hlaw_prev
    have hkm2_bd := hbool_bd (m - 1 - 1)
    have hb_prev : (2 : ℤ) ≤ (b (m - 1) : ℤ) := by exact_mod_cast hb2 (m - 1)
    nlinarith
  refine ⟨fun k hkA hkB => hno_adj1 k hkA (by omega), ?_⟩
  -- Step 2: Both forward (`κ m = 1 ⟹ κ (m + 1) = 0 ∧ κ (m + 2) = 1`) and backward
  -- (`κ (m + 2) = 1 ⟹ κ (m + 1) = 0 ∧ κ m = 1`) hold for all `m` with `A + 1 ≤ m` and `m + 2 ≤ B - 1`!
  have hstep_pair :
      ∀ m : ℕ, A + 1 ≤ m → m + 2 ≤ B - 1 →
        (κ (m + 1) = κ m → κ m = 0) ∧
          (κ m = 1 ↔ (κ m = 1 ∧ κ (m + 1) = 0 ∧ κ (m + 2) = 1)) ∧
          (κ (m + 2) = 1 → κ m = 1) := by
    intro m hmA hmB
    have hna0 := hno_adj1 m hmA (by omega)
    have hna1 := hno_adj1 (m + 1) (by omega) (by omega)
    have hna2 := hno_adj1 (m + 2) (by omega) hmB
    rw [show m + 1 + 1 = m + 2 by omega] at hna1
    rw [show m + 2 + 1 = m + 3 by omega] at hna2
    have hb_m := hbool_bd m
    have hb_m1 := hbool_bd (m + 1)
    have hb_m2 := hbool_bd (m + 2)
    have hb_m3 := hbool_bd (m + 3)
    refine ⟨by omega, ⟨?_, fun h => h.1⟩, ?_⟩
    · intro hm1
      have hm1_0 : κ (m + 1) = 0 := by omega
      have hlaw1 : (inhomOstrowskiDigit b β (m + 1) : ℤ) =
          κ (m + 2) + (b (m + 1) : ℤ) * κ (m + 1) - κ m := by
        simpa [Nat.add_sub_cancel] using hlaw (m + 1) (by omega) (by omega)
      rw [hm1_0, mul_zero, hm1] at hlaw1
      have hnn : (0 : ℤ) ≤ (inhomOstrowskiDigit b β (m + 1) : ℤ) := Nat.cast_nonneg _
      have hm2_1 : κ (m + 2) = 1 := by omega
      exact ⟨hm1, hm1_0, hm2_1⟩
    · intro hm2_1
      have hm1_0 : κ (m + 1) = 0 := by omega
      have hm3_0 : κ (m + 3) = 0 := by omega
      have hlaw2 : (inhomOstrowskiDigit b β (m + 2) : ℤ) =
          κ (m + 3) + (b (m + 2) : ℤ) * κ (m + 2) - κ (m + 1) := by
        simpa [Nat.add_sub_cancel] using hlaw (m + 2) (by omega) (by omega)
      rw [hm3_0, hm2_1, mul_one, hm1_0] at hlaw2
      have hd_m2 : inhomOstrowskiDigit b β (m + 2) = b (m + 2) := by omega
      have hd_m1 : inhomOstrowskiDigit b β (m + 1) = 0 := by
        exact hspec.2.2.1 (m + 1) (by simpa [Nat.add_assoc] using hd_m2)
      have hlaw1 : (inhomOstrowskiDigit b β (m + 1) : ℤ) =
          κ (m + 2) + (b (m + 1) : ℤ) * κ (m + 1) - κ m := by
        simpa [Nat.add_sub_cancel] using hlaw (m + 1) (by omega) (by omega)
      rw [hd_m1, Nat.cast_zero, hm2_1, hm1_0, mul_zero] at hlaw1
      omega
  -- Consequently `(κ (A + 1 + t), κ (A + 2 + t))` is uniquely determined by `(κ (A + 1), κ (A + 2))`!
  have hperiod2 :
      ∀ t : ℕ, A + 1 + t + 2 ≤ B - 1 → κ (A + 1 + t + 2) = κ (A + 1 + t) := by
    intro t ht
    have hsp := hstep_pair (A + 1 + t) (by omega) ht
    have hb0 := hbool_bd (A + 1 + t)
    have hb2' := hbool_bd (A + 1 + t + 2)
    by_cases h1 : κ (A + 1 + t) = 1
    · have := (hsp.2.1.mp h1).2.2; omega
    · have h0 : κ (A + 1 + t) = 0 := by omega
      by_cases h2 : κ (A + 1 + t + 2) = 1
      · have := hsp.2.2 h2; omega
      · omega
  -- By induction on `s`, `κ (A + 1 + s) = if s % 2 = 0 then κ (A + 1) else κ (A + 2)` for all `A + 1 + s ≤ B - 1`
  have hκ_pattern :
      ∀ s : ℕ, A + 1 + s ≤ B - 1 →
        κ (A + 1 + s) = if s % 2 = 0 then κ (A + 1) else κ (A + 2) := by
    suffices hpair :
        ∀ s : ℕ,
          (A + 1 + s ≤ B - 1 →
            κ (A + 1 + s) = if s % 2 = 0 then κ (A + 1) else κ (A + 2)) ∧
          (A + 1 + (s + 1) ≤ B - 1 →
            κ (A + 1 + (s + 1)) = if (s + 1) % 2 = 0 then κ (A + 1) else κ (A + 2)) from
      fun s => (hpair s).1
    intro s
    induction s with
    | zero =>
        refine ⟨fun _ => by simp, fun _ => by simp [show A + 1 + 1 = A + 2 by omega]⟩
    | succ r ih =>
        refine ⟨ih.2, fun hle => ?_⟩
        have hp := hperiod2 r (by omega)
        rw [show A + 1 + (r + 1 + 1) = A + 1 + r + 2 by omega, hp, ih.1 (by omega)]
        have hpar : (r + 1 + 1) % 2 = r % 2 := by omega
        rw [hpar]
  -- Case split on `(κ (A + 1), κ (A + 2)) ∈ {(0, 0), (0, 1), (1, 0)}` (`(1, 1)` impossible!)
  have hnot11 := hno_adj1 (A + 1) le_rfl (by omega)
  rcases hbool (A + 1) with hA1_0 | hA1_1
  · rcases hbool (A + 2) with hA2_0 | hA2_1
    · -- Case `(0, 0)`: `κ ≡ 0` on `[A + 1, B - 1]`, so `d_k(β) = 0` on `[A + 2, B - 2]`!
      refine Or.inl (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk
      have hk_law := hlaw k (by omega) (by omega)
      have hm1 : κ (k - 1) = 0 := by
        have h := hκ_pattern (k - 1 - (A + 1)) (by omega)
        rw [show A + 1 + (k - 1 - (A + 1)) = k - 1 by omega, hA1_0, hA2_0, ite_self] at h
        exact h
      have hm0 : κ k = 0 := by
        have h := hκ_pattern (k - (A + 1)) (by omega)
        rw [show A + 1 + (k - (A + 1)) = k by omega, hA1_0, hA2_0, ite_self] at h
        exact h
      have hp1 : κ (k + 1) = 0 := by
        have h := hκ_pattern (k + 1 - (A + 1)) (by omega)
        rw [show A + 1 + (k + 1 - (A + 1)) = k + 1 by omega, hA1_0, hA2_0, ite_self] at h
        exact h
      rw [hm1, hm0, hp1] at hk_law
      omega
    · -- Case `(0, 1)`: at `k = A + 2 + j`, `(k - (A + 2)) % 2 = 0 ⟹ κ_{k-1} = 0, κ_k = 1, κ_{k+1} = 0 ⟹ d_k = b k`!
      refine Or.inr (Or.inl (fun k hk => ?_))
      rw [Finset.mem_Icc] at hk
      have hk_law := hlaw k (by omega) (by omega)
      let j : ℕ := k - (A + 2)
      have hkj : k = A + 2 + j := by omega
      have hm1 : κ (k - 1) = if j % 2 = 0 then 0 else 1 := by
        have h := hκ_pattern j (by omega)
        rw [show A + 1 + j = k - 1 by omega, hA1_0, hA2_1] at h
        exact h
      have hm0 : κ k = if (j + 1) % 2 = 0 then 0 else 1 := by
        have h := hκ_pattern (j + 1) (by omega)
        rw [show A + 1 + (j + 1) = k by omega, hA1_0, hA2_1] at h
        exact h
      have hp1 : κ (k + 1) = if (j + 2) % 2 = 0 then 0 else 1 := by
        have h := hκ_pattern (j + 2) (by omega)
        rw [show A + 1 + (j + 2) = k + 1 by omega, hA1_0, hA2_1] at h
        exact h
      rw [hm1, hm0, hp1] at hk_law
      change (if j % 2 = 0 then inhomOstrowskiDigit b β k = b k else inhomOstrowskiDigit b β k = 0)
      by_cases hj : j % 2 = 0
      · have hj1 : (j + 1) % 2 ≠ 0 := by omega
        have hj2 : (j + 2) % 2 = 0 := by omega
        simp only [hj, hj1, hj2, ↓reduceIte] at hk_law ⊢
        omega
      · have hj1 : (j + 1) % 2 = 0 := by omega
        have hj2 : (j + 2) % 2 ≠ 0 := by omega
        simp only [hj, hj1, hj2, ↓reduceIte] at hk_law ⊢
        omega
  · have hA2_0 : κ (A + 2) = 0 := by
      rcases hbool (A + 2) with h0 | h1
      · exact h0
      · exact False.elim (hnot11 ⟨hA1_1, h1⟩)
    -- Case `(1, 0)`: at `k = A + 2 + j`, `(k - (A + 2)) % 2 = 0 ⟹ κ_{k-1} = 1, κ_k = 0, κ_{k+1} = 1 ⟹ d_k = 0`!
    refine Or.inr (Or.inr (fun k hk => ?_))
    rw [Finset.mem_Icc] at hk
    have hk_law := hlaw k (by omega) (by omega)
    let j : ℕ := k - (A + 2)
    have hm1 : κ (k - 1) = if j % 2 = 0 then 1 else 0 := by
      have h := hκ_pattern j (by omega)
      rw [show A + 1 + j = k - 1 by omega, hA1_1, hA2_0] at h
      exact h
    have hm0 : κ k = if (j + 1) % 2 = 0 then 1 else 0 := by
      have h := hκ_pattern (j + 1) (by omega)
      rw [show A + 1 + (j + 1) = k by omega, hA1_1, hA2_0] at h
      exact h
    have hp1 : κ (k + 1) = if (j + 2) % 2 = 0 then 1 else 0 := by
      have h := hκ_pattern (j + 2) (by omega)
      rw [show A + 1 + (j + 2) = k + 1 by omega, hA1_1, hA2_0] at h
      exact h
    rw [hm1, hm0, hp1] at hk_law
    change (if j % 2 = 0 then inhomOstrowskiDigit b β k = 0 else inhomOstrowskiDigit b β k = b k)
    by_cases hj : j % 2 = 0
    · have hj1 : (j + 1) % 2 ≠ 0 := by omega
      have hj2 : (j + 2) % 2 = 0 := by omega
      simp only [hj, hj1, hj2, ↓reduceIte] at hk_law ⊢
      omega
    · have hj1 : (j + 1) % 2 = 0 := by omega
      have hj2 : (j + 2) % 2 ≠ 0 := by omega
      simp only [hj, hj1, hj2, ↓reduceIte] at hk_law ⊢
      omega

private lemma cfAbsErr_rec_na (b : ℕ → ℕ) (k : ℕ) :
    cfAbsErr b k = (b (k + 1) : ℝ) * cfAbsErr b (k + 1) + cfAbsErr b (k + 2) := by
  dsimp [cfAbsErr, cfSignedErr, cfDen, cfNum]
  have hpow : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by rw [pow_add]; norm_num
  have hpow1 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
  rw [hpow, hpow1]; push_cast; ring

/-- **Maximal-Alternating Wave Exact Remainder Invariant & Inhomogeneous Approximation**:
for **every** `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, **zero `Bad(ℝ)` or `b_n ≥ 2` hypothesis**), every
`β ∈ ℝ`, every start `A ≥ 1`, and every wave length `R : ℕ`, if
`∀ t < R, inhomOstrowskiDigit b β (A + 2 * t) = b (A + 2 * t) ∧ inhomOstrowskiDigit b β (A + 2 * t + 1) = 0`,
then:
1. **Exact Remainder Conservation Law**:
   `∀ t ≤ R, inhomOstrowskiRem b β (A + 2 * t) - cfAbsErr b (A + 2 * t - 1) = inhomOstrowskiRem b β A - cfAbsErr b (A - 1)`,
2. **Explicit Complementary Denominator `q^* = Q_{A - 1} - q_A(β)`**: when `1 ≤ R`,
   `1 ≤ Q_{A - 1} - q_A(β) ≤ Q_{A - 1}` and
   `‖-(Q_{A - 1} - q_A(β) : ℝ) * cfReal b - β‖ < 2 / Q_{A + 2 * R}`! -/
theorem maximal_alternating_wave_exact_invariant_and_approx {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) {A R : ℕ} (hA : 1 ≤ A)
    (hwave : ∀ t < R,
      inhomOstrowskiDigit b β (A + 2 * t) = b (A + 2 * t) ∧
        inhomOstrowskiDigit b β (A + 2 * t + 1) = 0) :
    (∀ t ≤ R,
      inhomOstrowskiRem b β (A + 2 * t) - cfAbsErr b (A + 2 * t - 1) =
        inhomOstrowskiRem b β A - cfAbsErr b (A - 1)) ∧
      (1 ≤ R →
        let q_star : ℕ := cfDen b (A - 1) - inhomOstrowskiConv b β A
        1 ≤ q_star ∧ q_star ≤ cfDen b (A - 1) ∧
          nearestIntDist (-(q_star : ℝ) * cfReal b - β) < 2 / (cfDen b (A + 2 * R) : ℝ)) := by
  have hinv :
      ∀ t ≤ R,
        inhomOstrowskiRem b β (A + 2 * t) - cfAbsErr b (A + 2 * t - 1) =
          inhomOstrowskiRem b β A - cfAbsErr b (A - 1) := by
    intro t ht
    induction t with
    | zero => simp
    | succ s ih =>
        have hs_lt : s < R := by omega
        obtain ⟨hd0, hd1⟩ := hwave s hs_lt
        have hstep0 :
            inhomOstrowskiRem b β (A + 2 * s + 1) =
              (inhomOstrowskiDigit b β (A + 2 * s) : ℝ) * cfAbsErr b (A + 2 * s) -
                inhomOstrowskiRem b β (A + 2 * s) := rfl
        have hstep1 :
            inhomOstrowskiRem b β (A + 2 * s + 2) =
              (inhomOstrowskiDigit b β (A + 2 * s + 1) : ℝ) * cfAbsErr b (A + 2 * s + 1) -
                inhomOstrowskiRem b β (A + 2 * s + 1) := rfl
        rw [hd0] at hstep0
        rw [hd1, Nat.cast_zero, zero_mul, zero_sub, hstep0] at hstep1
        have hrec_D := cfAbsErr_rec_na b (A + 2 * s - 1)
        rw [show A + 2 * s - 1 + 1 = A + 2 * s by omega,
          show A + 2 * s - 1 + 2 = A + 2 * s + 1 by omega] at hrec_D
        have hidx1 : A + 2 * (s + 1) = A + 2 * s + 2 := by omega
        have hidx2 : A + 2 * (s + 1) - 1 = A + 2 * s + 1 := by omega
        rw [hidx2, hidx1, hstep1]
        linarith [ih (by omega)]
  refine ⟨hinv, fun hR1 => ?_⟩
  intro q_star
  -- `d_A(β) = b A ⟹ d_{A - 1}(β) = 0 ⟹ q_A(β) = q_{A - 1}(β) < Q_{A - 1}`!
  have hd_A : inhomOstrowskiDigit b β A = b A := by
    simpa using (hwave 0 hR1).1
  have hd_Am1 : inhomOstrowskiDigit b β (A - 1) = 0 := by
    have hspec := inhomOstrowskiDigit_spec hb β
    exact hspec.2.2.1 (A - 1) (by rwa [show A - 1 + 1 = A by omega])
  have hqA_eq : inhomOstrowskiConv b β A = inhomOstrowskiConv b β (A - 1) := by
    conv_lhs => rw [show A = (A - 1) + 1 by omega]
    dsimp [inhomOstrowskiConv]
    rw [Finset.sum_range_succ, hd_Am1, zero_mul, add_zero]
  have hqA_lt : inhomOstrowskiConv b β A < cfDen b (A - 1) := by
    rw [hqA_eq]
    exact (inhomOstrowskiConv_ostrowskiDigit_eq hb β (A - 1)).1
  have hqs_ge1 : 1 ≤ q_star := by dsimp [q_star]; omega
  have hqs_le : q_star ≤ cfDen b (A - 1) := Nat.sub_le _ _
  -- Combine `q_A θ - β - K_A = (-1)^{A+1} z_A` with `Q_{A-1} θ - P_{A-1} = (-1)^{A-1} D_{A-1}`
  have htel := (inhomOstrowskiDigit_spec hb β).2.2.2.1 A
  have herr_Am1 :
      (cfDen b (A - 1) : ℝ) * cfReal b - (cfNum b (A - 1) : ℝ) =
        (-1 : ℝ) ^ (A + 1) * cfAbsErr b (A - 1) := by
    have hpow_eq : (-1 : ℝ) ^ (A + 1) = (-1 : ℝ) ^ (A - 1) := by
      rw [show A + 1 = (A - 1) + 2 by omega, pow_add]; norm_num
    rw [hpow_eq]
    dsimp [cfAbsErr, cfSignedErr]
    have hev : ((-1 : ℝ) ^ (A - 1)) * ((-1 : ℝ) ^ (A - 1)) = 1 := by
      rw [← pow_add, show (A - 1) + (A - 1) = 2 * (A - 1) by omega, pow_mul]; norm_num
    calc (cfDen b (A - 1) : ℝ) * cfReal b - (cfNum b (A - 1) : ℝ)
        = ((-1 : ℝ) ^ (A - 1) * (-1 : ℝ) ^ (A - 1)) *
            ((cfDen b (A - 1) : ℝ) * cfReal b - (cfNum b (A - 1) : ℝ)) := by rw [hev, one_mul]
      _ = (-1 : ℝ) ^ (A - 1) *
            ((-1 : ℝ) ^ (A - 1) * ((cfDen b (A - 1) : ℝ) * cfReal b - (cfNum b (A - 1) : ℝ))) := by
            ring
  let K_star : ℤ := inhomOstrowskiShift b β A - (cfNum b (A - 1) : ℤ)
  have hid_star :
      (-(q_star : ℝ) * cfReal b - β) - (K_star : ℝ) =
        (-1 : ℝ) ^ (A + 1) * (inhomOstrowskiRem b β A - cfAbsErr b (A - 1)) := by
    have hqs_r : (q_star : ℝ) = (cfDen b (A - 1) : ℝ) - (inhomOstrowskiConv b β A : ℝ) := by
      dsimp [q_star]; exact Nat.cast_sub (le_of_lt hqA_lt)
    rw [hqs_r]
    dsimp [K_star]; push_cast
    linarith
  have hle_nd := nearestIntDist_le_abs_sub_int (-(q_star : ℝ) * cfReal b - β) K_star
  rw [hid_star, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← hinv R le_rfl] at hle_nd
  have hzR := (inhomOstrowskiDigit_spec hb β).2.2.2.2 (A + 2 * R) (by omega)
  have hzR_lt : |inhomOstrowskiRem b β (A + 2 * R)| < 1 / (cfDen b (A + 2 * R) : ℝ) :=
    lt_of_le_of_lt hzR.1 hzR.2
  have hDR_pos := (cfAbsErr_pos_and_lt_inv_na hb (A + 2 * R - 1)).1
  have hDR_lt : cfAbsErr b (A + 2 * R - 1) < 1 / (cfDen b (A + 2 * R) : ℝ) := by
    have h := (cfAbsErr_pos_and_lt_inv_na hb (A + 2 * R - 1)).2
    rwa [show A + 2 * R - 1 + 1 = A + 2 * R by omega] at h
  have htri := abs_add_le (inhomOstrowskiRem b β (A + 2 * R)) (-cfAbsErr b (A + 2 * R - 1))
  rw [← sub_eq_add_neg, abs_neg, abs_of_pos hDR_pos] at htri
  have hsum2 :
      1 / (cfDen b (A + 2 * R) : ℝ) + 1 / (cfDen b (A + 2 * R) : ℝ) =
        2 / (cfDen b (A + 2 * R) : ℝ) := by ring
  exact ⟨hqs_ge1, hqs_le, by linarith⟩

/-! ## Section 3: Complete Single-Stream `+√3` Ostrowski Equivalence for `(√2, √3)` -/

/-- Single-stream property that `+β` exhibits arbitrarily long runs of `0` in base `α` at
arbitrarily high scales. -/
def HasArbitrarilyLongOstrowskiZeroRuns (α β : ℝ) : Prop :=
  ∀ L N₀ : ℕ, ∃ A ≥ N₀, ∀ j < L, inhomOstrowskiDigitReal α β (A + j) = 0

/-- Single-stream property that `+β` exhibits arbitrarily long maximal-alternating waves
`(b_A, 0, b_{A+2}, 0, ..., b_{A + 2R - 2}, 0)` in base `α` at arbitrarily high scales. -/
def HasArbitrarilyLongOstrowskiMaxAltRuns (α β : ℝ) : Prop :=
  ∀ R N₀ : ℕ, ∃ A ≥ max 1 N₀, ∀ t < R,
    inhomOstrowskiDigitReal α β (A + 2 * t) = gaussPQ (Int.fract α) (A + 2 * t) ∧
      inhomOstrowskiDigitReal α β (A + 2 * t + 1) = 0

private lemma sqrt3_not_mem_int_sqrt2_add_int :
    ∀ m k : ℤ, (m : ℝ) * Real.sqrt 2 + (k : ℝ) ≠ Real.sqrt 3 := by
  have hirr2 : ∀ q : ℚ, (q : ℝ) ≠ Real.sqrt 2 := by
    intro q hq
    have hsq : (q : ℝ) ^ 2 = 2 := by rw [hq]; exact Real.sq_sqrt (by norm_num)
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
    rw [Rat.cast_def q, div_pow] at hsq
    have hmul : (q.num : ℝ) ^ 2 = 2 * (q.den : ℝ) ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 (ne_of_gt hden_pos))).mp hsq
    have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
      have hz : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
      have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = q.num ^ 2 := by push_cast; exact sq_abs q.num
      have h2 : ((2 * q.den ^ 2 : ℕ) : ℤ) = 2 * (q.den : ℤ) ^ 2 := by push_cast; rfl
      omega
    have hcop_sq : Nat.Coprime (q.num.natAbs ^ 2) (q.den ^ 2) := q.reduced.pow 2 2
    have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨2, by rw [hnat, mul_comm]⟩
    have hg := Nat.dvd_gcd hdvd (dvd_refl (q.den ^ 2))
    rw [hcop_sq.gcd_eq_one] at hg
    rw [Nat.eq_one_of_dvd_one hg, mul_one] at hnat
    have hcase : q.num.natAbs ≤ 1 ∨ 2 ≤ q.num.natAbs := by omega
    rcases hcase with hc1 | hc2
    · have := Nat.mul_le_mul hc1 hc1; nlinarith
    · have := Nat.mul_le_mul hc2 hc2; nlinarith
  intro m k hmk
  have hsq : ((m : ℝ) * Real.sqrt 2 + (k : ℝ)) ^ 2 = 3 := by
    rw [hmk]; exact Real.sq_sqrt (by norm_num)
  have hexp :
      ((m : ℝ) * Real.sqrt 2 + (k : ℝ)) ^ 2 =
        2 * (m : ℝ) ^ 2 + (k : ℝ) ^ 2 + 2 * (m : ℝ) * (k : ℝ) * Real.sqrt 2 := by
    calc ((m : ℝ) * Real.sqrt 2 + (k : ℝ)) ^ 2
        = (m : ℝ) ^ 2 * Real.sqrt 2 ^ 2 + (k : ℝ) ^ 2 + 2 * (m : ℝ) * (k : ℝ) * Real.sqrt 2 := by
          ring
      _ = 2 * (m : ℝ) ^ 2 + (k : ℝ) ^ 2 + 2 * (m : ℝ) * (k : ℝ) * Real.sqrt 2 := by
          rw [Real.sq_sqrt (by norm_num)]; ring
  rw [hexp] at hsq
  by_cases hm0 : m = 0
  · rw [hm0, Int.cast_zero] at hsq
    have hk_sq : k ^ 2 = 3 := by
      have hr : ((k ^ 2 : ℤ) : ℝ) = ((3 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hr
    have hk_nat : k.natAbs ^ 2 = 3 := by
      have h1 : ((k.natAbs ^ 2 : ℕ) : ℤ) = k ^ 2 := by push_cast; exact sq_abs k
      omega
    have hcase : k.natAbs ≤ 1 ∨ 2 ≤ k.natAbs := by omega
    rcases hcase with hc1 | hc2
    · have := Nat.mul_le_mul hc1 hc1; nlinarith
    · have := Nat.mul_le_mul hc2 hc2; nlinarith
  · by_cases hk0 : k = 0
    · rw [hk0, Int.cast_zero] at hsq
      have hm_sq : 2 * m ^ 2 = 3 := by
        have hr : ((2 * m ^ 2 : ℤ) : ℝ) = ((3 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast hr
      omega
    · have h2mk_ne : (2 * (m : ℝ) * (k : ℝ)) ≠ 0 := by
        have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
        have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
        exact mul_ne_zero (mul_ne_zero two_ne_zero hm_ne) hk_ne
      let r_q : ℚ := (3 - 2 * (m : ℚ) ^ 2 - (k : ℚ) ^ 2) / (2 * (m : ℚ) * (k : ℚ))
      apply hirr2 r_q
      dsimp [r_q]; push_cast
      rw [div_eq_iff h2mk_ne]
      linarith

/-- **Complete Single-Stream `+√3` Ostrowski Equivalence for `(√2, √3)` (`-√3` Eliminated!)**:
1. `TwistedInhomogeneousDecay 2 (Real.sqrt 3)` holds **if and only if** the **single** base-`√2`
   digit stream of `+√3` contains either arbitrarily long runs of `0` or arbitrarily long
   maximal-alternating waves `(2, 0, 2, 0, ...)`,
2. Either single-stream pattern in `+√3` forces `LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)`
   unconditionally! -/
theorem sqrt2_sqrt3_single_stream_plus_sqrt3_equivalence :
    (TwistedInhomogeneousDecay 2 (Real.sqrt 3) ↔
      (HasArbitrarilyLongOstrowskiZeroRuns (Real.sqrt 2) (Real.sqrt 3) ∨
        HasArbitrarilyLongOstrowskiMaxAltRuns (Real.sqrt 2) (Real.sqrt 3))) ∧
    ((HasArbitrarilyLongOstrowskiZeroRuns (Real.sqrt 2) (Real.sqrt 3) ∨
        HasArbitrarilyLongOstrowskiMaxAltRuns (Real.sqrt 2) (Real.sqrt 3)) →
      LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)) := by
  let b₂ : ℕ → ℕ := gaussPQ (Int.fract (Real.sqrt 2))
  have hb₂_eq : b₂ = fun _ => 2 := by
    funext n
    have h1 := gaussPQ_fract_sqrt_sq_add_one (a := 1) le_rfl n
    norm_num at h1; exact h1
  have hb₂_ge2 : ∀ n, 2 ≤ b₂ n := by rw [hb₂_eq]; intro _; norm_num
  have hb₂_ge1 : ∀ n, 1 ≤ b₂ n := fun n => le_trans (by norm_num) (hb₂_ge2 n)
  have hfour := sqrt2_sqrt3_four_way_ostrowski_pell_equivalence
  have hiff_main :
      TwistedInhomogeneousDecay 2 (Real.sqrt 3) ↔
        (HasArbitrarilyLongOstrowskiZeroRuns (Real.sqrt 2) (Real.sqrt 3) ∨
          HasArbitrarilyLongOstrowskiMaxAltRuns (Real.sqrt 2) (Real.sqrt 3)) := by
    constructor
    · intro htw
      rcases hfour.2.2.1.mp htw with hpos | hneg
      · refine Or.inl (fun L N₀ => ?_)
        obtain ⟨K, hKN₀, _, hz⟩ := hpos (max L 1) (le_max_right L 1) N₀
        refine ⟨K + 1, by omega, fun j hj => ?_⟩
        exact hz (K + 1 + j) (by omega) (by omega)
      · by_cases hzero_pos : HasArbitrarilyLongOstrowskiZeroRuns (Real.sqrt 2) (Real.sqrt 3)
        · exact Or.inl hzero_pos
        · refine Or.inr (fun R N₀ => ?_)
          dsimp [HasArbitrarilyLongOstrowskiZeroRuns] at hzero_pos
          push Not at hzero_pos
          obtain ⟨L₁, N₁, hno_zero⟩ := hzero_pos
          let W_len : ℕ := max L₁ (2 * R + 2) + 6
          obtain ⟨K, hK_ge, _, hz_neg⟩ :=
            hneg W_len (by dsimp [W_len]; omega) (max 1 (max N₀ N₁))
          let A : ℕ := K + 1
          let B : ℕ := K + W_len
          have hA1 : 1 ≤ A := by omega
          have hAB4 : A + 4 ≤ B := by dsimp [A, B, W_len]; omega
          have hzero_Icc :
              ∀ k ∈ Finset.Icc A B,
                inhomOstrowskiDigit b₂ (-Real.sqrt 3) k = 0 := by
            intro k hk
            rw [Finset.mem_Icc] at hk
            exact hz_neg k (by omega) (by omega)
          have hdich := (negation_zero_run_exact_single_stream_dichotomy
            hb₂_ge2 (Real.sqrt 3) hA1 hAB4 hzero_Icc).2
          rcases hdich with hall0 | halt_even | halt_odd
          · exfalso
            obtain ⟨j, hj_lt, hj_ne⟩ := hno_zero (A + 2) (by omega)
            have hmem : A + 2 + j ∈ Finset.Icc (A + 2) (B - 2) :=
              Finset.mem_Icc.mpr ⟨by omega, by dsimp [A, B, W_len]; omega⟩
            exact hj_ne (hall0 (A + 2 + j) hmem)
          · refine ⟨A + 2, by omega, fun t ht => ?_⟩
            have h0 := halt_even (A + 2 + 2 * t)
              (Finset.mem_Icc.mpr ⟨by omega, by dsimp [A, B, W_len]; omega⟩)
            have h1 := halt_even (A + 2 + 2 * t + 1)
              (Finset.mem_Icc.mpr ⟨by omega, by dsimp [A, B, W_len]; omega⟩)
            simp only [Nat.add_sub_cancel_left] at h0
            have hp0 : (2 * t) % 2 = 0 := by omega
            have hp1 : (A + 2 + 2 * t + 1 - (A + 2)) % 2 ≠ 0 := by omega
            simp only [hp0, ↓reduceIte] at h0
            simp only [hp1, ↓reduceIte] at h1
            exact ⟨h0, h1⟩
          · refine ⟨A + 3, by omega, fun t ht => ?_⟩
            have h0 := halt_odd (A + 3 + 2 * t)
              (Finset.mem_Icc.mpr ⟨by omega, by dsimp [A, B, W_len]; omega⟩)
            have h1 := halt_odd (A + 3 + 2 * t + 1)
              (Finset.mem_Icc.mpr ⟨by omega, by dsimp [A, B, W_len]; omega⟩)
            have hp0 : (A + 3 + 2 * t - (A + 2)) % 2 ≠ 0 := by omega
            have hp1 : (A + 3 + 2 * t + 1 - (A + 2)) % 2 = 0 := by omega
            simp only [hp0, ↓reduceIte] at h0
            simp only [hp1, ↓reduceIte] at h1
            exact ⟨h0, h1⟩
    · intro hsingle
      have hc2 : Real.sqrt ((2 : ℕ) : ℝ) = Real.sqrt 2 := by norm_num
      have hcf2 : cfReal b₂ = Real.sqrt 2 - 1 := by
        have hirr2 : ∀ q : ℚ, (q : ℝ) ≠ Real.sqrt 2 := by
          intro q hq
          have := sqrt3_not_mem_int_sqrt2_add_int 0 0
          -- Quick direct proof from `cfReal_gaussPQ_eq`:
          have hsq : (q : ℝ) ^ 2 = 2 := by rw [hq]; exact Real.sq_sqrt (by norm_num)
          have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
          rw [Rat.cast_def q, div_pow] at hsq
          have hmul : (q.num : ℝ) ^ 2 = 2 * (q.den : ℝ) ^ 2 :=
            (div_eq_iff (pow_ne_zero 2 (ne_of_gt hden_pos))).mp hsq
          have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
            have hz : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
            have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = q.num ^ 2 := by push_cast; exact sq_abs q.num
            have h2 : ((2 * q.den ^ 2 : ℕ) : ℤ) = 2 * (q.den : ℤ) ^ 2 := by push_cast; rfl
            omega
          have hcop_sq : Nat.Coprime (q.num.natAbs ^ 2) (q.den ^ 2) := q.reduced.pow 2 2
          have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨2, by rw [hnat, mul_comm]⟩
          have hg := Nat.dvd_gcd hdvd (dvd_refl (q.den ^ 2))
          rw [hcop_sq.gcd_eq_one] at hg
          rw [Nat.eq_one_of_dvd_one hg, mul_one] at hnat
          have hcase : q.num.natAbs ≤ 1 ∨ 2 ≤ q.num.natAbs := by omega
          rcases hcase with hc1 | hc2
          · have := Nat.mul_le_mul hc1 hc1; nlinarith
          · have := Nat.mul_le_mul hc2 hc2; nlinarith
        have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract (Real.sqrt 2) := by
          intro r hr; apply hirr2 (r + (⌊Real.sqrt 2⌋ : ℚ))
          push_cast; linarith [Int.fract_add_floor (Real.sqrt 2)]
        have hf0 : 0 < Int.fract (Real.sqrt 2) :=
          lt_of_le_of_ne (Int.fract_nonneg _) (by simpa using hfirr 0)
        have hcf := cfReal_gaussPQ_eq hfirr hf0 (Int.fract_lt_one _)
        have hfl : ⌊Real.sqrt 2⌋ = 1 := by
          rw [Int.floor_eq_iff]; push_cast
          have h1 : (1 : ℝ) < Real.sqrt 2 := by
            rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          have h2 : Real.sqrt 2 < 2 := by
            rw [show (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          exact ⟨le_of_lt h1, by linarith⟩
        have hfr := Int.fract_add_floor (Real.sqrt 2)
        rw [hfl, Int.cast_one] at hfr
        dsimp [b₂]; linarith
      -- Helper: for any integer `M_θ` (`M_θ ≠ 0`), `(M_θ : ℝ) * (√2 - 1) - √3 = (M_θ : ℝ) * √2 - √3 + (-M_θ : ℝ)`
      have hnd_shift :
          ∀ q : ℕ,
            nearestIntDist (-(q : ℝ) * (Real.sqrt 2 - 1) - Real.sqrt 3) =
              nearestIntDist (Int.cast (-(q : ℤ)) * Real.sqrt 2 - Real.sqrt 3) ∧
            nearestIntDist ((q : ℝ) * (Real.sqrt 2 - 1) - Real.sqrt 3) =
              nearestIntDist (Int.cast (q : ℤ) * Real.sqrt 2 - Real.sqrt 3) := by
        have hint_inv : ∀ (x : ℝ) (K : ℤ), nearestIntDist (x + Int.cast K) = nearestIntDist x := by
          intro x K
          apply le_antisymm
          · have h1 := nearestIntDist_le_abs_sub_int (x + Int.cast K) (round x + K)
            have heq : x + Int.cast K - Int.cast (round x + K) = x - Int.cast (round x) := by
              push_cast; ring
            rwa [heq] at h1
          · have h1 := nearestIntDist_le_abs_sub_int x (round (x + Int.cast K) - K)
            have heq : x - Int.cast (round (x + Int.cast K) - K) =
                x + Int.cast K - Int.cast (round (x + Int.cast K)) := by push_cast; ring
            rwa [heq] at h1
        intro q
        refine ⟨?_, ?_⟩
        · have hid : -(q : ℝ) * (Real.sqrt 2 - 1) - Real.sqrt 3 =
              (Int.cast (-(q : ℤ)) * Real.sqrt 2 - Real.sqrt 3) + Int.cast (q : ℤ) := by
            push_cast; ring
          rw [hid, hint_inv]
        · have hid : (q : ℝ) * (Real.sqrt 2 - 1) - Real.sqrt 3 =
              (Int.cast (q : ℤ) * Real.sqrt 2 - Real.sqrt 3) + Int.cast (-(q : ℤ)) := by
            push_cast; ring
          rw [hid, hint_inv]
      -- Lower bound `δ_min > 0` on `nearestIntDist (M * √2 - √3)` over all `|M| ≤ M₀` (including `M = 0`)
      have hmin_sep :
          ∀ M₀ : ℕ, ∃ δ_min > (0 : ℝ),
            ∀ M : ℤ, M.natAbs ≤ M₀ →
              δ_min ≤ nearestIntDist ((M : ℝ) * Real.sqrt 2 - Real.sqrt 3) := by
        intro M₀
        have hpt_pos :
            ∀ M : ℤ, 0 < nearestIntDist ((M : ℝ) * Real.sqrt 2 - Real.sqrt 3) := by
          intro M
          have hnn : 0 ≤ nearestIntDist ((M : ℝ) * Real.sqrt 2 - Real.sqrt 3) := by
            dsimp [nearestIntDist]; exact abs_nonneg _
          rcases eq_or_lt_of_le hnn with hz | hp
          · exfalso
            dsimp [nearestIntDist] at hz
            have heq0 : (M : ℝ) * Real.sqrt 2 - Real.sqrt 3 -
                (round ((M : ℝ) * Real.sqrt 2 - Real.sqrt 3) : ℝ) = 0 :=
              abs_eq_zero.mp hz.symm
            exact sqrt3_not_mem_int_sqrt2_add_int M
              (-round ((M : ℝ) * Real.sqrt 2 - Real.sqrt 3))
              (by push_cast; linarith)
          · exact hp
        let F : Finset ℤ := Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)
        have hF_ne : F.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        let δ_min : ℝ := F.inf' hF_ne
          (fun M => nearestIntDist ((M : ℝ) * Real.sqrt 2 - Real.sqrt 3))
        have hδ_pos : 0 < δ_min :=
          (Finset.lt_inf'_iff hF_ne).mpr (fun M _ => hpt_pos M)
        refine ⟨δ_min, hδ_pos, fun M hle => ?_⟩
        have hmem : M ∈ F := by
          rw [Finset.mem_Icc]
          have : |M| ≤ (M₀ : ℤ) := by
            have h1 : (M.natAbs : ℤ) ≤ (M₀ : ℤ) := by exact_mod_cast hle
            rwa [Int.natCast_natAbs] at h1
          have hb := abs_le.mp this
          omega
        exact Finset.inf'_le _ hmem
      have hdouble :
          ∀ u k : ℕ, (2 : ℝ) ^ k * (cfDen b₂ u : ℝ) ≤ (cfDen b₂ (u + 2 * k) : ℝ) := by
        intro u k
        induction k with
        | zero => simp
        | succ s ih =>
            have hr : cfDen b₂ ((u + 2 * s) + 2) =
                b₂ ((u + 2 * s) + 1) * cfDen b₂ ((u + 2 * s) + 1) + cfDen b₂ (u + 2 * s) := rfl
            have hge2 := hb₂_ge2 ((u + 2 * s) + 1)
            have h1 : cfDen b₂ (u + 2 * s) ≤ cfDen b₂ ((u + 2 * s) + 1) := by
              rcases eq_zero_or_pos (u + 2 * s) with hz | hp
              · rw [hz]; dsimp [cfDen]; exact hb₂_ge1 0
              · let j := u + 2 * s - 1
                rw [show u + 2 * s = j + 1 by omega]
                have hr0 : cfDen b₂ (j + 2) = b₂ (j + 1) * cfDen b₂ (j + 1) + cfDen b₂ j := rfl
                have hm0 := Nat.le_mul_of_pos_left (cfDen b₂ (j + 1)) (hb₂_ge1 (j + 1))
                rw [hr0]; omega
            have hm1 := Nat.le_mul_of_pos_left (cfDen b₂ ((u + 2 * s) + 1)) (hb₂_ge1 ((u + 2 * s) + 1))
            have h2x : 2 * cfDen b₂ (u + 2 * s) ≤ cfDen b₂ (u + 2 * (s + 1)) := by
              rw [show u + 2 * (s + 1) = (u + 2 * s) + 2 by omega, hr]; omega
            have h2x_r : 2 * (cfDen b₂ (u + 2 * s) : ℝ) ≤ (cfDen b₂ (u + 2 * (s + 1)) : ℝ) := by
              exact_mod_cast h2x
            rw [pow_succ']; linarith
      rcases hsingle with hzero_runs | halt_runs
      · intro ε hε M₀
        rw [hc2]
        obtain ⟨δ_min, hδ_min, hsep⟩ := hmin_sep M₀
        let η : ℝ := min ε δ_min
        have hη_pos : 0 < η := lt_min hε hδ_min
        let R : ℕ := Nat.ceil (2 / η) + 1
        obtain ⟨A, hA_ge, hz⟩ := hzero_runs (2 * R) 1
        -- `q_A(√3)` from `inhomOstrowskiDigit_spec`
        let q_A : ℕ := inhomOstrowskiConv b₂ (Real.sqrt 3) A
        have hqA_lt : q_A < cfDen b₂ A :=
          (inhomOstrowskiConv_ostrowskiDigit_eq hb₂_ge1 (Real.sqrt 3) A).1
        have htel := (inhomOstrowskiDigit_spec hb₂_ge1 (Real.sqrt 3)).2.2.2.1 A
        -- `|z_A(√3)| = |z_{A + 2 R}(√3)| < 1 / Q_{A + 2 R}`
        have hz_eq :
            ∀ j ≤ 2 * R,
              |inhomOstrowskiRem b₂ (Real.sqrt 3) A| =
                |inhomOstrowskiRem b₂ (Real.sqrt 3) (A + j)| := by
          intro j hj
          induction j with
          | zero => simp
          | succ s ih =>
              rw [ih (by omega)]
              have hs_step :
                  inhomOstrowskiRem b₂ (Real.sqrt 3) (A + (s + 1)) =
                    (inhomOstrowskiDigit b₂ (Real.sqrt 3) (A + s) : ℝ) * cfAbsErr b₂ (A + s) -
                      inhomOstrowskiRem b₂ (Real.sqrt 3) (A + s) := by
                rw [show A + (s + 1) = (A + s) + 1 by omega]; rfl
              have hzs : inhomOstrowskiDigit b₂ (Real.sqrt 3) (A + s) = 0 := hz s (by omega)
              rw [hs_step, hzs, Nat.cast_zero, zero_mul, zero_sub, abs_neg]
        have hz2R_spec :=
          (inhomOstrowskiDigit_spec hb₂_ge1 (Real.sqrt 3)).2.2.2.2 (A + 2 * R) (by omega)
        have hzA_lt :
            |inhomOstrowskiRem b₂ (Real.sqrt 3) A| < 1 / (cfDen b₂ (A + 2 * R) : ℝ) := by
          rw [hz_eq (2 * R) le_rfl]
          exact lt_of_le_of_lt hz2R_spec.1 hz2R_spec.2
        have hnd_qA :
            nearestIntDist ((q_A : ℝ) * (Real.sqrt 2 - 1) - Real.sqrt 3) <
              1 / (cfDen b₂ (A + 2 * R) : ℝ) := by
          have hle := nearestIntDist_le_abs_sub_int
            ((q_A : ℝ) * (Real.sqrt 2 - 1) - Real.sqrt 3)
            (inhomOstrowskiShift b₂ (Real.sqrt 3) A)
          rw [hcf2] at htel
          have heq_tel :
              (q_A : ℝ) * (Real.sqrt 2 - 1) - Real.sqrt 3 -
                  (inhomOstrowskiShift b₂ (Real.sqrt 3) A : ℝ) =
                (-1 : ℝ) ^ (A + 1) * inhomOstrowskiRem b₂ (Real.sqrt 3) A := htel
          rw [heq_tel, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hle
          exact lt_of_le_of_lt hle hzA_lt
        rw [(hnd_shift q_A).2] at hnd_qA
        -- Bound `1 / Q_{A + 2 R} ≤ 1 / (2^R Q_A) < η / Q_A ≤ η`
        have hQA_pos : (0 : ℝ) < (cfDen b₂ A : ℝ) := (cfDen_pos_na hb₂_ge1 A).2
        have hQA2R_pos : (0 : ℝ) < (cfDen b₂ (A + 2 * R) : ℝ) :=
          (cfDen_pos_na hb₂_ge1 (A + 2 * R)).2
        have hR_lt_2R : (R : ℝ) ≤ (2 : ℝ) ^ R := by
          induction R with
          | zero => norm_num
          | succ s ih =>
              push_cast
              have : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
              rw [pow_succ']; linarith
        have h2η_lt_R : 2 / η < (R : ℝ) := by dsimp [R]; push_cast; linarith [Nat.le_ceil (2 / η)]
        have h1_2R_lt_η : 1 / (2 : ℝ) ^ R < η := by
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
          rw [div_lt_iff₀ hpow_pos]
          have hm := (div_lt_iff₀ hη_pos).mp h2η_lt_R
          nlinarith
        have hQA_inv_le :
            (cfDen b₂ A : ℝ) / (cfDen b₂ (A + 2 * R) : ℝ) ≤ 1 / (2 : ℝ) ^ R := by
          rw [div_le_div_iff₀ hQA2R_pos (by positivity), one_mul, mul_comm]
          exact hdouble A R
        have hQA_ge1 : (1 : ℝ) ≤ (cfDen b₂ A : ℝ) := by
          exact_mod_cast (cfDen_pos_na hb₂_ge1 A).1
        have hnd_lt_η :
            nearestIntDist (((q_A : ℤ) : ℝ) * Real.sqrt 2 - Real.sqrt 3) < η := by
          have h1 : 1 / (cfDen b₂ (A + 2 * R) : ℝ) ≤
              (cfDen b₂ A : ℝ) / (cfDen b₂ (A + 2 * R) : ℝ) :=
            div_le_div_of_nonneg_right hQA_ge1 (le_of_lt hQA2R_pos)
          exact lt_trans (lt_of_lt_of_le hnd_qA (le_trans h1 hQA_inv_le)) h1_2R_lt_η
        have hqA_gt_M₀ : M₀ < ((q_A : ℤ)).natAbs := by
          by_contra hle
          push Not at hle
          have hge_δ := hsep (q_A : ℤ) hle
          have hlt_δ : nearestIntDist (((q_A : ℤ) : ℝ) * Real.sqrt 2 - Real.sqrt 3) < δ_min :=
            lt_of_lt_of_le hnd_lt_η (min_le_right _ _)
          linarith
        have hqA_ge1 : 1 ≤ ((q_A : ℤ)).natAbs := by omega
        refine ⟨(q_A : ℤ), le_of_lt hqA_gt_M₀, hqA_ge1, ?_⟩
        simp only [Int.natAbs_natCast]
        have hqA_lt_r : (q_A : ℝ) < (cfDen b₂ A : ℝ) := by exact_mod_cast hqA_lt
        have hnd_nn : 0 ≤ nearestIntDist (((q_A : ℤ) : ℝ) * Real.sqrt 2 - Real.sqrt 3) := by
          dsimp [nearestIntDist]; exact abs_nonneg _
        calc (q_A : ℝ) * nearestIntDist (((q_A : ℤ) : ℝ) * Real.sqrt 2 - Real.sqrt 3)
            ≤ (cfDen b₂ A : ℝ) * nearestIntDist (((q_A : ℤ) : ℝ) * Real.sqrt 2 - Real.sqrt 3) :=
              mul_le_mul_of_nonneg_right (le_of_lt hqA_lt_r) hnd_nn
          _ < (cfDen b₂ A : ℝ) * (1 / (cfDen b₂ (A + 2 * R) : ℝ)) :=
              mul_lt_mul_of_pos_left hnd_qA hQA_pos
          _ = (cfDen b₂ A : ℝ) / (cfDen b₂ (A + 2 * R) : ℝ) := mul_one_div _ _
          _ ≤ 1 / (2 : ℝ) ^ R := hQA_inv_le
          _ < η := h1_2R_lt_η
          _ ≤ ε := min_le_left _ _
      · intro ε hε M₀
        rw [hc2]
        obtain ⟨δ_min, hδ_min, hsep⟩ := hmin_sep M₀
        let η : ℝ := min ε δ_min
        have hη_pos : 0 < η := lt_min hε hδ_min
        let R : ℕ := Nat.ceil (4 / η) + 1
        have hR1 : 1 ≤ R := by dsimp [R]; omega
        obtain ⟨A, hA_ge, hwave⟩ := halt_runs R 1
        have hA1 : 1 ≤ A := le_trans (le_max_left 1 1) hA_ge
        obtain ⟨_, hwave_app⟩ := maximal_alternating_wave_exact_invariant_and_approx
          hb₂_ge1 (Real.sqrt 3) hA1 hwave
        obtain ⟨hqs_ge1, hqs_le, hnd_qs⟩ := hwave_app hR1
        let q_star : ℕ := cfDen b₂ (A - 1) - inhomOstrowskiConv b₂ (Real.sqrt 3) A
        change nearestIntDist (-(q_star : ℝ) * cfReal b₂ - Real.sqrt 3) <
          2 / (cfDen b₂ (A + 2 * R) : ℝ) at hnd_qs
        rw [hcf2, (hnd_shift q_star).1] at hnd_qs
        have hQAm1_le_QA : (cfDen b₂ (A - 1) : ℝ) ≤ (cfDen b₂ A : ℝ) := by
          rcases eq_zero_or_pos (A - 1) with hz | hp
          · rw [hz]; have hA_eq1 : A = 1 := by omega
            rw [hA_eq1]; dsimp [cfDen]; exact_mod_cast hb₂_ge1 0
          · let j := A - 1 - 1
            rw [show A - 1 = j + 1 by omega, show A = j + 2 by omega]
            have hr0 : cfDen b₂ (j + 2) = b₂ (j + 1) * cfDen b₂ (j + 1) + cfDen b₂ j := rfl
            have hm0 := Nat.le_mul_of_pos_left (cfDen b₂ (j + 1)) (hb₂_ge1 (j + 1))
            exact_mod_cast (by rw [hr0]; omega : cfDen b₂ (j + 1) ≤ cfDen b₂ (j + 2))
        have hQA_pos : (0 : ℝ) < (cfDen b₂ A : ℝ) := (cfDen_pos_na hb₂_ge1 A).2
        have hQA2R_pos : (0 : ℝ) < (cfDen b₂ (A + 2 * R) : ℝ) :=
          (cfDen_pos_na hb₂_ge1 (A + 2 * R)).2
        have hR_le_2R : (R : ℝ) ≤ (2 : ℝ) ^ R := by
          induction R with
          | zero => norm_num
          | succ s ih =>
              push_cast
              have : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
              rw [pow_succ']; linarith
        have h4η_lt_R : 4 / η < (R : ℝ) := by dsimp [R]; push_cast; linarith [Nat.le_ceil (4 / η)]
        have h2_2R_lt_η : 2 / (2 : ℝ) ^ R < η := by
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
          rw [div_lt_iff₀ hpow_pos]
          have hm := (div_lt_iff₀ hη_pos).mp h4η_lt_R
          nlinarith
        have hQA_inv_le :
            2 * (cfDen b₂ A : ℝ) / (cfDen b₂ (A + 2 * R) : ℝ) ≤ 2 / (2 : ℝ) ^ R := by
          rw [div_le_div_iff₀ hQA2R_pos (by positivity)]
          have hd := hdouble A R
          nlinarith
        have hQA_ge1 : (1 : ℝ) ≤ (cfDen b₂ A : ℝ) := by
          exact_mod_cast (cfDen_pos_na hb₂_ge1 A).1
        let M : ℤ := -(q_star : ℤ)
        have hnd_lt_η :
            nearestIntDist ((M : ℝ) * Real.sqrt 2 - Real.sqrt 3) < η := by
          have h1 : 2 / (cfDen b₂ (A + 2 * R) : ℝ) ≤
              2 * (cfDen b₂ A : ℝ) / (cfDen b₂ (A + 2 * R) : ℝ) := by
            rw [div_le_div_iff₀ hQA2R_pos hQA2R_pos]
            nlinarith
          exact lt_trans (lt_of_lt_of_le hnd_qs (le_trans h1 hQA_inv_le)) h2_2R_lt_η
        have hM_abs : M.natAbs = q_star := by dsimp [M]; simp
        have hM_ge1 : 1 ≤ M.natAbs := by rw [hM_abs]; exact hqs_ge1
        have hM_gt_M₀ : M₀ < M.natAbs := by
          by_contra hle
          push Not at hle
          have hge_δ := hsep M hle
          have hlt_δ : nearestIntDist ((M : ℝ) * Real.sqrt 2 - Real.sqrt 3) < δ_min :=
            lt_of_lt_of_le hnd_lt_η (min_le_right _ _)
          linarith
        refine ⟨M, le_of_lt hM_gt_M₀, hM_ge1, ?_⟩
        rw [hM_abs]
        have hqs_le_QA : (q_star : ℝ) ≤ (cfDen b₂ A : ℝ) :=
          le_trans (by exact_mod_cast hqs_le) hQAm1_le_QA
        have hnd_nn : 0 ≤ nearestIntDist ((M : ℝ) * Real.sqrt 2 - Real.sqrt 3) := by
          dsimp [nearestIntDist]; exact abs_nonneg _
        calc (q_star : ℝ) * nearestIntDist ((M : ℝ) * Real.sqrt 2 - Real.sqrt 3)
            ≤ (cfDen b₂ A : ℝ) * nearestIntDist ((M : ℝ) * Real.sqrt 2 - Real.sqrt 3) :=
              mul_le_mul_of_nonneg_right hqs_le_QA hnd_nn
          _ < (cfDen b₂ A : ℝ) * (2 / (cfDen b₂ (A + 2 * R) : ℝ)) :=
              mul_lt_mul_of_pos_left hnd_qs hQA_pos
          _ = 2 * (cfDen b₂ A : ℝ) / (cfDen b₂ (A + 2 * R) : ℝ) := by ring
          _ ≤ 2 / (2 : ℝ) ^ R := hQA_inv_le
          _ < η := h2_2R_lt_η
          _ ≤ ε := min_le_left _ _
  refine ⟨hiff_main, fun hsingle => ?_⟩
  have htw := hiff_main.mpr hsingle
  rcases hfour.2.2.1.mp htw with h1 | h2
  · exact hfour.2.2.2 (Or.inl h1)
  · exact hfour.2.2.2 (Or.inr (Or.inl h2))

/-! ## Section 4: Disjoint Prime / Coprime Zero-Run Cesàro Packing Obstruction -/

/-- **Universal Disjoint Coprime & Prime Zero-Run Cesàro Packing Bound**:
under any uniform lower bound `∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q α‖ ‖q β‖` (`η₀ > 0`, zero `Bad(ℝ)`
hypothesis), for **every** finite set `P_set : Finset ℕ` of pairwise coprime multipliers
(`∀ p ∈ P_set, 1 ≤ p`, `∀ p₁ ∈ P_set, ∀ p₂ ∈ P_set, p₁ ≠ p₂ → Nat.Coprime p₁ p₂` — in particular
**any finite set of primes**) satisfying `∀ p ∈ P_set, 1 ≤ η₀ * p²` and
`∀ p ∈ P_set, 4 * p ≤ 2^{⌊L / 2⌋}`, and every horizon `N₀ ≤ M`:
1. The zero-run start sets `Z_p ⊆ Finset.Ico N₀ M` of length-`(2 L + 2)` base-`α` zero runs in
   `±p β` are **100% pairwise disjoint** across `p ∈ P_set`,
2. **Exact Cesàro Density Packing Inequality**: `∑_{p ∈ P_set} Z_p.card ≤ M - N₀`! -/
theorem disjoint_coprime_zero_run_cesaro_packing_bound
    {α β η₀ : ℝ} {N₀ L M : ℕ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (hη₀ : 0 < η₀)
    (hlb : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β))
    (_hNM : N₀ ≤ M)
    (P_set : Finset ℕ)
    (hP_pos : ∀ p ∈ P_set, 1 ≤ p)
    (hP_cop : ∀ p₁ ∈ P_set, ∀ p₂ ∈ P_set, p₁ ≠ p₂ → Nat.Coprime p₁ p₂)
    (hP_floor : ∀ p ∈ P_set, 1 ≤ η₀ * (p : ℝ) ^ 2)
    (hP_cap : ∀ p ∈ P_set, 4 * (p : ℝ) ≤ (2 : ℝ) ^ (L / 2)) :
    let Z : ℕ → Finset ℕ := fun p =>
      (Finset.Ico N₀ M).filter (fun m =>
        (∀ j < 2 * L + 2, inhomOstrowskiDigitReal α ((p : ℝ) * β) (m + j) = 0) ∨
          (∀ j < 2 * L + 2, inhomOstrowskiDigitReal α (-((p : ℝ) * β)) (m + j) = 0))
    (∀ p₁ ∈ P_set, ∀ p₂ ∈ P_set, p₁ ≠ p₂ → Disjoint (Z p₁) (Z p₂)) ∧
      (∑ p ∈ P_set, (Z p).card) ≤ M - N₀ := by
  classical
  intro Z
  have hdisj : ∀ p₁ ∈ P_set, ∀ p₂ ∈ P_set, p₁ ≠ p₂ → Disjoint (Z p₁) (Z p₂) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    dsimp [Z] at hm₁ hm₂
    rw [Finset.mem_filter] at hm₁ hm₂
    have hm_ge : N₀ ≤ m := (Finset.mem_Ico.mp hm₁.1).1
    have hmL : N₀ ≤ m + L := le_trans hm_ge (Nat.le_add_right m L)
    have hcop := hP_cop p₁ hp₁ p₂ hp₂ hne
    have hrange : 2 * ((p₁ : ℝ) + (p₂ : ℝ)) ≤ (2 : ℝ) ^ (L / 2) := by
      have hc1 := hP_cap p₁ hp₁
      have hc2 := hP_cap p₂ hp₂
      linarith
    have hregime : 1 ≤ η₀ * (max p₁ p₂ : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ)) := by
      have hf1 := hP_floor p₁ hp₁
      have hp1_le_max : (p₁ : ℝ) ≤ (max p₁ p₂ : ℝ) := by
        exact_mod_cast le_max_left p₁ p₂
      have hp1_le_sum : (p₁ : ℝ) ≤ (p₁ : ℝ) + (p₂ : ℝ) := by
        have : (0 : ℝ) ≤ (p₂ : ℝ) := Nat.cast_nonneg p₂
        linarith
      have hsq_le : (p₁ : ℝ) ^ 2 ≤ (max p₁ p₂ : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ)) := by
        calc (p₁ : ℝ) ^ 2 = (p₁ : ℝ) * (p₁ : ℝ) := sq _
          _ ≤ (max p₁ p₂ : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ)) :=
            mul_le_mul hp1_le_max hp1_le_sum (Nat.cast_nonneg _) (by positivity)
      calc (1 : ℝ) ≤ η₀ * (p₁ : ℝ) ^ 2 := hf1
        _ ≤ η₀ * ((max p₁ p₂ : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq_le (le_of_lt hη₀)
        _ = η₀ * (max p₁ p₂ : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ)) := by ring
    exact eta_free_coprime_zero_run_mutual_exclusion
      hirr hη₀ hlb (hP_pos p₁ hp₁) (hP_pos p₂ hp₂) hcop hmL hrange (Or.inr hregime)
      hm₁.2 hm₂.2
  refine ⟨hdisj, ?_⟩
  have hbiUnion_sub : P_set.biUnion Z ⊆ Finset.Ico N₀ M := by
    intro m hm
    rw [Finset.mem_biUnion] at hm
    obtain ⟨p, _, hmp⟩ := hm
    exact (Finset.mem_filter.mp hmp).1
  have hcard_eq : (P_set.biUnion Z).card = ∑ p ∈ P_set, (Z p).card :=
    Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ hne => hdisj p₁ hp₁ p₂ hp₂ hne)
  calc (∑ p ∈ P_set, (Z p).card)
      = (P_set.biUnion Z).card := hcard_eq.symm
    _ ≤ (Finset.Ico N₀ M).card := Finset.card_le_card hbiUnion_sub
    _ = M - N₀ := Nat.card_Ico N₀ M

/-- **Prime Zero-Run Cesàro Packing Obstruction on `(√2, √3)` up to `(1 + √2)^L / 8`**:
under any uniform lower bound `∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q √2‖ ‖q √3‖` (`η₀ > 0`), for **every**
finite set of primes `P_primes : Finset ℕ` (`∀ p ∈ P_primes, Nat.Prime p`) satisfying
`∀ p ∈ P_primes, 1 ≤ η₀ * p²` and `∀ p ∈ P_primes, 8 * p ≤ (1 + √2)^L`, and every horizon `N₀ ≤ M`,
the length-`(2 L + 2)` base-`√2` zero-run start sets `Z_p ⊆ [N₀, M)` of `±p √3` are **pairwise
disjoint** across all `p ∈ P_primes` and satisfy `∑_{p ∈ P_primes} Z_p.card ≤ M - N₀`! -/
theorem sqrt2_sqrt3_prime_zero_run_cesaro_packing
    {η₀ : ℝ} {N₀ L M : ℕ} (hη₀ : 0 < η₀)
    (hlb : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) *
        nearestIntDist ((q : ℝ) * Real.sqrt 3))
    (_hNM : N₀ ≤ M)
    (P_primes : Finset ℕ)
    (hprime : ∀ p ∈ P_primes, Nat.Prime p)
    (hfloor : ∀ p ∈ P_primes, 1 ≤ η₀ * (p : ℝ) ^ 2)
    (hcap : ∀ p ∈ P_primes, 8 * (p : ℝ) ≤ (1 + Real.sqrt 2) ^ L) :
    let Z : ℕ → Finset ℕ := fun p =>
      (Finset.Ico N₀ M).filter (fun m =>
        (∀ j < 2 * L + 2, inhomOstrowskiDigitReal (Real.sqrt 2) ((p : ℝ) * Real.sqrt 3) (m + j) = 0) ∨
          (∀ j < 2 * L + 2, inhomOstrowskiDigitReal (Real.sqrt 2) (-((p : ℝ) * Real.sqrt 3)) (m + j) = 0))
    (∀ p₁ ∈ P_primes, ∀ p₂ ∈ P_primes, p₁ ≠ p₂ → Disjoint (Z p₁) (Z p₂)) ∧
      (∑ p ∈ P_primes, (Z p).card) ≤ M - N₀ := by
  classical
  intro Z
  have hirr2 : ∀ q : ℚ, (q : ℝ) ≠ Real.sqrt 2 := by
    intro q hq
    have hsq : (q : ℝ) ^ 2 = 2 := by rw [hq]; exact Real.sq_sqrt (by norm_num)
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
    rw [Rat.cast_def q, div_pow] at hsq
    have hmul : (q.num : ℝ) ^ 2 = 2 * (q.den : ℝ) ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 (ne_of_gt hden_pos))).mp hsq
    have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
      have hz : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
      have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = q.num ^ 2 := by push_cast; exact sq_abs q.num
      have h2 : ((2 * q.den ^ 2 : ℕ) : ℤ) = 2 * (q.den : ℤ) ^ 2 := by push_cast; rfl
      omega
    have hcop_sq : Nat.Coprime (q.num.natAbs ^ 2) (q.den ^ 2) := q.reduced.pow 2 2
    have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨2, by rw [hnat, mul_comm]⟩
    have hg := Nat.dvd_gcd hdvd (dvd_refl (q.den ^ 2))
    rw [hcop_sq.gcd_eq_one] at hg
    rw [Nat.eq_one_of_dvd_one hg, mul_one] at hnat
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
  have hlam_gt1 : (1 : ℝ) < 1 + Real.sqrt 2 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hT_le :
      ∀ m : ℕ,
        (cfDen b₂ m : ℝ) / (cfDen b₂ (m + L + 1) : ℝ) +
          (cfDen b₂ (m + L) : ℝ) / (cfDen b₂ (m + 2 * L + 2) : ℝ) ≤
        4 / (1 + Real.sqrt 2) ^ L := by
    intro m
    have hrat :
        ∀ a c : ℕ, L ≤ c - a → a ≤ c →
          (cfDen b₂ a : ℝ) / (cfDen b₂ c : ℝ) ≤ 2 / (1 + Real.sqrt 2) ^ L := by
      intro a c hLc hac
      have hQc_pos : (0 : ℝ) < (cfDen b₂ c : ℝ) := (cfDen_pos_na hb₂ c).2
      have hpow_pos : (0 : ℝ) < (1 + Real.sqrt 2) ^ L := by positivity
      rw [div_le_div_iff₀ hQc_pos hpow_pos]
      have hhi := (hsandwich2 a).2
      have hlo := (hsandwich2 c).1
      have hpow_le : (1 + Real.sqrt 2) ^ a * (1 + Real.sqrt 2) ^ L ≤ (1 + Real.sqrt 2) ^ c := by
        rw [← pow_add]; exact pow_le_pow_right₀ (le_of_lt hlam_gt1) (by omega)
      calc (cfDen b₂ a : ℝ) * (1 + Real.sqrt 2) ^ L
          ≤ (1 + Real.sqrt 2) ^ a * (1 + Real.sqrt 2) ^ L :=
            mul_le_mul_of_nonneg_right hhi (by positivity)
        _ ≤ (1 + Real.sqrt 2) ^ c := hpow_le
        _ = 2 * ((1 + Real.sqrt 2) ^ c / 2) := by ring
        _ ≤ 2 * (cfDen b₂ c : ℝ) := mul_le_mul_of_nonneg_left hlo two_pos.le
    have r1 := hrat m (m + L + 1) (by omega) (by omega)
    have r2 := hrat (m + L) (m + 2 * L + 2) (by omega) (by omega)
    linarith [show 2 / (1 + Real.sqrt 2) ^ L + 2 / (1 + Real.sqrt 2) ^ L =
      4 / (1 + Real.sqrt 2) ^ L by ring]
  have hdisj : ∀ p₁ ∈ P_primes, ∀ p₂ ∈ P_primes, p₁ ≠ p₂ → Disjoint (Z p₁) (Z p₂) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    dsimp [Z] at hm₁ hm₂
    rw [Finset.mem_filter] at hm₁ hm₂
    have hm_ge : N₀ ≤ m := (Finset.mem_Ico.mp hm₁.1).1
    have hp₁_pos : 1 ≤ p₁ := le_trans (by norm_num) (hprime p₁ hp₁).two_le
    have hp₂_pos : 1 ≤ p₂ := le_trans (by norm_num) (hprime p₂ hp₂).two_le
    have hcop : Nat.Coprime p₁ p₂ :=
      (Nat.coprime_primes (hprime p₁ hp₁) (hprime p₂ hp₂)).mpr hne
    let B : ℕ := m + 2 * L + 1
    have hB1 : B + 1 = m + 2 * L + 2 := by omega
    have hz₁_Icc :
        (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal (Real.sqrt 2) ((p₁ : ℝ) * Real.sqrt 3) k = 0) ∨
          (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal (Real.sqrt 2) (-((p₁ : ℝ) * Real.sqrt 3)) k = 0) := by
      rcases hm₁.2 with h1 | h2
      · refine Or.inl (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk; rw [show k = m + (k - m) by omega]; exact h1 (k - m) (by omega)
      · refine Or.inr (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk; rw [show k = m + (k - m) by omega]; exact h2 (k - m) (by omega)
    have hz₂_Icc :
        (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal (Real.sqrt 2) ((p₂ : ℝ) * Real.sqrt 3) k = 0) ∨
          (∀ k ∈ Finset.Icc m B, inhomOstrowskiDigitReal (Real.sqrt 2) (-((p₂ : ℝ) * Real.sqrt 3)) k = 0) := by
      rcases hm₂.2 with h1 | h2
      · refine Or.inl (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk; rw [show k = m + (k - m) by omega]; exact h1 (k - m) (by omega)
      · refine Or.inr (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk; rw [show k = m + (k - m) by omega]; exact h2 (k - m) (by omega)
    have hpow_pos : (0 : ℝ) < (1 + Real.sqrt 2) ^ L := by positivity
    have hsum_inv : (p₁ : ℝ) + (p₂ : ℝ) ≤ (1 + Real.sqrt 2) ^ L / 4 := by
      have c1 := hcap p₁ hp₁; have c2 := hcap p₂ hp₂; linarith
    have hthr :
        ((p₁ : ℝ) + (p₂ : ℝ)) *
          ((gaussConvDen (Real.sqrt 2) m : ℝ) / (gaussConvDen (Real.sqrt 2) (m + L + 1) : ℝ) +
            (gaussConvDen (Real.sqrt 2) (m + L) : ℝ) / (gaussConvDen (Real.sqrt 2) (B + 1) : ℝ)) ≤ 1 := by
      rw [hB1]
      calc ((p₁ : ℝ) + (p₂ : ℝ)) *
              ((cfDen b₂ m : ℝ) / (cfDen b₂ (m + L + 1) : ℝ) +
                (cfDen b₂ (m + L) : ℝ) / (cfDen b₂ (m + 2 * L + 2) : ℝ))
          ≤ ((p₁ : ℝ) + (p₂ : ℝ)) * (4 / (1 + Real.sqrt 2) ^ L) :=
            mul_le_mul_of_nonneg_left (hT_le m) (by positivity)
        _ ≤ ((1 + Real.sqrt 2) ^ L / 4) * (4 / (1 + Real.sqrt 2) ^ L) :=
            mul_le_mul_of_nonneg_right hsum_inv (by positivity)
        _ = 1 := by field_simp [ne_of_gt hpow_pos]
    have hpl := coprime_zero_run_carry_phase_locking_and_hyperbolic_collapse
      hirr2 (Real.sqrt 3) hp₁_pos hp₂_pos hcop (Nat.le_add_right m L) (by omega : m + L ≤ B)
      hthr hz₁_Icc hz₂_Icc
    dsimp only at hpl
    have hQ_ge_idx : m + L ≤ gaussConvDen (Real.sqrt 2) (m + L) := by
      suffices hrec : ∀ n : ℕ, n ≤ cfDen b₂ n ∧ n + 1 ≤ cfDen b₂ (n + 1) from (hrec (m + L)).1
      intro n
      induction n with
      | zero => exact ⟨Nat.zero_le _, hb₂ 0⟩
      | succ k ih =>
          refine ⟨ih.2, ?_⟩
          have hr : cfDen b₂ (k + 2) = b₂ (k + 1) * cfDen b₂ (k + 1) + cfDen b₂ k := rfl
          have hp0 : 1 ≤ cfDen b₂ k := (cfDen_pos_na hb₂ k).1
          have hm0 := le_trans ih.2 (Nat.le_mul_of_pos_left _ (hb₂ (k + 1)))
          rw [hr]; omega
    have hQ_ge_N0 : N₀ ≤ gaussConvDen (Real.sqrt 2) (m + L) :=
      le_trans (le_trans hm_ge (Nat.le_add_right m L)) hQ_ge_idx
    have hη_le := hlb (gaussConvDen (Real.sqrt 2) (m + L)) hQ_ge_N0
      (cfDen_pos_na hb₂ (m + L)).1
    have hη_lt_inv : η₀ < 1 / ((max p₁ p₂ : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) :=
      lt_of_le_of_lt hη_le (lt_of_lt_of_le hpl.2.2.2 hpl.2.2.1)
    have hmax_pos : (0 : ℝ) < (max p₁ p₂ : ℝ) := by
      exact_mod_cast le_trans hp₁_pos (le_max_left p₁ p₂)
    have hsum_pos : (0 : ℝ) < (p₁ : ℝ) + (p₂ : ℝ) := by
      have : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁_pos
      have : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂_pos
      linarith
    have hlt1 := (lt_div_iff₀ (mul_pos hmax_pos hsum_pos)).mp hη_lt_inv
    have hf1 := hfloor p₁ hp₁
    have hp1_le_max : (p₁ : ℝ) ≤ (max p₁ p₂ : ℝ) := by exact_mod_cast le_max_left p₁ p₂
    have hp1_le_sum : (p₁ : ℝ) ≤ (p₁ : ℝ) + (p₂ : ℝ) := by
      have : (0 : ℝ) ≤ (p₂ : ℝ) := Nat.cast_nonneg p₂; linarith
    have hsq_le : (p₁ : ℝ) ^ 2 ≤ (max p₁ p₂ : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ)) := by
      calc (p₁ : ℝ) ^ 2 = (p₁ : ℝ) * (p₁ : ℝ) := sq _
        _ ≤ (max p₁ p₂ : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ)) :=
          mul_le_mul hp1_le_max hp1_le_sum (Nat.cast_nonneg _) (by positivity)
    have hge1 : 1 ≤ η₀ * ((max p₁ p₂ : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) :=
      le_trans hf1 (mul_le_mul_of_nonneg_left hsq_le (le_of_lt hη₀))
    linarith
  refine ⟨hdisj, ?_⟩
  have hbiUnion_sub : P_primes.biUnion Z ⊆ Finset.Ico N₀ M := by
    intro m hm
    rw [Finset.mem_biUnion] at hm
    obtain ⟨p, _, hmp⟩ := hm
    exact (Finset.mem_filter.mp hmp).1
  calc (∑ p ∈ P_primes, (Z p).card)
      = (P_primes.biUnion Z).card :=
        (Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ hne => hdisj p₁ hp₁ p₂ hp₂ hne)).symm
    _ ≤ (Finset.Ico N₀ M).card := Finset.card_le_card hbiUnion_sub
    _ = M - N₀ := Nat.card_Ico N₀ M

end TruthMines.LittlewoodConjecture
