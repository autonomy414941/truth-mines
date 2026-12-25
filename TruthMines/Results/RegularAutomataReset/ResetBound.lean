module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import TruthMines.Results.RegularAutomataReset.LinearBound
import Mathlib.Tactic.NormNum

/-!
# Harmonic and Logarithmic Reset-Threshold Bounds for Regular Automata

Combining the single-letter initial merge (`k = 1 → ≥ 2`) with iterative backward dual-complement
extension (`k → > k` for `2 ≤ k ≤ n - 1`) yields:

1. **Parameterized discrete bound** (`resetThreshold_le_of_isRegularWithBound_proof`): for any
   synchronizing automaton `A` admitting a regular word collection of maximum word length `ℓ`,
   `A.resetThreshold ≤ 1 + ∑ k ∈ Ico 2 n, (n + 1 + ℓ - max(⌈n / k⌉, ⌈n / (n - k)⌉))`.
2. **Discrete regular bound** (`regular_resetThreshold_le_sum_proof`, Volkov Entry D4): for any regular
   synchronizing automaton `A` on `n = |Q|` states,
   `A.resetThreshold ≤ 1 + ∑ k ∈ Ico 2 n, (2n - max(⌈n / k⌉, ⌈n / (n - k)⌉))`.
3. **Closed-form rational harmonic bound** (`regular_resetThreshold_le_harmonic_proof`): for `n ≥ 2`,
   `(A.resetThreshold : ℚ) ≤ 2n^2 - 2n H_{⌊n / 2⌋} - 3n + 3`.
4. **Closed-form real logarithmic bounds** (`regular_resetThreshold_le_log_proof`,
   `regular_resetThreshold_lt_log_half_proof`): for `n ≥ 2`,
   `(A.resetThreshold : ℝ) ≤ 2n^2 - 2n ln(⌊n / 2⌋ + 1) - 3n + 3 < 2n^2 - 2n ln(n / 2) - 3n + 3`.
5. **Strict global improvement over Rystsov (1995)** (`regular_resetThreshold_lt_rystsov_proof`,
   `regular_resetThreshold_lt_rystsov_refined_proof`): `A.resetThreshold < 2(n - 1)^2` for all `n ≥ 2`
   and `A.resetThreshold < 1 + (n - 2)(2n - 2)` for all `n ≥ 3`, plus the exact Černý bound
   `A.resetThreshold ≤ (n - 1)^2` for `n ≤ 3` (`regular_resetThreshold_le_cerny_of_card_le_three_proof`).
-/

@[expose] public section


namespace TruthMines.Results.RegularAutomataReset

open scoped BigOperators
open TruthMines.Core.Automata

section BackwardRecursion

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]

private lemma exists_preimage_univ_of_two_le_card {A : Automaton Q α} {ℓ : ℕ}
    (hReg : IsRegularWithBound A ℓ) (hSync : A.IsSynchronizing) :
    ∀ (rem : ℕ) (T : Finset Q),
      2 ≤ T.card →
      Fintype.card Q - T.card ≤ rem →
      ∃ w : List α,
        A.preimage T w = Finset.univ ∧
        w.length ≤
          ∑ j ∈ Finset.Ico T.card (Fintype.card Q),
            (Fintype.card Q + 1 + ℓ - dualRankLower (Fintype.card Q) j) := by
  set n := Fintype.card Q
  intro rem
  induction rem with
  | zero =>
      intro T _ hRemZero
      have hCardLe : T.card ≤ n := Finset.card_le_univ T
      have hCardEq : T.card = n := by omega
      have hUniv : T = Finset.univ := Finset.eq_univ_of_card T hCardEq
      refine ⟨[], ?_, by simp⟩
      rw [Automaton.preimage_nil, hUniv]
  | succ rem ih =>
      intro T hTwoLe hRemLe
      have hCardLe : T.card ≤ n := Finset.card_le_univ T
      by_cases hFull : T.card = n
      · have hUniv : T = Finset.univ := Finset.eq_univ_of_card T hFull
        refine ⟨[], ?_, by simp⟩
        rw [Automaton.preimage_nil, hUniv]
      · have hLt : T.card < n := lt_of_le_of_ne hCardLe hFull
        rcases exists_extending_word_of_isRegularWithBound hReg hSync (by omega) hLt with
          ⟨v, hvLen, hvGt⟩
        let T' : Finset Q := A.preimage T v
        have hT'Gt : T.card < T'.card := hvGt
        have hT'Le : T'.card ≤ n := Finset.card_le_univ T'
        rcases ih T' (by omega) (by omega) with ⟨w', hw'Univ, hw'Len⟩
        refine ⟨w' ++ v, ?_, ?_⟩
        · rw [Automaton.preimage_append]
          exact hw'Univ
        · rw [List.length_append]
          let f : ℕ → ℕ := fun j => n + 1 + ℓ - dualRankLower n j
          have hSplit :=
            Finset.sum_Ico_consecutive f (show T.card ≤ T'.card by omega) hT'Le
          have hFirstGe : f T.card ≤ ∑ j ∈ Finset.Ico T.card T'.card, f j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_Ico.mpr ⟨le_rfl, hT'Gt⟩)
          change w'.length + v.length ≤ ∑ j ∈ Finset.Ico T.card n, f j
          rw [← hSplit]
          have hvF : v.length ≤ f T.card := hvLen
          have hw'F : w'.length ≤ ∑ j ∈ Finset.Ico T'.card n, f j := hw'Len
          omega

/-- **Parameterized discrete reset-threshold bound**: for any synchronizing automaton `A`
admitting a regular word collection of maximum word length `ℓ`,
`A.resetThreshold ≤ 1 + ∑ k ∈ Ico 2 |Q|, (|Q| + 1 + ℓ - dualRankLower |Q| k)`. -/
theorem resetThreshold_le_of_isRegularWithBound_proof {A : Automaton Q α} {ℓ : ℕ}
    (hReg : IsRegularWithBound A ℓ) (hSync : A.IsSynchronizing) :
    A.resetThreshold ≤
      1 + ∑ k ∈ Finset.Ico 2 (Fintype.card Q),
            (Fintype.card Q + 1 + ℓ - dualRankLower (Fintype.card Q) k) := by
  set n := Fintype.card Q
  by_cases hn2 : 2 ≤ n
  · rcases A.exists_letter_two_le_card_preimage_singleton hn2 hSync with ⟨sym, q₀, hTwoLe⟩
    let T₀ : Finset Q := A.preimage {q₀} [sym]
    rcases exists_preimage_univ_of_two_le_card hReg hSync (n - T₀.card) T₀ hTwoLe le_rfl with
      ⟨w, hwUniv, hwLen⟩
    have hReset : A.IsResetWord (w ++ [sym]) := by
      refine ⟨q₀, fun q => ?_⟩
      have hInUniv : q ∈ A.preimage {q₀} (w ++ [sym]) := by
        rw [Automaton.preimage_append]
        change q ∈ A.preimage T₀ w
        rw [hwUniv]
        exact Finset.mem_univ q
      simpa using hInUniv
    have hSub : Finset.Ico T₀.card n ⊆ Finset.Ico 2 n :=
      Finset.Ico_subset_Ico hTwoLe le_rfl
    have hSumLe :
        (∑ k ∈ Finset.Ico T₀.card n, (n + 1 + ℓ - dualRankLower n k)) ≤
          ∑ k ∈ Finset.Ico 2 n, (n + 1 + ℓ - dualRankLower n k) :=
      Finset.sum_le_sum_of_subset hSub
    calc
      A.resetThreshold ≤ (w ++ [sym]).length := A.resetThreshold_le_of_isResetWord hReset
      _ = 1 + w.length := by simp [Nat.add_comm]
      _ ≤ 1 + ∑ k ∈ Finset.Ico 2 n, (n + 1 + ℓ - dualRankLower n k) :=
        Nat.add_le_add_left (hwLen.trans hSumLe) 1
  · have hPos : 1 ≤ n := Fintype.card_pos
    have hn1 : n = 1 := by omega
    have hImgLe : (A.image Finset.univ []).card ≤ 1 := by
      rw [Automaton.image_nil, Finset.card_univ]
      omega
    have hRtZero : A.resetThreshold ≤ 0 :=
      (A.resetThreshold_le_of_card_image_le_one hImgLe).trans (by simp)
    omega

/-- **Discrete reset-threshold bound for regular synchronizing automata** (Volkov Entry D4):
`A.resetThreshold ≤ 1 + ∑ k ∈ Ico 2 |Q|, (2|Q| - max(⌈|Q| / k⌉, ⌈|Q| / (|Q| - k)⌉))`. -/
theorem regular_resetThreshold_le_sum_proof {A : Automaton Q α}
    (hReg : IsRegular A) (hSync : A.IsSynchronizing) :
    A.resetThreshold ≤
      1 + ∑ k ∈ Finset.Ico 2 (Fintype.card Q),
            (2 * Fintype.card Q - dualRankLower (Fintype.card Q) k) := by
  have hPos : 1 ≤ Fintype.card Q := Fintype.card_pos
  have hParam := resetThreshold_le_of_isRegularWithBound_proof hReg.isRegularWithBound hSync
  have hEq : Fintype.card Q + 1 + (Fintype.card Q - 1) = 2 * Fintype.card Q := by omega
  simpa only [hEq] using hParam

end BackwardRecursion

section HarmonicArithmetic

private lemma harmonic_eq_sum_Ico (t : ℕ) :
    harmonic t = ∑ i ∈ Finset.Ico 1 (t + 1), (i : ℚ)⁻¹ := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [harmonic_succ, ih]
      have hSplit :=
        Finset.sum_Ico_consecutive (fun i : ℕ => (i : ℚ)⁻¹)
          (show 1 ≤ t + 1 by omega) (show t + 1 ≤ t + 2 by omega)
      rw [← hSplit]
      have hSing : Finset.Ico (t + 1) (t + 2) = {t + 1} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hSing, Finset.sum_singleton]

private lemma harmonic_mono {a b : ℕ} (hab : a ≤ b) :
    harmonic a ≤ harmonic b := by
  rw [harmonic_eq_sum_Ico a, harmonic_eq_sum_Ico b]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Ico_subset_Ico le_rfl (by omega)
  · intro i _ _
    positivity

private lemma div_le_ceilDiv_cast (n d : ℕ) (hd : 1 ≤ d) :
    (n : ℚ) * (d : ℚ)⁻¹ ≤ (((n + d - 1) / d : ℕ) : ℚ) := by
  have hNat : n ≤ ((n + d - 1) / d) * d := by
    have hDivMod := Nat.div_add_mod (n + d - 1) d
    have hModLt : (n + d - 1) % d < d := Nat.mod_lt _ (by omega)
    have hComm : d * ((n + d - 1) / d) = ((n + d - 1) / d) * d := Nat.mul_comm _ _
    omega
  have hCast : (n : ℚ) ≤ (((n + d - 1) / d : ℕ) : ℚ) * (d : ℚ) := by
    exact_mod_cast hNat
  have hdPos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hMul := mul_le_mul_of_nonneg_right hCast (inv_nonneg.mpr (le_of_lt hdPos))
  rwa [mul_assoc, mul_inv_cancel₀ (ne_of_gt hdPos), mul_one] at hMul

private lemma harmonic_lower_sum_dualRankLower (n : ℕ) (hn : 2 ≤ n) :
    2 * (n : ℚ) * harmonic (n / 2) - (n : ℚ) - 2 ≤
      ∑ k ∈ Finset.Ico 2 n, (dualRankLower n k : ℚ) := by
  set m := n / 2
  have hm1 : 1 ≤ m := by omega
  have hSplit :=
    Finset.sum_Ico_consecutive (fun k : ℕ => (dualRankLower n k : ℚ))
      (show 2 ≤ m + 1 by omega) (show m + 1 ≤ n by omega)
  rw [← hSplit]
  have hLeft :
      (n : ℚ) * (harmonic m - 1) ≤ ∑ k ∈ Finset.Ico 2 (m + 1), (dualRankLower n k : ℚ) := by
    have hHarmSplit :
        harmonic m = 1 + ∑ k ∈ Finset.Ico 2 (m + 1), (k : ℚ)⁻¹ := by
      rw [harmonic_eq_sum_Ico m]
      have hConsec :=
        Finset.sum_Ico_consecutive (fun k : ℕ => (k : ℚ)⁻¹)
          (show 1 ≤ 2 by omega) (show 2 ≤ m + 1 by omega)
      rw [← hConsec]
      have hOne : Finset.Ico 1 2 = {1} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hOne, Finset.sum_singleton]
      norm_num
    have hEqSum :
        (n : ℚ) * (harmonic m - 1) = ∑ k ∈ Finset.Ico 2 (m + 1), (n : ℚ) * (k : ℚ)⁻¹ := by
      rw [hHarmSplit]
      ring_nf
      rw [Finset.mul_sum]
    rw [hEqSum]
    apply Finset.sum_le_sum
    intro k hk
    have hkGe : 1 ≤ k := by
      have := (Finset.mem_Ico.mp hk).1
      omega
    have hCeil := div_le_ceilDiv_cast n k hkGe
    have hMax : ((n + k - 1) / k : ℕ) ≤ dualRankLower n k := le_max_left _ _
    exact hCeil.trans (by exact_mod_cast hMax)
  have hRight :
      (n : ℚ) * harmonic m - 2 ≤ ∑ k ∈ Finset.Ico (m + 1) n, (dualRankLower n k : ℚ) := by
    have hStep :
        ∑ k ∈ Finset.Ico (m + 1) n, (n : ℚ) * ((n - k : ℕ) : ℚ)⁻¹ ≤
          ∑ k ∈ Finset.Ico (m + 1) n, (dualRankLower n k : ℚ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkLt : k < n := (Finset.mem_Ico.mp hk).2
      have hCeil := div_le_ceilDiv_cast n (n - k) (by omega)
      have hMax : ((n + (n - k) - 1) / (n - k) : ℕ) ≤ dualRankLower n k := le_max_right _ _
      exact hCeil.trans (by exact_mod_cast hMax)
    have hReindex :
        (∑ k ∈ Finset.Ico (m + 1) n, (n : ℚ) * ((n - k : ℕ) : ℚ)⁻¹) =
          (n : ℚ) * harmonic (n - m - 1) := by
      rw [harmonic_eq_sum_Ico (n - m - 1), Finset.mul_sum]
      have hSubCancel : n - m - 1 + 1 = n - m := by omega
      rw [hSubCancel]
      refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ hEq
        have h1 := (Finset.mem_Ico.mp hk₁).2
        have h2 := (Finset.mem_Ico.mp hk₂).2
        omega
      · intro j hj
        rcases Finset.mem_Ico.mp hj with ⟨hj1, hj2⟩
        refine ⟨n - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _
        rfl
    have hParity : (n : ℚ) * harmonic m - 2 ≤ (n : ℚ) * harmonic (n - m - 1) := by
      rcases Nat.mod_two_eq_zero_or_one n with hEven | hOdd
      · have hnEq : n = 2 * m := by omega
        have hIdx : n - m - 1 = m - 1 := by omega
        rw [hIdx]
        have hmSucc : m = (m - 1) + 1 := by omega
        have hHarmM : harmonic m = harmonic (m - 1) + (m : ℚ)⁻¹ := by
          conv_lhs => rw [hmSucc]
          rw [harmonic_succ, ← hmSucc]
        have hmNeZ : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        have hnCast : (n : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hnEq
        rw [hHarmM, hnCast]
        have hCancel : 2 * (m : ℚ) * (m : ℚ)⁻¹ = 2 := by
          rw [mul_assoc, mul_inv_cancel₀ hmNeZ, mul_one]
        linarith
      · have hIdx : n - m - 1 = m := by omega
        rw [hIdx]
        linarith
    linarith
  linarith

end HarmonicArithmetic

section MainBounds

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Harmonic upper bound on the reset threshold of regular synchronizing automata**
(improving Rystsov 1995 / Volkov Entry D4): for every `n = |Q| ≥ 2`,
`(A.resetThreshold : ℚ) ≤ 2n^2 - 2n H_{⌊n / 2⌋} - 3n + 3`. -/
theorem regular_resetThreshold_le_harmonic_proof {A : Automaton Q α}
    (hCard : 2 ≤ Fintype.card Q) (hReg : IsRegular A) (hSync : A.IsSynchronizing) :
    (A.resetThreshold : ℚ) ≤
      2 * (Fintype.card Q : ℚ) ^ 2 -
        2 * (Fintype.card Q : ℚ) * harmonic (Fintype.card Q / 2) -
        3 * (Fintype.card Q : ℚ) + 3 := by
  have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  set n := Fintype.card Q
  have hDisc : (A.resetThreshold : ℚ) ≤
      ((1 + ∑ k ∈ Finset.Ico 2 n, (2 * n - dualRankLower n k) : ℕ) : ℚ) := by
    exact_mod_cast regular_resetThreshold_le_sum_proof hReg hSync
  have hCastSum :
      ((1 + ∑ k ∈ Finset.Ico 2 n, (2 * n - dualRankLower n k) : ℕ) : ℚ) =
        2 * (n : ℚ) ^ 2 - 4 * (n : ℚ) + 1 -
          ∑ k ∈ Finset.Ico 2 n, (dualRankLower n k : ℚ) := by
    push_cast
    have hTerm :
        ∀ k ∈ Finset.Ico 2 n,
          (((2 * n - dualRankLower n k : ℕ) : ℚ)) =
            2 * (n : ℚ) - (dualRankLower n k : ℚ) := by
      intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk2, hkLt⟩
      have hLe : dualRankLower n k ≤ 2 * n :=
        (dualRankLower_le n k (by omega) hkLt).trans (by omega)
      rw [Nat.cast_sub hLe]
      push_cast
      ring
    rw [Finset.sum_congr rfl hTerm, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hCard]
    push_cast
    ring
  have hHarm := harmonic_lower_sum_dualRankLower n hCard
  linarith

/-- **Logarithmic upper bound on the reset threshold of regular synchronizing automata**:
for every `n = |Q| ≥ 2`,
`(A.resetThreshold : ℝ) ≤ 2n^2 - 2n ln(⌊n / 2⌋ + 1) - 3n + 3`. -/
theorem regular_resetThreshold_le_log_proof {A : Automaton Q α}
    (hCard : 2 ≤ Fintype.card Q) (hReg : IsRegular A) (hSync : A.IsSynchronizing) :
    (A.resetThreshold : ℝ) ≤
      2 * (Fintype.card Q : ℝ) ^ 2 -
        2 * (Fintype.card Q : ℝ) * Real.log (((Fintype.card Q / 2 : ℕ) : ℝ) + 1) -
        3 * (Fintype.card Q : ℝ) + 3 := by
  set n := Fintype.card Q
  have hRat := regular_resetThreshold_le_harmonic_proof hCard hReg hSync
  have hReal :
      (A.resetThreshold : ℝ) ≤
        2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) * (harmonic (n / 2) : ℝ) - 3 * (n : ℝ) + 3 := by
    exact_mod_cast hRat
  have hLogLe : Real.log (((n / 2 : ℕ) : ℝ) + 1) ≤ (harmonic (n / 2) : ℝ) := by
    simpa using log_add_one_le_harmonic (n / 2)
  have hnNonneg : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
  have hMul := mul_le_mul_of_nonneg_left hLogLe hnNonneg
  linarith

/-- **Floor-free strict logarithmic upper bound** for every `n = |Q| ≥ 2`:
`(A.resetThreshold : ℝ) < 2n^2 - 2n ln(n / 2) - 3n + 3`. -/
theorem regular_resetThreshold_lt_log_half_proof {A : Automaton Q α}
    (hCard : 2 ≤ Fintype.card Q) (hReg : IsRegular A) (hSync : A.IsSynchronizing) :
    (A.resetThreshold : ℝ) <
      2 * (Fintype.card Q : ℝ) ^ 2 -
        2 * (Fintype.card Q : ℝ) * Real.log ((Fintype.card Q : ℝ) / 2) -
        3 * (Fintype.card Q : ℝ) + 3 := by
  set n := Fintype.card Q
  have hLe := regular_resetThreshold_le_log_proof hCard hReg hSync
  have hnNat : n < 2 * (n / 2) + 2 := by omega
  have hnReal : (n : ℝ) < 2 * ((n / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hnNat
  have hHalfPos : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hCard
    linarith
  have hLogLt : Real.log ((n : ℝ) / 2) < Real.log (((n / 2 : ℕ) : ℝ) + 1) :=
    Real.log_lt_log hHalfPos (by linarith)
  have hTwoNPos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hCard
    linarith
  have hMulLt := mul_lt_mul_of_pos_left hLogLt hTwoNPos
  linarith

/-- **Strict global improvement over Rystsov (1995)** (`2(n - 1)^2`, Volkov Entry D4) for every
`n = |Q| ≥ 2`. -/
theorem regular_resetThreshold_lt_rystsov_proof {A : Automaton Q α}
    (hCard : 2 ≤ Fintype.card Q) (hReg : IsRegular A) (hSync : A.IsSynchronizing) :
    A.resetThreshold < 2 * (Fintype.card Q - 1) ^ 2 := by
  set n := Fintype.card Q
  have hRat := regular_resetThreshold_le_harmonic_proof hCard hReg hSync
  have hHarmGeOne : (1 : ℚ) ≤ harmonic (n / 2) := by
    have hMono : harmonic 1 ≤ harmonic (n / 2) := harmonic_mono (by omega)
    have hH1 : harmonic 1 = 1 := by
      rw [harmonic_succ 0, harmonic_zero]
      norm_num
    rwa [hH1] at hMono
  have hnGe2Q : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hCard
  have hnNonneg : (0 : ℚ) ≤ 2 * (n : ℚ) := by linarith
  have hMul := mul_le_mul_of_nonneg_left hHarmGeOne hnNonneg
  have hRystsovCast :
      ((2 * (n - 1) ^ 2 : ℕ) : ℚ) = 2 * (n : ℚ) ^ 2 - 4 * (n : ℚ) + 2 := by
    have hSub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := Nat.cast_sub (show 1 ≤ n by omega)
    push_cast
    rw [hSub]
    ring
  have hStrictQ : (A.resetThreshold : ℚ) < ((2 * (n - 1) ^ 2 : ℕ) : ℚ) := by
    rw [hRystsovCast]
    linarith
  exact_mod_cast hStrictQ

/-- **Strict improvement over Rystsov's unsimplified bound** `1 + (n - 2)(2n - 2)` for every
`n = |Q| ≥ 3`. -/
theorem regular_resetThreshold_lt_rystsov_refined_proof {A : Automaton Q α}
    (hCard : 3 ≤ Fintype.card Q) (hReg : IsRegular A) (hSync : A.IsSynchronizing) :
    A.resetThreshold < 1 + (Fintype.card Q - 2) * (2 * Fintype.card Q - 2) := by
  have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  set n := Fintype.card Q
  by_cases hn3 : n = 3
  · have hSum :
        A.resetThreshold ≤ 1 + ∑ k ∈ Finset.Ico 2 n, (2 * n - dualRankLower n k) :=
      regular_resetThreshold_le_sum_proof hReg hSync
    rw [hn3] at hSum ⊢
    have hIco : Finset.Ico 2 3 = {2} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hIco, Finset.sum_singleton] at hSum
    dsimp [dualRankLower] at hSum
    omega
  · have hn4 : 4 ≤ n := by omega
    have hRat := regular_resetThreshold_le_harmonic_proof (by omega) hReg hSync
    have hHarmGe : (3 / 2 : ℚ) ≤ harmonic (n / 2) := by
      have hMono : harmonic 2 ≤ harmonic (n / 2) := harmonic_mono (by omega)
      have hH2 : harmonic 2 = 3 / 2 := by
        rw [harmonic_succ 1, harmonic_succ 0, harmonic_zero]
        norm_num
      rwa [hH2] at hMono
    have hnGe4Q : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn4
    have hMul := mul_le_mul_of_nonneg_left hHarmGe (show (0 : ℚ) ≤ 2 * (n : ℚ) by linarith)
    have hRefinedCast :
        ((1 + (n - 2) * (2 * n - 2) : ℕ) : ℚ) = 2 * (n : ℚ) ^ 2 - 6 * (n : ℚ) + 5 := by
      have hSub1 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - (2 : ℕ) :=
        Nat.cast_sub (show 2 ≤ n by omega)
      have hSub2 : ((2 * n - 2 : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) - (2 : ℕ) :=
        Nat.cast_sub (show 2 ≤ 2 * n by omega)
      push_cast at hSub1 hSub2 ⊢
      rw [hSub1, hSub2]
      ring
    have hStrictQ :
        (A.resetThreshold : ℚ) < ((1 + (n - 2) * (2 * n - 2) : ℕ) : ℚ) := by
      rw [hRefinedCast]
      linarith
    exact_mod_cast hStrictQ

/-- **Exact Černý bound for small regular automata** (`|Q| ≤ 3`):
every regular synchronizing automaton on `n ≤ 3` states satisfies `A.resetThreshold ≤ (n - 1)^2`. -/
theorem regular_resetThreshold_le_cerny_of_card_le_three_proof [Nonempty Q] {A : Automaton Q α}
    (hCard : Fintype.card Q ≤ 3) (hReg : IsRegular A) (hSync : A.IsSynchronizing) :
    A.resetThreshold ≤ (Fintype.card Q - 1) ^ 2 := by
  have hPos : 1 ≤ Fintype.card Q := Fintype.card_pos
  have hSum := regular_resetThreshold_le_sum_proof hReg hSync
  rcases (show Fintype.card Q = 1 ∨ Fintype.card Q = 2 ∨ Fintype.card Q = 3 by omega) with
    h1 | h2 | h3
  · have hImgLe : (A.image Finset.univ []).card ≤ 1 := by
      rw [Automaton.image_nil, Finset.card_univ, h1]
    rw [h1]
    exact (A.resetThreshold_le_of_card_image_le_one hImgLe).trans (by simp)
  · rw [h2] at hSum ⊢
    have hIco2 : Finset.Ico 2 2 = ∅ := by simp
    rw [hIco2, Finset.sum_empty] at hSum
    omega
  · rw [h3] at hSum ⊢
    have hIco3 : Finset.Ico 2 3 = {2} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hIco3, Finset.sum_singleton] at hSum
    dsimp [dualRankLower] at hSum
    omega

end MainBounds

end TruthMines.Results.RegularAutomataReset
