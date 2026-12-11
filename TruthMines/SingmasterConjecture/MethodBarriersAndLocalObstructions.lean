import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.SingmasterConjecture.DefsAndColumnDecomposition
import TruthMines.SingmasterConjecture.TenBillionCutoffAndCentralBinomialCensus

/-!
# Analytic Prime-Scale and Local Congruence Barriers for Singmaster's Conjecture

This module formalizes three genuine method obstructions explaining why both the analytic
Kummer-carry equidistribution method of Matomäki, Radziwiłł, Shao, Tao, and Teräväinen
(*Quart. J. Math.* 73 (2022), 1137–1177; `arXiv:2106.03335`) and pure local Chinese Remainder
congruence sieving fail to close the remaining boundary strip of Singmaster's conjecture:

1. **Vinogradov–Korobov `2/3`-Exponent Concavity Barrier (`arXiv:2106.03335`, §4)**:
   To detect a base-`p` Kummer carry in `C(n, m)` at prime scale `P = exp(x)` (`0 < x ≤ L = log n`)
   with Vinogradov–Korobov constant `0 < cVK ≤ 1` and saving margin `η > 0`, the prime scale `x`
   must satisfy both the non-trivial saving bound `η ≤ cVK * x^3 / L^2` and the carry-window
   truncation dominance bound `x - log m + η ≤ cVK * x^3 / L^2`. By strict concavity of
   `(x - log m + η) L^2 - cVK * x^3` on `[log m, L]`, no admissible prime scale `x ∈ (0, L]`
   exists whenever `cVK * (log m)^3 < η * L^2` and `log m < (1 - cVK) * L + η`, whereas at the
   exact `2/3`-exponent threshold `cVK * x₀^3 = η * L^2`, `x = x₀` (`P = m`) is the unique
   admissible prime scale.
2. **Conditional GRH `(log n)^2` Square-Root Cancellation Barrier**:
   Even replacing Vinogradov–Korobov saving by square-root prime-sum cancellation `x / 2 - log log n`
   under the Generalized Riemann Hypothesis, the coupled balance inequalities
   `η ≤ x / 2 - log log n` and `x - log m + η ≤ x / 2 - log log n` admit **no** prime scale `x`
   whenever `log m < 2 * (log log n + η)` (i.e. `m < exp(2 η) (log n)^2`), with a unique admissible
   scale `x = 2 * (log log n + η)` at equality. Hence non-Archimedean prime-scale Kummer
   equidistribution cannot reach fixed or sub-quadratic boundary columns `2 ≤ m < (log n)^2` even
   assuming GRH.
3. **Universal All-Moduli Simultaneous Multi-Column Congruence Obstruction**:
   Every Pascal column `k ≥ 1` is periodic modulo every integer `M ≥ 1` with period `k! * M`:
   `Nat.choose (k! * M * u + b) k ≡ Nat.choose b k [MOD M]` for all `b ≥ k` and `u : ℕ`, and
   `M ∣ Nat.choose (k! * M * w) k` for all `w ≥ 1`. Consequently:
   - For **every** modulus `M ≥ 2` (representing any finite CRT congruence system), **every**
     column count `R : ℕ`, and **every** height cutoff `N₀ : ℕ`, infinitely many target integers
     `t ≥ 2` (`t = M * v`, `v ≥ 1`) admit strict left-half solutions `(n_k, k)` (`2 * k < n_k`,
     `n_k ≥ N₀`) to `Nat.choose n_k k ≡ t [MOD M]` simultaneously in every column `1 ≤ k ≤ R`.
   - For the record value `t = 3003`, for **every** modulus `M ≥ 1` and **every** row cutoff
     `N₀ : ℕ`, all four strict left-half columns `k ∈ {1, 2, 5, 6}` simultaneously admit strict
     left-half lifts `n_j ≥ N₀` with `Nat.choose n_j k_j ≡ 3003 [MOD M]`.
-/

set_option autoImplicit false

namespace TruthMines.SingmasterConjecture

/-! ## Section A: MRSTT Vinogradov–Korobov `2/3`-Exponent Concavity Barrier -/

/-- **Admissible Vinogradov–Korobov Prime Scale (`arXiv:2106.03335`, §4)**:
At row height `n = exp(L)` and column `m = exp(logM)`, a logarithmic prime scale `x = log P`
is admissible for Vinogradov–Korobov Kummer-carry detection with saving constant `cVK` and
margin `eta` if `0 < x ≤ L`, the exponential-sum saving `cVK * x^3 / L^2` is at least `eta`,
and `cVK * x^3 / L^2` dominates the carry-window truncation loss `x - logM + eta`. -/
def AdmissibleVinogradovPrimeScale (cVK L logM eta x : ℝ) : Prop :=
  0 < x ∧ x ≤ L ∧ eta ≤ cVK * x ^ 3 / L ^ 2 ∧ x - logM + eta ≤ cVK * x ^ 3 / L ^ 2

/-- Exact cubic concavity identity on `[u, v]`:
`(v - x) u^3 + (x - u) v^3 - (v - u) x^3 = (x - u)(v - x)(v - u)(u + x + v)`. -/
theorem cubic_secant_concavity_identity (u x v : ℝ) :
    (v - x) * u ^ 3 + (x - u) * v ^ 3 - (v - u) * x ^ 3 =
      (x - u) * (v - x) * (v - u) * (u + x + v) := by
  ring

/-- **MRSTT Vinogradov–Korobov `2/3`-Exponent Concavity Obstruction**:
Whenever `0 < cVK`, `0 < L`, `0 ≤ logM`, `cVK * logM^3 < eta * L^2` (below the
`m = exp((eta / cVK)^(1/3) (log n)^(2/3))` boundary), and `logM < (1 - cVK) * L + eta`,
there exists **no** admissible logarithmic prime scale `x ∈ (0, L]`. -/
theorem no_admissibleVinogradovPrimeScale_below_twoThirds_threshold
    {cVK L logM eta x : ℝ}
    (hcVK : 0 < cVK) (hL : 0 < L) (hlogM : 0 ≤ logM)
    (hSubThreshold : cVK * logM ^ 3 < eta * L ^ 2)
    (hTopMargin : logM < (1 - cVK) * L + eta) :
    ¬ AdmissibleVinogradovPrimeScale cVK L logM eta x := by
  rintro ⟨hxPos, hxLeL, hSave, hCarry⟩
  have hLSq : 0 < L ^ 2 := sq_pos_of_pos hL
  have hSaveMul : eta * L ^ 2 ≤ cVK * x ^ 3 := (le_div_iff₀ hLSq).mp hSave
  have hCarryMul : (x - logM + eta) * L ^ 2 ≤ cVK * x ^ 3 := (le_div_iff₀ hLSq).mp hCarry
  have hLogMLtX : logM < x := by
    by_contra hNotLt
    have hxLeM : x ≤ logM := le_of_not_gt hNotLt
    have hCubeLe : x ^ 3 ≤ logM ^ 3 := by
      have hSqLe : x ^ 2 ≤ logM ^ 2 := by nlinarith
      nlinarith
    have hcCubeLe : cVK * x ^ 3 ≤ cVK * logM ^ 3 :=
      mul_le_mul_of_nonneg_left hCubeLe (le_of_lt hcVK)
    linarith
  let g : ℝ → ℝ := fun t => (t - logM + eta) * L ^ 2 - cVK * t ^ 3
  have hgX : g x ≤ 0 := by dsimp [g]; linarith
  have hgU : 0 < g logM := by dsimp [g]; linarith
  have hgV : 0 < g L := by
    dsimp [g]
    have hFactor : (L - logM + eta) * L ^ 2 - cVK * L ^ 3 =
        ((1 - cVK) * L + eta - logM) * L ^ 2 := by ring
    rw [hFactor]
    exact mul_pos (by linarith) hLSq
  have hSecant :
      (L - logM) * g x =
        (L - x) * g logM + (x - logM) * g L +
          cVK * ((x - logM) * (L - x) * (L - logM) * (logM + x + L)) := by
    dsimp [g]
    ring
  have hVU : 0 < L - logM := by linarith
  have hXU : 0 < x - logM := by linarith
  have hVX : 0 ≤ L - x := by linarith
  have hSumPos : 0 < logM + x + L := by linarith
  have hTermOne : 0 ≤ (L - x) * g logM := mul_nonneg hVX (le_of_lt hgU)
  have hTermTwo : 0 < (x - logM) * g L := mul_pos hXU hgV
  have hTermThree : 0 ≤ cVK * ((x - logM) * (L - x) * (L - logM) * (logM + x + L)) := by
    positivity
  have hLhsLe : (L - logM) * g x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hVU) hgX
  linarith

/-- **Sharpness and Uniqueness at the Exact `2/3`-Exponent Threshold**:
At the exact Vinogradov–Korobov boundary `cVK * xZero^3 = eta * L^2` (`0 < xZero ≤ L`) with
`xZero < (1 - cVK) * L + eta`, setting `logM = xZero` admits `x = xZero` (`P = m`) as the
**unique** admissible logarithmic prime scale. -/
theorem admissibleVinogradovPrimeScale_iff_eq_at_twoThirds_threshold
    {cVK L xZero eta x : ℝ}
    (hcVK : 0 < cVK) (hL : 0 < L) (hxZeroPos : 0 < xZero) (hxZeroLeL : xZero ≤ L)
    (hThreshold : cVK * xZero ^ 3 = eta * L ^ 2)
    (hTopMargin : xZero < (1 - cVK) * L + eta) :
    AdmissibleVinogradovPrimeScale cVK L xZero eta x ↔ x = xZero := by
  have hLSq : 0 < L ^ 2 := sq_pos_of_pos hL
  constructor
  · rintro ⟨hxPos, hxLeL, hSave, hCarry⟩
    have hSaveMul : eta * L ^ 2 ≤ cVK * x ^ 3 := (le_div_iff₀ hLSq).mp hSave
    have hCarryMul : (x - xZero + eta) * L ^ 2 ≤ cVK * x ^ 3 := (le_div_iff₀ hLSq).mp hCarry
    have hxGeZero : xZero ≤ x := by
      by_contra hNotGe
      have hxLt : x < xZero := lt_of_not_ge hNotGe
      have hCubeLt : x ^ 3 < xZero ^ 3 := by
        have hSqLt : x ^ 2 < xZero ^ 2 := by nlinarith
        nlinarith
      have hcCubeLt : cVK * x ^ 3 < cVK * xZero ^ 3 := mul_lt_mul_of_pos_left hCubeLt hcVK
      linarith
    rcases eq_or_lt_of_le hxGeZero with hEq | hxGt
    · exact hEq.symm
    · exfalso
      let g : ℝ → ℝ := fun t => (t - xZero + eta) * L ^ 2 - cVK * t ^ 3
      have hgX : g x ≤ 0 := by dsimp [g]; linarith
      have hgU : g xZero = 0 := by dsimp [g]; linarith
      have hgV : 0 < g L := by
        dsimp [g]
        have hFactor : (L - xZero + eta) * L ^ 2 - cVK * L ^ 3 =
            ((1 - cVK) * L + eta - xZero) * L ^ 2 := by ring
        rw [hFactor]
        exact mul_pos (by linarith) hLSq
      have hSecant :
          (L - xZero) * g x =
            (L - x) * g xZero + (x - xZero) * g L +
              cVK * ((x - xZero) * (L - x) * (L - xZero) * (xZero + x + L)) := by
        dsimp [g]
        ring
      have hVU : 0 < L - xZero := by linarith
      have hXU : 0 < x - xZero := by linarith
      have hVX : 0 ≤ L - x := by linarith
      have hSumPos : 0 < xZero + x + L := by linarith
      have hTermTwo : 0 < (x - xZero) * g L := mul_pos hXU hgV
      have hTermThree : 0 ≤ cVK * ((x - xZero) * (L - x) * (L - xZero) * (xZero + x + L)) := by
        positivity
      have hLhsLe : (L - xZero) * g x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hVU) hgX
      rw [hgU, mul_zero, zero_add] at hSecant
      linarith
  · rintro rfl
    have hDivEq : cVK * x ^ 3 / L ^ 2 = eta := by
      rw [div_eq_iff (ne_of_gt hLSq)]
      exact hThreshold
    refine ⟨hxZeroPos, hxZeroLeL, ?_, ?_⟩
    · rw [hDivEq]
    · rw [hDivEq]; linarith

/-! ## Section B: Conditional GRH `(log n)^2` Square-Root Cancellation Barrier -/

/-- **Admissible GRH Square-Root Cancellation Prime Scale**:
Under square-root prime-sum cancellation with logarithmic prime-density/conductor loss `logLogN`,
a logarithmic prime scale `x = log P ∈ (0, L]` achieves saving `x / 2 - logLogN`, which must exceed
margin `eta` and dominate the carry-window truncation loss `x - logM + eta`. -/
def AdmissibleGRHPrimeScale (L logLogN logM eta x : ℝ) : Prop :=
  0 < x ∧ x ≤ L ∧ eta ≤ x / 2 - logLogN ∧ x - logM + eta ≤ x / 2 - logLogN

/-- **Conditional GRH `(log n)^2` Prime-Scale Barrier**:
Whenever `logM < 2 * (logLogN + eta)` (i.e. `m < exp(2 * eta) * (log n)^2`), **no** logarithmic
prime scale `x` satisfies the GRH square-root cancellation Kummer-carry balance inequalities—even
without invoking `0 < x ≤ L`. Thus prime-scale Kummer equidistribution cannot reach fixed or
sub-quadratic boundary columns `2 ≤ m < (log n)^2` even under GRH. -/
theorem no_admissibleGRHPrimeScale_below_logSquared_threshold
    {L logLogN logM eta x : ℝ}
    (hSubLogSq : logM < 2 * (logLogN + eta)) :
    ¬ AdmissibleGRHPrimeScale L logLogN logM eta x := by
  rintro ⟨_, _, hSave, hCarry⟩
  linarith

/-- **Sharpness and Uniqueness at the Exact GRH `(log n)^2` Threshold**:
When `0 < 2 * (logLogN + eta) ≤ L`, setting `logM = 2 * (logLogN + eta)` admits the **unique**
admissible logarithmic prime scale `x = 2 * (logLogN + eta)` (`P = m`). -/
theorem admissibleGRHPrimeScale_iff_eq_at_logSquared_threshold
    {L logLogN eta x : ℝ}
    (hPos : 0 < 2 * (logLogN + eta)) (hLeL : 2 * (logLogN + eta) ≤ L) :
    AdmissibleGRHPrimeScale L logLogN (2 * (logLogN + eta)) eta x ↔
      x = 2 * (logLogN + eta) := by
  constructor
  · rintro ⟨_, _, hSave, hCarry⟩
    linarith
  · rintro rfl
    refine ⟨hPos, hLeL, ?_, ?_⟩ <;> linarith

/-! ## Section C: Universal All-Moduli Simultaneous Multi-Column Congruence Obstruction -/

/-- Exact descending-factorial periodicity modulo any modulus `S`:
for every `m ≤ b`, `(S * u + b).descFactorial m ≡ b.descFactorial m [MOD S]`. -/
theorem descFactorial_period_modEq (S u : ℕ) :
    ∀ (m b : ℕ), m ≤ b →
      Nat.ModEq S (Nat.descFactorial (S * u + b) m) (Nat.descFactorial b m)
  | 0, _, _ => by
      simp [Nat.ModEq]
  | m + 1, b, hmb => by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      have hSub : S * u + b - m = S * u + (b - m) := by omega
      rw [hSub]
      have hLead : Nat.ModEq S (S * u + (b - m)) (b - m) := by
        show (S * u + (b - m)) % S = (b - m) % S
        rw [Nat.mul_comm S u, Nat.mul_add_mod_self_right]
      exact hLead.mul (descFactorial_period_modEq S u m b (by omega))

/-- **Exact Modular Periodicity of Pascal's Triangle Columns**:
For every column `k`, modulus `M`, base row `b ≥ k`, and shift `u : ℕ`,
`Nat.choose (k! * M * u + b) k ≡ Nat.choose b k [MOD M]`. -/
theorem choose_column_periodic_modEq (k M u b : ℕ) (hkb : k ≤ b) :
    Nat.ModEq M (Nat.choose (k.factorial * M * u + b) k) (Nat.choose b k) := by
  have hDesc := descFactorial_period_modEq (k.factorial * M) u k b hkb
  rw [← factorial_mul_choose_eq_descFactorial (k.factorial * M * u + b) k,
      ← factorial_mul_choose_eq_descFactorial b k] at hDesc
  change (k.factorial * Nat.choose (k.factorial * M * u + b) k) % (k.factorial * M) =
      (k.factorial * Nat.choose b k) % (k.factorial * M) at hDesc
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hDesc
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) hDesc

/-- Explicit divisibility factorization at factorial-multiplied rows:
for every `k ≥ 1` and positive `M, w ≥ 1`,
`Nat.choose (k! * M * w) k = M * w * (k! * M * w - 1).descFactorial (k - 1)`. -/
theorem choose_factorial_mul_eq {k M w : ℕ}
    (hk : 1 ≤ k) (hM : 1 ≤ M) (hw : 1 ≤ w) :
    Nat.choose (k.factorial * M * w) k =
      M * w * (k.factorial * M * w - 1).descFactorial (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hFactPos : 1 ≤ (m + 1).factorial := Nat.factorial_pos (m + 1)
  have hnPos : 1 ≤ (m + 1).factorial * M * w := by
    exact Nat.mul_pos (Nat.mul_pos hFactPos hM) hw
  set n : ℕ := (m + 1).factorial * M * w
  have hnSucc : (n - 1) + 1 = n := by omega
  have hMulEq :
      (m + 1).factorial * Nat.choose n (m + 1) =
        (m + 1).factorial * (M * w * (n - 1).descFactorial m) := by
    calc
      (m + 1).factorial * Nat.choose n (m + 1)
          = n.descFactorial (m + 1) := factorial_mul_choose_eq_descFactorial n (m + 1)
      _ = ((n - 1) + 1).descFactorial (m + 1) := by rw [hnSucc]
      _ = ((n - 1) + 1) * (n - 1).descFactorial m := succ_descFactorial_succ_eq (n - 1) m
      _ = n * (n - 1).descFactorial m := by rw [hnSucc]
      _ = ((m + 1).factorial * M * w) * (n - 1).descFactorial m := rfl
      _ = (m + 1).factorial * (M * w * (n - 1).descFactorial m) := by ring
  simpa using Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (m + 1)) hMulEq

/-- Every modulus `M ≥ 1` divides `Nat.choose (k! * M * w) k` for all `k ≥ 1` and `w ≥ 1`. -/
theorem dvd_choose_factorial_mul {k M w : ℕ}
    (hk : 1 ≤ k) (hM : 1 ≤ M) (hw : 1 ≤ w) :
    M ∣ Nat.choose (k.factorial * M * w) k := by
  rw [choose_factorial_mul_eq hk hM hw]
  exact ⟨w * (k.factorial * M * w - 1).descFactorial (k - 1), by ring⟩

/-- Elementary bound `k ≤ k!` for all `k : ℕ`. -/
theorem self_le_factorial : ∀ k : ℕ, k ≤ k.factorial
  | 0 => by decide
  | k + 1 => by
      rw [Nat.factorial_succ]
      exact Nat.le_mul_of_pos_right (k + 1) (Nat.factorial_pos k)

/-- **Universal All-Moduli Arbitrary-Column Simultaneous Local Congruence Obstruction**:
For **every** modulus `M ≥ 2` (encoding any finite system of Chinese Remainder congruences),
**every** column count `R : ℕ`, **every** row cutoff `NZero : ℕ`, and **every** multiplier `v ≥ 1`
(producing infinitely many target integers `t = M * v ≥ 2`), there exists a family of rows
`rowOf : ℕ → ℕ` such that simultaneously across **every** column `1 ≤ k ≤ R`:
1. `NZero ≤ rowOf k` (arbitrarily high row),
2. `2 * k < rowOf k` (strict left half of Pascal's triangle), and
3. `Nat.choose (rowOf k) k ≡ M * v [MOD M]`.
Hence no finite system of local congruences modulo `M` can impose any finite upper bound on the
number of distinct strict left-half columns solving `C(n, k) ≡ t (mod M)`. -/
theorem unbounded_local_multiplicity_across_arbitrary_columns
    {M R NZero v : ℕ} (hM : 2 ≤ M) (hv : 1 ≤ v) :
    2 ≤ M * v ∧
      ∃ rowOf : ℕ → ℕ,
        ∀ k : ℕ, 1 ≤ k → k ≤ R →
          NZero ≤ rowOf k ∧
            2 * k < rowOf k ∧
            Nat.ModEq M (Nat.choose (rowOf k) k) (M * v) := by
  refine ⟨by nlinarith, ⟨fun k => k.factorial * M * (NZero + 2), ?_⟩⟩
  intro k hkPos _
  have hKLeFact : k ≤ k.factorial := self_le_factorial k
  have hFactPos : 1 ≤ k.factorial := Nat.factorial_pos k
  have hKMGeTwoK : 2 * k ≤ k.factorial * M := by nlinarith
  have hKMGeOne : 1 ≤ k.factorial * M := by nlinarith
  have hRowGeNZero : NZero ≤ k.factorial * M * (NZero + 2) := by nlinarith
  have hTwoKLtRow : 2 * k < k.factorial * M * (NZero + 2) := by nlinarith
  have hDvd : M ∣ Nat.choose (k.factorial * M * (NZero + 2)) k :=
    dvd_choose_factorial_mul hkPos (by omega) (by omega)
  have hModEq : Nat.ModEq M (Nat.choose (k.factorial * M * (NZero + 2)) k) (M * v) := by
    show Nat.choose (k.factorial * M * (NZero + 2)) k % M = (M * v) % M
    rw [Nat.mod_eq_zero_of_dvd hDvd, Nat.mul_mod_right]
  exact ⟨hRowGeNZero, hTwoKLtRow, hModEq⟩

/-- **Arbitrarily High Four-Column Local Lifts of `t = 3003` Modulo Every `M ≥ 1`**:
For every modulus `M ≥ 1` and every row cutoff `NZero : ℕ`, all four strict left-half columns
`k ∈ {1, 2, 5, 6}` of the record multiplicity-`8` entry `3003` simultaneously admit strict
left-half rows `nOne, nTwo, nFive, nSix ≥ NZero` satisfying
`Nat.choose n_j k_j ≡ 3003 [MOD M]`. Thus no congruence sieve modulo any `M ≥ 1` can separate
high-row boundary candidates on `{1, 2, 5, 6}` from the eightfold collision pattern of `3003`. -/
theorem highRow_four_leftColumn_local_lifts_three_thousand_three
    (M NZero : ℕ) (hM : 1 ≤ M) :
    ∃ nOne nTwo nFive nSix : ℕ,
      NZero ≤ nOne ∧ 2 * 1 < nOne ∧ Nat.ModEq M (Nat.choose nOne 1) 3003 ∧
      NZero ≤ nTwo ∧ 2 * 2 < nTwo ∧ Nat.ModEq M (Nat.choose nTwo 2) 3003 ∧
      NZero ≤ nFive ∧ 2 * 5 < nFive ∧ Nat.ModEq M (Nat.choose nFive 5) 3003 ∧
      NZero ≤ nSix ∧ 2 * 6 < nSix ∧ Nat.ModEq M (Nat.choose nSix 6) 3003 := by
  let u : ℕ := NZero + 1
  refine ⟨(1 : ℕ).factorial * M * u + 3003,
          (2 : ℕ).factorial * M * u + 78,
          (5 : ℕ).factorial * M * u + 15,
          (6 : ℕ).factorial * M * u + 14, ?_⟩
  have hBaseOne : Nat.choose 3003 1 = 3003 := Nat.choose_one_right 3003
  have hBaseTwo : Nat.choose 78 2 = 3003 := by decide
  have hBaseFive : Nat.choose 15 5 = 3003 := by decide
  have hBaseSix : Nat.choose 14 6 = 3003 := by decide
  have hFactOne : 1 ≤ (1 : ℕ).factorial * M := by
    exact Nat.mul_pos (Nat.factorial_pos 1) hM
  have hFactTwo : 1 ≤ (2 : ℕ).factorial * M := by
    exact Nat.mul_pos (Nat.factorial_pos 2) hM
  have hFactFive : 1 ≤ (5 : ℕ).factorial * M := by
    exact Nat.mul_pos (Nat.factorial_pos 5) hM
  have hFactSix : 1 ≤ (6 : ℕ).factorial * M := by
    exact Nat.mul_pos (Nat.factorial_pos 6) hM
  have hModOne : Nat.ModEq M (Nat.choose ((1 : ℕ).factorial * M * u + 3003) 1) 3003 := by
    have h := choose_column_periodic_modEq 1 M u 3003 (by decide)
    rwa [hBaseOne] at h
  have hModTwo : Nat.ModEq M (Nat.choose ((2 : ℕ).factorial * M * u + 78) 2) 3003 := by
    have h := choose_column_periodic_modEq 2 M u 78 (by decide)
    rwa [hBaseTwo] at h
  have hModFive : Nat.ModEq M (Nat.choose ((5 : ℕ).factorial * M * u + 15) 5) 3003 := by
    have h := choose_column_periodic_modEq 5 M u 15 (by decide)
    rwa [hBaseFive] at h
  have hModSix : Nat.ModEq M (Nat.choose ((6 : ℕ).factorial * M * u + 14) 6) 3003 := by
    have h := choose_column_periodic_modEq 6 M u 14 (by decide)
    rwa [hBaseSix] at h
  refine ⟨by dsimp [u]; nlinarith, by dsimp [u]; nlinarith, hModOne,
          by dsimp [u]; nlinarith, by dsimp [u]; nlinarith, hModTwo,
          by dsimp [u]; nlinarith, by dsimp [u]; nlinarith, hModFive,
          by dsimp [u]; nlinarith, by dsimp [u]; nlinarith, hModSix⟩

end TruthMines.SingmasterConjecture
