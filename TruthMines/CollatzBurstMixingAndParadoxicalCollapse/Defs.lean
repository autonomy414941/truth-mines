import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Accelerated Collatz, Syracuse Burst–Gap, and Paradoxical Trajectory Foundations

This module establishes the shared pure-kernel definitions and exact dynamical identities for:
1. The standard Collatz map `standardCollatz`, the accelerated Collatz map `accelCollatz`, and the
   compressed odd-to-odd Syracuse map `syracuseStep` with step halving valuation `syracuseHalving`,
   together with exact orbit-step and convergence equivalences.
2. The burst–gap indicator predicates (`isBurstOdd`, `isGapOdd`, `isBurstEndingStep`) underlying
   Edward Y. Chang's one-bit orbit-mixing framework (`arXiv:2603.25753v1`, March 2026).
3. Stopping-time and paradoxical-trajectory predicates (`HasFiniteStoppingTime`,
   `HasInfiniteStoppingTime`, `IsParadoxicalAccelTrajectory`) underlying Olivier Rozier and Claude
   Terracol's paradoxical Collatz framework (`arXiv:2502.00948v5`, May 2026).
4. The exact `K`-step Syracuse affine identity
   `2 ^ cumulativeHalvings n K * syracuseOrbit n K = 3 ^ K * n + syracuseAffineRemainder n K`
   and sharp two-sided remainder sandwich
   `3 ^ K - 2 ^ K ≤ syracuseAffineRemainder n K ≤ 2 ^ (cumulativeHalvings n K - K) * (3 ^ K - 2 ^ K)`.
-/

set_option autoImplicit false

namespace CollatzBurstMixingAndParadoxicalCollapse

open scoped BigOperators

/-! ## Section 1: Elementary `2`-Adic Valuation and Odd Part -/

/-- Exact `2`-adic valuation `v₂(n)` (`0` when `n = 0`), defined directly by well-founded
halving recursion. -/
def twoValuation : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      if (n + 1) % 2 = 0 then
        twoValuation ((n + 1) / 2) + 1
      else
        0

/-- Odd part `n / 2 ^ v₂(n)` of a natural number `n`. -/
def oddPart (n : ℕ) : ℕ :=
  n / 2 ^ twoValuation n

@[simp]
theorem twoValuation_zero : twoValuation 0 = 0 := by
  unfold twoValuation
  rfl

theorem twoValuation_of_odd {n : ℕ} (hOdd : n % 2 = 1) : twoValuation n = 0 := by
  cases n with
  | zero => omega
  | succ m =>
      unfold twoValuation
      have hNotEven : ¬ (m + 1) % 2 = 0 := by omega
      simp [hNotEven]

theorem twoValuation_even_pos {n : ℕ} (hPos : 0 < n) (hEven : n % 2 = 0) :
    twoValuation n = twoValuation (n / 2) + 1 := by
  cases n with
  | zero => omega
  | succ m =>
      conv_lhs => unfold twoValuation
      simp [hEven]

theorem twoValuation_two_mul {n : ℕ} (hPos : 0 < n) :
    twoValuation (2 * n) = twoValuation n + 1 := by
  rw [twoValuation_even_pos (by omega) (by omega)]
  have hDiv : (2 * n) / 2 = n := by omega
  rw [hDiv]

theorem pow_twoValuation_dvd (n : ℕ) : 2 ^ twoValuation n ∣ n := by
  induction n using Nat.strong_induction_on with
  | h m ih =>
      by_cases hm : m = 0
      · subst hm; simp
      · by_cases hEven : m % 2 = 0
        · rw [twoValuation_even_pos (Nat.pos_of_ne_zero hm) hEven, pow_succ']
          have hHalfLt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide)
          rcases ih (m / 2) hHalfLt with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hMul : m = 2 * (m / 2) := by omega
          have hMulEq : 2 * (m / 2) = 2 * (2 ^ twoValuation (m / 2) * q) := congrArg (2 * ·) hq
          linarith
        · have hOdd : m % 2 = 1 := by omega
          rw [twoValuation_of_odd hOdd, pow_zero]
          exact one_dvd m

theorem pow_twoValuation_mul_oddPart (n : ℕ) :
    2 ^ twoValuation n * oddPart n = n :=
  Nat.mul_div_cancel' (pow_twoValuation_dvd n)

theorem oddPart_mod_two {n : ℕ} (hPos : 0 < n) : oddPart n % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h m ih =>
      by_cases hEven : m % 2 = 0
      · have hHalfPos : 0 < m / 2 := by omega
        have hHalfLt : m / 2 < m := Nat.div_lt_self hPos (by decide)
        have hEqOdd : oddPart m = oddPart (m / 2) := by
          unfold oddPart
          rw [twoValuation_even_pos hPos hEven, pow_succ', Nat.div_div_eq_div_mul]
        rw [hEqOdd]
        exact ih (m / 2) hHalfLt hHalfPos
      · have hOdd : m % 2 = 1 := by omega
        unfold oddPart
        rw [twoValuation_of_odd hOdd, pow_zero, Nat.div_one]
        exact hOdd

theorem oddPart_pos {n : ℕ} (hPos : 0 < n) : 1 ≤ oddPart n := by
  have hMod := oddPart_mod_two hPos
  omega

theorem oddPart_of_odd {n : ℕ} (hOdd : n % 2 = 1) : oddPart n = n := by
  unfold oddPart
  rw [twoValuation_of_odd hOdd, pow_zero, Nat.div_one]

theorem oddPart_two_mul {n : ℕ} (hPos : 0 < n) : oddPart (2 * n) = oddPart n := by
  unfold oddPart
  rw [twoValuation_two_mul hPos, pow_succ', ← Nat.div_div_eq_div_mul]
  have hDiv : (2 * n) / 2 = n := by omega
  rw [hDiv]

/-- Uniqueness of `(twoValuation n, oddPart n)` whenever `2 ^ exp * oddFactor = n` with
`oddFactor % 2 = 1`. -/
theorem twoValuation_and_oddPart_eq {n exp oddFactor : ℕ}
    (hEq : 2 ^ exp * oddFactor = n) (hOdd : oddFactor % 2 = 1) :
    twoValuation n = exp ∧ oddPart n = oddFactor := by
  subst hEq
  have hOddPos : 0 < oddFactor := by omega
  induction exp with
  | zero =>
      simp only [pow_zero, one_mul]
      exact ⟨twoValuation_of_odd hOdd, oddPart_of_odd hOdd⟩
  | succ k ih =>
      have hProdPos : 0 < 2 ^ k * oddFactor := Nat.mul_pos (by positivity) hOddPos
      have hStep : 2 ^ (k + 1) * oddFactor = 2 * (2 ^ k * oddFactor) := by ring
      rw [hStep, twoValuation_two_mul hProdPos, oddPart_two_mul hProdPos]
      exact ⟨congrArg (· + 1) ih.1, ih.2⟩

/-! ## Section 2: Standard, Accelerated, and Syracuse Collatz Dynamics -/

/-- Standard Collatz map: `n / 2` for even `n`, `3 * n + 1` for odd `n`. -/
def standardCollatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Accelerated Collatz map `T`: `n / 2` for even `n`, `(3 * n + 1) / 2` for odd `n`. -/
def accelCollatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Syracuse halving exponent `v₂(3 n + 1)`. -/
def syracuseHalving (n : ℕ) : ℕ :=
  twoValuation (3 * n + 1)

/-- Compressed odd-to-odd Syracuse map `S(n) = (3 n + 1) / 2 ^ v₂(3 n + 1)`. -/
def syracuseStep (n : ℕ) : ℕ :=
  oddPart (3 * n + 1)

/-- `step`-fold iterate of `syracuseStep` starting from `n`. -/
def syracuseOrbit (n step : ℕ) : ℕ :=
  (syracuseStep^[step]) n

@[simp]
theorem syracuseOrbit_zero (n : ℕ) : syracuseOrbit n 0 = n := rfl

theorem syracuseOrbit_succ (n step : ℕ) :
    syracuseOrbit n (step + 1) = syracuseStep (syracuseOrbit n step) :=
  Function.iterate_succ_apply' syracuseStep step n

theorem syracuseOrbit_add (n firstSteps secondSteps : ℕ) :
    syracuseOrbit n (firstSteps + secondSteps) =
      syracuseOrbit (syracuseOrbit n firstSteps) secondSteps := by
  unfold syracuseOrbit
  rw [add_comm, Function.iterate_add_apply]

theorem pow_syracuseHalving_mul_syracuseStep (n : ℕ) :
    2 ^ syracuseHalving n * syracuseStep n = 3 * n + 1 :=
  pow_twoValuation_mul_oddPart (3 * n + 1)

theorem syracuseStep_mod_two (n : ℕ) : syracuseStep n % 2 = 1 :=
  oddPart_mod_two (by omega)

theorem syracuseStep_pos (n : ℕ) : 1 ≤ syracuseStep n :=
  oddPart_pos (by omega)

theorem syracuseOrbit_mod_two {n : ℕ} (hOdd : n % 2 = 1) (step : ℕ) :
    syracuseOrbit n step % 2 = 1 := by
  induction step with
  | zero => exact hOdd
  | succ k _ =>
      rw [syracuseOrbit_succ]
      exact syracuseStep_mod_two _

theorem syracuseOrbit_pos {n : ℕ} (hPos : 1 ≤ n) (step : ℕ) :
    1 ≤ syracuseOrbit n step := by
  cases step with
  | zero => exact hPos
  | succ k =>
      rw [syracuseOrbit_succ]
      exact syracuseStep_pos _

theorem one_le_syracuseHalving_of_odd {n : ℕ} (hOdd : n % 2 = 1) :
    1 ≤ syracuseHalving n := by
  unfold syracuseHalving
  rw [twoValuation_even_pos (by omega) (by omega)]
  omega

/-- Direct characterization of `(syracuseHalving n, syracuseStep n)` from `2 ^ exp * nextOdd = 3 * n + 1`. -/
theorem syracuseHalving_and_step_eq {n exp nextOdd : ℕ}
    (hEq : 2 ^ exp * nextOdd = 3 * n + 1) (hOdd : nextOdd % 2 = 1) :
    syracuseHalving n = exp ∧ syracuseStep n = nextOdd :=
  twoValuation_and_oddPart_eq hEq hOdd

@[simp]
theorem syracuseHalving_one : syracuseHalving 1 = 2 :=
  (syracuseHalving_and_step_eq (n := 1) (exp := 2) (nextOdd := 1) (by norm_num) (by norm_num)).1

@[simp]
theorem syracuseStep_one : syracuseStep 1 = 1 :=
  (syracuseHalving_and_step_eq (n := 1) (exp := 2) (nextOdd := 1) (by norm_num) (by norm_num)).2

/-! ## Section 3: Exact Step Bridges Between Standard, Accelerated, and Syracuse Orbits -/

theorem accelCollatz_of_even {n : ℕ} (hEven : n % 2 = 0) :
    accelCollatz n = n / 2 := by
  unfold accelCollatz
  simp [hEven]

theorem accelCollatz_of_odd {n : ℕ} (hOdd : n % 2 = 1) :
    accelCollatz n = (3 * n + 1) / 2 := by
  unfold accelCollatz
  have hNotEven : ¬ n % 2 = 0 := by omega
  simp [hNotEven]

theorem accelCollatz_pos {n : ℕ} (hPos : 1 ≤ n) : 1 ≤ accelCollatz n := by
  by_cases hEven : n % 2 = 0
  · rw [accelCollatz_of_even hEven]; omega
  · have hOdd : n % 2 = 1 := by omega
    rw [accelCollatz_of_odd hOdd]; omega

theorem accelCollatz_iterate_pos {n : ℕ} (hPos : 1 ≤ n) (steps : ℕ) :
    1 ≤ (accelCollatz^[steps]) n := by
  induction steps with
  | zero => exact hPos
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact accelCollatz_pos ih

/-- Number of odd iterates among `n, T(n), ..., T^{steps - 1}(n)`. -/
def accelOddCount (n steps : ℕ) : ℕ :=
  ((Finset.range steps).filter (fun idx => ((accelCollatz^[idx]) n) % 2 = 1)).card

@[simp]
theorem accelOddCount_zero (n : ℕ) : accelOddCount n 0 = 0 := by
  simp [accelOddCount]

theorem accelOddCount_succ (n steps : ℕ) :
    accelOddCount n (steps + 1) =
      accelOddCount n steps + (if ((accelCollatz^[steps]) n) % 2 = 1 then 1 else 0) := by
  unfold accelOddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hOdd
  · rw [Finset.card_insert_of_notMem]
    intro hMem
    have hLt := Finset.mem_range.mp (Finset.mem_filter.mp hMem).1
    omega
  · rfl

theorem accelOddCount_add (n firstSteps secondSteps : ℕ) :
    accelOddCount n (firstSteps + secondSteps) =
      accelOddCount n firstSteps +
        accelOddCount ((accelCollatz^[firstSteps]) n) secondSteps := by
  induction secondSteps with
  | zero => simp
  | succ k ih =>
      rw [← add_assoc, accelOddCount_succ, ih, accelOddCount_succ, add_assoc]
      have hIter : (accelCollatz^[firstSteps + k]) n =
          (accelCollatz^[k]) ((accelCollatz^[firstSteps]) n) := by
        rw [add_comm, Function.iterate_add_apply]
      rw [hIter]

theorem accelCollatz_pow_two_mul (exp m : ℕ) :
    (accelCollatz^[exp]) (2 ^ exp * m) = m := by
  induction exp generalizing m with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      have hStep : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
      rw [hStep, accelCollatz_of_even (by omega)]
      have hDiv : (2 * (2 ^ k * m)) / 2 = 2 ^ k * m := by omega
      rw [hDiv]
      exact ih m

theorem accelOddCount_pow_two_mul (exp m : ℕ) :
    accelOddCount (2 ^ exp * m) exp = 0 := by
  induction exp generalizing m with
  | zero => simp
  | succ k ih =>
      have hSplit : k + 1 = 1 + k := by omega
      rw [hSplit, accelOddCount_add]
      have hRewrite : 2 ^ (1 + k) * m = 2 * (2 ^ k * m) := by
        rw [pow_add, pow_one, mul_assoc]
      have hOne : accelOddCount (2 ^ (1 + k) * m) 1 = 0 := by
        rw [accelOddCount_succ, accelOddCount_zero]
        change 0 + (if (2 ^ (1 + k) * m) % 2 = 1 then 1 else 0) = 0
        have hEv : (2 ^ (1 + k) * m) % 2 = 0 := by rw [hRewrite]; omega
        simp [hEv]
      rw [hOne, zero_add]
      change accelOddCount (accelCollatz (2 ^ (1 + k) * m)) k = 0
      have hStep : accelCollatz (2 ^ (1 + k) * m) = 2 ^ k * m := by
        rw [hRewrite, accelCollatz_of_even (by omega)]
        omega
      rw [hStep]
      exact ih m

/-- One Syracuse step on odd `n` equals exactly `syracuseHalving n` accelerated Collatz steps
with odd-step count `1`. -/
theorem accelCollatz_syracuseHalving_of_odd {n : ℕ} (hOdd : n % 2 = 1) :
    (accelCollatz^[syracuseHalving n]) n = syracuseStep n ∧
      accelOddCount n (syracuseHalving n) = 1 := by
  have hGe : 1 ≤ syracuseHalving n := one_le_syracuseHalving_of_odd hOdd
  obtain ⟨rest, hRest⟩ : ∃ rest, syracuseHalving n = 1 + rest := ⟨syracuseHalving n - 1, by omega⟩
  have hMain := pow_syracuseHalving_mul_syracuseStep n
  rw [hRest, pow_add, pow_one, mul_assoc] at hMain
  have hFirst : accelCollatz n = 2 ^ rest * syracuseStep n := by
    rw [accelCollatz_of_odd hOdd, ← hMain]
    omega
  constructor
  · rw [hRest, add_comm, Function.iterate_add_apply]
    change (accelCollatz^[rest]) (accelCollatz n) = syracuseStep n
    rw [hFirst]
    exact accelCollatz_pow_two_mul rest (syracuseStep n)
  · rw [hRest, accelOddCount_add]
    have hStart : accelOddCount n 1 = 1 := by
      rw [accelOddCount_succ, accelOddCount_zero]
      simp [hOdd]
    change accelOddCount n 1 + accelOddCount (accelCollatz n) rest = 1
    rw [hStart, hFirst, accelOddCount_pow_two_mul]

/-- Cumulative halving count `V_K(n) = ∑_{t < K} v₂(3 S^t(n) + 1)` across `K` Syracuse steps. -/
def cumulativeHalvings (n steps : ℕ) : ℕ :=
  ∑ idx ∈ Finset.range steps, syracuseHalving (syracuseOrbit n idx)

@[simp]
theorem cumulativeHalvings_zero (n : ℕ) : cumulativeHalvings n 0 = 0 := by
  simp [cumulativeHalvings]

theorem cumulativeHalvings_succ (n steps : ℕ) :
    cumulativeHalvings n (steps + 1) =
      cumulativeHalvings n steps + syracuseHalving (syracuseOrbit n steps) := by
  unfold cumulativeHalvings
  rw [Finset.sum_range_succ]

theorem steps_le_cumulativeHalvings_of_odd {n : ℕ} (hOdd : n % 2 = 1) (steps : ℕ) :
    steps ≤ cumulativeHalvings n steps := by
  induction steps with
  | zero => simp
  | succ k ih =>
      rw [cumulativeHalvings_succ]
      have hOne := one_le_syracuseHalving_of_odd (syracuseOrbit_mod_two hOdd k)
      omega

/-- `K` Syracuse steps from odd `n` correspond to `cumulativeHalvings n K` accelerated Collatz
steps with exactly `K` odd iterates. -/
theorem accelCollatz_cumulativeHalvings_of_odd {n : ℕ} (hOdd : n % 2 = 1) (steps : ℕ) :
    (accelCollatz^[cumulativeHalvings n steps]) n = syracuseOrbit n steps ∧
      accelOddCount n (cumulativeHalvings n steps) = steps := by
  induction steps with
  | zero => simp
  | succ k ih =>
      rw [cumulativeHalvings_succ]
      have hOrbOdd := syracuseOrbit_mod_two hOdd k
      have hNext := accelCollatz_syracuseHalving_of_odd hOrbOdd
      constructor
      · rw [add_comm, Function.iterate_add_apply, ih.1, hNext.1, ← syracuseOrbit_succ]
      · rw [accelOddCount_add, ih.1, ih.2, hNext.2]

/-! ## Section 4: Convergence Predicates and Equivalence of Standard, Accelerated, and Syracuse -/

/-- `n` reaches `1` under standard Collatz iteration. -/
def StandardCollatzReachesOne (n : ℕ) : Prop :=
  ∃ steps : ℕ, (standardCollatz^[steps]) n = 1

/-- `n` reaches `1` under accelerated Collatz iteration `T`. -/
def AccelCollatzReachesOne (n : ℕ) : Prop :=
  ∃ steps : ℕ, (accelCollatz^[steps]) n = 1

/-- `n` reaches `1` under compressed Syracuse iteration `S`. -/
def SyracuseReachesOne (n : ℕ) : Prop :=
  ∃ steps : ℕ, syracuseOrbit n steps = 1

/-- Full classical Collatz conjecture: every positive integer reaches `1`. -/
def CollatzConjectureStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n → StandardCollatzReachesOne n

theorem standardCollatz_step_to_accel (n : ℕ) :
    (n % 2 = 0 → standardCollatz n = accelCollatz n) ∧
      (n % 2 = 1 → (standardCollatz^[2]) n = accelCollatz n) := by
  constructor
  · intro hEven
    unfold standardCollatz accelCollatz
    simp [hEven]
  · intro hOdd
    have hNotEven : ¬ n % 2 = 0 := by omega
    change standardCollatz (standardCollatz n) = accelCollatz n
    have hFirst : standardCollatz n = 3 * n + 1 := by
      unfold standardCollatz; simp [hNotEven]
    rw [hFirst, accelCollatz_of_odd hOdd]
    unfold standardCollatz
    have hNextEven : (3 * n + 1) % 2 = 0 := by omega
    simp [hNextEven]

theorem standardCollatzReachesOne_iff_accelCollatzReachesOne {n : ℕ} (hPos : 1 ≤ n) :
    StandardCollatzReachesOne n ↔ AccelCollatzReachesOne n := by
  constructor
  · rintro ⟨steps, hReach⟩
    have hAux : ∀ k m : ℕ, 1 ≤ m → (standardCollatz^[k]) m = 1 → AccelCollatzReachesOne m := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
          intro m hm hk
          by_cases hmOne : m = 1
          · exact ⟨0, hmOne⟩
          · cases k with
            | zero => exact ⟨0, hk⟩
            | succ kRem =>
                by_cases hEven : m % 2 = 0
                · rw [Function.iterate_succ_apply] at hk
                  have hEq := (standardCollatz_step_to_accel m).1 hEven
                  rw [hEq] at hk
                  rcases ih kRem (by omega) (accelCollatz m) (accelCollatz_pos hm) hk with ⟨s, hs⟩
                  exact ⟨s + 1, by rw [Function.iterate_succ_apply]; exact hs⟩
                · have hOdd : m % 2 = 1 := by omega
                  cases kRem with
                  | zero =>
                      change standardCollatz m = 1 at hk
                      unfold standardCollatz at hk
                      have hNotEv : ¬ m % 2 = 0 := by omega
                      simp [hNotEv] at hk
                      omega
                  | succ kTwo =>
                      have hTwo : (standardCollatz^[kTwo + 2]) m =
                          (standardCollatz^[kTwo]) ((standardCollatz^[2]) m) := by
                        rw [Function.iterate_add_apply]
                      rw [hTwo, (standardCollatz_step_to_accel m).2 hOdd] at hk
                      rcases ih kTwo (by omega) (accelCollatz m) (accelCollatz_pos hm) hk with ⟨s, hs⟩
                      exact ⟨s + 1, by rw [Function.iterate_succ_apply]; exact hs⟩
    exact hAux steps n hPos hReach
  · rintro ⟨steps, hReach⟩
    have hAux : ∀ s m : ℕ, (accelCollatz^[s]) m = 1 → StandardCollatzReachesOne m := by
      intro s
      induction s with
      | zero =>
          intro m hm; exact ⟨0, hm⟩
      | succ k ih =>
          intro m hm
          rw [Function.iterate_succ_apply] at hm
          rcases ih (accelCollatz m) hm with ⟨r, hr⟩
          by_cases hEven : m % 2 = 0
          · refine ⟨r + 1, ?_⟩
            rw [Function.iterate_succ_apply, (standardCollatz_step_to_accel m).1 hEven]
            exact hr
          · have hOdd : m % 2 = 1 := by omega
            refine ⟨r + 2, ?_⟩
            rw [Function.iterate_add_apply, (standardCollatz_step_to_accel m).2 hOdd]
            exact hr
    exact hAux steps n hReach

theorem accelCollatzReachesOne_iff_syracuseReachesOne_of_odd {n : ℕ} (hOdd : n % 2 = 1) :
    AccelCollatzReachesOne n ↔ SyracuseReachesOne n := by
  constructor
  · rintro ⟨steps, hReach⟩
    have hAux : ∀ k m : ℕ, m % 2 = 1 → (accelCollatz^[k]) m = 1 → SyracuseReachesOne m := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
          intro m hmOdd hk
          by_cases hmOne : m = 1
          · exact ⟨0, hmOne⟩
          · have hv := one_le_syracuseHalving_of_odd hmOdd
            by_cases hLt : k < syracuseHalving m
            · exfalso
              obtain ⟨rest, hRest⟩ : ∃ rest, syracuseHalving m = 1 + rest :=
                ⟨syracuseHalving m - 1, by omega⟩
              have hMain := pow_syracuseHalving_mul_syracuseStep m
              rw [hRest, pow_add, pow_one, mul_assoc] at hMain
              have hFirst : accelCollatz m = 2 ^ rest * syracuseStep m := by
                rw [accelCollatz_of_odd hmOdd, ← hMain]; omega
              cases k with
              | zero => exact hmOne hk
              | succ kPred =>
                  have hRemLt : kPred < rest := by omega
                  rw [Function.iterate_succ_apply, hFirst] at hk
                  have hSub : rest = kPred + (rest - kPred) := by omega
                  have hVal : (accelCollatz^[kPred]) (2 ^ rest * syracuseStep m) =
                      2 ^ (rest - kPred) * syracuseStep m := by
                    nth_rw 1 [hSub]
                    rw [pow_add, mul_assoc]
                    exact accelCollatz_pow_two_mul kPred (2 ^ (rest - kPred) * syracuseStep m)
                  rw [hVal] at hk
                  have hPosPow : 2 ≤ 2 ^ (rest - kPred) := by
                    have hGe1 : 1 ≤ rest - kPred := by omega
                    calc 2 = 2 ^ 1 := by ring
                      _ ≤ 2 ^ (rest - kPred) := Nat.pow_le_pow_right (by decide) hGe1
                  have hStepPos := syracuseStep_pos m
                  nlinarith
            · have hGe : syracuseHalving m ≤ k := by omega
              have hDecomp : k = (k - syracuseHalving m) + syracuseHalving m := by omega
              rw [hDecomp, Function.iterate_add_apply,
                (accelCollatz_syracuseHalving_of_odd hmOdd).1] at hk
              rcases ih (k - syracuseHalving m) (by omega) (syracuseStep m)
                  (syracuseStep_mod_two m) hk with ⟨s, hs⟩
              refine ⟨s + 1, ?_⟩
              unfold syracuseOrbit at hs ⊢
              rw [Function.iterate_succ_apply]
              exact hs
    exact hAux steps n hOdd hReach
  · rintro ⟨steps, hReach⟩
    refine ⟨cumulativeHalvings n steps, ?_⟩
    rw [(accelCollatz_cumulativeHalvings_of_odd hOdd steps).1]
    exact hReach

theorem collatzConjecture_iff_all_accelReachesOne :
    CollatzConjectureStatement ↔ ∀ n : ℕ, 1 ≤ n → AccelCollatzReachesOne n := by
  constructor
  · intro hCol n hn
    exact (standardCollatzReachesOne_iff_accelCollatzReachesOne hn).mp (hCol n hn)
  · intro hAcc n hn
    exact (standardCollatzReachesOne_iff_accelCollatzReachesOne hn).mpr (hAcc n hn)

theorem collatzConjecture_iff_all_odd_syracuseReachesOne :
    CollatzConjectureStatement ↔ ∀ n : ℕ, n % 2 = 1 → SyracuseReachesOne n := by
  rw [collatzConjecture_iff_all_accelReachesOne]
  constructor
  · intro hAcc n hOdd
    exact (accelCollatzReachesOne_iff_syracuseReachesOne_of_odd hOdd).mp (hAcc n (by omega))
  · intro hSyr n hn
    have hOdd : oddPart n % 2 = 1 := oddPart_mod_two hn
    rcases (accelCollatzReachesOne_iff_syracuseReachesOne_of_odd hOdd).mpr (hSyr (oddPart n) hOdd)
      with ⟨s, hs⟩
    refine ⟨s + twoValuation n, ?_⟩
    rw [Function.iterate_add_apply]
    have hIter : (accelCollatz^[twoValuation n]) n = oddPart n :=
      (congrArg (accelCollatz^[twoValuation n]) (pow_twoValuation_mul_oddPart n).symm).trans
        (accelCollatz_pow_two_mul (twoValuation n) (oddPart n))
    rw [hIter]
    exact hs

/-! ## Section 5: Burst–Gap, Stopping-Time, and Paradoxical-Trajectory Predicates -/

/-- Burst indicator `X(n) = 1[v₂(3 n + 1) ≥ 2]` on odd integers (`arXiv:2603.25753v1`, Eq. 1). -/
def isBurstOdd (n : ℕ) : Bool :=
  decide (2 ≤ syracuseHalving n)

/-- Gap indicator `1 - X(n) = 1[v₂(3 n + 1) = 1]` on odd integers. -/
def isGapOdd (n : ℕ) : Bool :=
  decide (syracuseHalving n = 1)

/-- `step` is a burst-ending time in the Syracuse orbit of `n` (`X_step = 1` and `X_{step+1} = 0`). -/
def isBurstEndingStep (n step : ℕ) : Bool :=
  isBurstOdd (syracuseOrbit n step) && isGapOdd (syracuseOrbit n (step + 1))

theorem isBurstOdd_iff_mod_four {n : ℕ} (hOdd : n % 2 = 1) :
    isBurstOdd n = true ↔ n % 4 = 1 := by
  unfold isBurstOdd syracuseHalving
  simp only [decide_eq_true_eq]
  rw [twoValuation_even_pos (by omega) (by omega)]
  constructor
  · intro hGe
    have hPos : 1 ≤ twoValuation ((3 * n + 1) / 2) := by omega
    by_contra hNot1
    have hMod3 : n % 4 = 3 := by omega
    have hNextOdd : ((3 * n + 1) / 2) % 2 = 1 := by omega
    rw [twoValuation_of_odd hNextOdd] at hPos
    omega
  · intro hMod1
    have hNextEven : ((3 * n + 1) / 2) % 2 = 0 := by omega
    rw [twoValuation_even_pos (by omega) hNextEven]
    omega

theorem isGapOdd_iff_mod_four {n : ℕ} (hOdd : n % 2 = 1) :
    isGapOdd n = true ↔ n % 4 = 3 := by
  unfold isGapOdd syracuseHalving
  simp only [decide_eq_true_eq]
  rw [twoValuation_even_pos (by omega) (by omega)]
  constructor
  · intro hEq1
    have hZero : twoValuation ((3 * n + 1) / 2) = 0 := by omega
    by_contra hNot3
    have hMod1 : n % 4 = 1 := by omega
    have hNextEven : ((3 * n + 1) / 2) % 2 = 0 := by omega
    rw [twoValuation_even_pos (by omega) hNextEven] at hZero
    omega
  · intro hMod3
    have hNextOdd : ((3 * n + 1) / 2) % 2 = 1 := by omega
    rw [twoValuation_of_odd hNextOdd]

/-- `n` admits a finite accelerated stopping time (`∃ j ≥ 1, T^j(n) < n`). -/
def HasFiniteStoppingTime (n : ℕ) : Prop :=
  ∃ steps : ℕ, 1 ≤ steps ∧ (accelCollatz^[steps]) n < n

/-- `n` has infinite accelerated stopping time (`∀ j ≥ 1, T^j(n) ≥ n`). -/
def HasInfiniteStoppingTime (n : ℕ) : Prop :=
  ∀ steps : ℕ, 1 ≤ steps → n ≤ (accelCollatz^[steps]) n

/-- Rozier–Terracol paradoxical trajectory (`arXiv:2502.00948v5`, Definition 1.1):
`start > 2`, `steps ≥ 1`, linear drift coefficient `3^q / 2^steps < 1` (`3^q < 2^steps`), yet
`T^steps(start) ≥ start`. -/
def IsParadoxicalAccelTrajectory (start steps : ℕ) : Prop :=
  2 < start ∧
    1 ≤ steps ∧
    3 ^ accelOddCount start steps < 2 ^ steps ∧
    start ≤ (accelCollatz^[steps]) start

/-! ## Section 6: Exact Syracuse Affine Remainder Identity and Two-Sided Sandwich -/

/-- Exact integer affine remainder `R_K(n)` accumulated over `K` Syracuse steps. -/
def syracuseAffineRemainder (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | steps + 1 => 3 * syracuseAffineRemainder n steps + 2 ^ cumulativeHalvings n steps

theorem syracuse_affine_identity (n steps : ℕ) :
    2 ^ cumulativeHalvings n steps * syracuseOrbit n steps =
      3 ^ steps * n + syracuseAffineRemainder n steps := by
  induction steps with
  | zero => simp [syracuseAffineRemainder]
  | succ k ih =>
      have hLhs :
          2 ^ cumulativeHalvings n (k + 1) * syracuseOrbit n (k + 1) =
            2 ^ cumulativeHalvings n k * (3 * syracuseOrbit n k + 1) := by
        calc 2 ^ cumulativeHalvings n (k + 1) * syracuseOrbit n (k + 1)
            = 2 ^ cumulativeHalvings n k *
                (2 ^ syracuseHalving (syracuseOrbit n k) * syracuseStep (syracuseOrbit n k)) := by
                  rw [cumulativeHalvings_succ, pow_add, syracuseOrbit_succ]; ring
          _ = 2 ^ cumulativeHalvings n k * (3 * syracuseOrbit n k + 1) := by
                rw [pow_syracuseHalving_mul_syracuseStep]
      rw [hLhs]
      calc 2 ^ cumulativeHalvings n k * (3 * syracuseOrbit n k + 1)
          = 3 * (2 ^ cumulativeHalvings n k * syracuseOrbit n k) +
              2 ^ cumulativeHalvings n k := by ring
        _ = 3 * (3 ^ k * n + syracuseAffineRemainder n k) +
              2 ^ cumulativeHalvings n k := by rw [ih]
        _ = 3 ^ (k + 1) * n + syracuseAffineRemainder n (k + 1) := by
              conv_rhs => unfold syracuseAffineRemainder
              ring

theorem two_pow_le_three_pow (steps : ℕ) : 2 ^ steps ≤ 3 ^ steps :=
  Nat.pow_le_pow_left (by decide) steps

/-- **Sharp Two-Sided Syracuse Remainder Sandwich**:
For every odd `n` and every `steps : ℕ`,
`3 ^ steps - 2 ^ steps ≤ syracuseAffineRemainder n steps` and
`syracuseAffineRemainder n steps ≤ 2 ^ (cumulativeHalvings n steps - steps) * (3 ^ steps - 2 ^ steps)`. -/
theorem syracuseAffineRemainder_bounds {n : ℕ} (hOdd : n % 2 = 1) (steps : ℕ) :
    3 ^ steps - 2 ^ steps ≤ syracuseAffineRemainder n steps ∧
      syracuseAffineRemainder n steps ≤
        2 ^ (cumulativeHalvings n steps - steps) * (3 ^ steps - 2 ^ steps) := by
  induction steps with
  | zero => simp [syracuseAffineRemainder]
  | succ k ih =>
      unfold syracuseAffineRemainder
      have hTwoLeThree := two_pow_le_three_pow k
      have hkLeV := steps_le_cumulativeHalvings_of_odd hOdd k
      have hPowGe : 2 ^ k ≤ 2 ^ cumulativeHalvings n k :=
        Nat.pow_le_pow_right (by decide) hkLeV
      constructor
      · have hL := ih.1
        have hSplit : 3 ^ (k + 1) - 2 ^ (k + 1) = 3 * (3 ^ k - 2 ^ k) + 2 ^ k := by
          have h1 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
          have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        omega
      · have hU := ih.2
        have hvGe1 := one_le_syracuseHalving_of_odd (syracuseOrbit_mod_two hOdd k)
        have hSubLe : cumulativeHalvings n k - k ≤
            cumulativeHalvings n (k + 1) - (k + 1) := by
          rw [cumulativeHalvings_succ]
          omega
        have hScale : 2 ^ (cumulativeHalvings n k - k) ≤
            2 ^ (cumulativeHalvings n (k + 1) - (k + 1)) :=
          Nat.pow_le_pow_right (by decide) hSubLe
        have hStep1 : 3 * syracuseAffineRemainder n k + 2 ^ cumulativeHalvings n k ≤
            3 * (2 ^ (cumulativeHalvings n (k + 1) - (k + 1)) * (3 ^ k - 2 ^ k)) +
              2 ^ (cumulativeHalvings n (k + 1) - (k + 1)) * 2 ^ k := by
          have hA : syracuseAffineRemainder n k ≤
              2 ^ (cumulativeHalvings n (k + 1) - (k + 1)) * (3 ^ k - 2 ^ k) :=
            le_trans hU (Nat.mul_le_mul_right _ hScale)
          have hB : 2 ^ cumulativeHalvings n k ≤
              2 ^ (cumulativeHalvings n (k + 1) - (k + 1)) * 2 ^ k := by
            rw [← pow_add]
            apply Nat.pow_le_pow_right (by decide)
            rw [cumulativeHalvings_succ]
            omega
          linarith
        have hStep2 :
            3 * (2 ^ (cumulativeHalvings n (k + 1) - (k + 1)) * (3 ^ k - 2 ^ k)) +
              2 ^ (cumulativeHalvings n (k + 1) - (k + 1)) * 2 ^ k =
            2 ^ (cumulativeHalvings n (k + 1) - (k + 1)) * (3 ^ (k + 1) - 2 ^ (k + 1)) := by
          have hSplit : 3 ^ (k + 1) - 2 ^ (k + 1) = 3 * (3 ^ k - 2 ^ k) + 2 ^ k := by
            have h1 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
            have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            omega
          rw [hSplit]
          ring
        linarith

end CollatzBurstMixingAndParadoxicalCollapse
