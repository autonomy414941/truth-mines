import Mathlib.Data.Set.Finite.Basic
import TruthMines.CollatzBurstMixingAndParadoxicalCollapse.OneBitMixingRefutationAndTailRepair

/-!
# Paradoxical Dyadic Collapse, Five-Way Structural Equivalence, and Sharp Thresholds

In *Paradoxical behavior in Collatz sequences* (*Discrete Mathematics* 349, 115167, 2026;
`arXiv:2502.00948v5`), Olivier Rozier and Claude Terracol defined a finite accelerated Collatz
trajectory `(start, steps)` (`start > 2`, `steps ≥ 1`, `q = accelOddCount start steps` odd steps)
to be **paradoxical** when `3^q < 2^steps` yet `T^steps(start) ≥ start`, and proved that if only
finitely many paradoxical sequences exist then the Collatz conjecture holds.

This module establishes four interconnected structural results in pure-kernel Lean 4:
1. **Multiplicative Drift-Excess Lower Bound and Sharp Universal Affine Envelope
   (`odd_firstStep_drift_excess_lower_bound`, `accelCollatz_sharp_affine_upper_bound`,
   `paradoxical_start_upper_bound`, `paradoxicalStartsAtLength_bddAbove`)**:
   - Every odd integer `n` satisfies the permanent multiplicative drift boost
     `3 ^ accelOddCount n steps * (3 * n + 1) ≤ 3 * 2 ^ steps * (accelCollatz^[steps]) n` for all
     `steps ≥ 1`.
   - Every accelerated Collatz trajectory satisfies the sharp affine upper envelope
     `2 ^ steps * (accelCollatz^[steps]) start ≤ 3 ^ q * start + 2 ^ (steps - q) * (3 ^ q - 2 ^ q)`,
     forcing every paradoxical pair `(start, steps)` to obey the explicit a priori bound
     `(2 ^ steps - 3 ^ q) * start ≤ 2 ^ (steps - q) * (3 ^ q - 2 ^ q)` (hence at most finitely many
     paradoxical starting integers exist at each fixed length `steps`).
2. **Pure-Arithmetic One-Sided Multiplicative Accumulation of `3^q / 2^E` at `1` From Below
   (`exists_arbitrarily_large_pow_three_just_below_pow_two`)**:
   Using only elementary Peano `ℕ` arithmetic (dyadic binning, finite pigeonhole, parity
   separation of `3^d` vs `2^s`, and Bernoulli's inequality), for every `marginM ≥ 1` and
   `minOddSteps : ℕ` there exist `oddSteps ≥ minOddSteps` and `totalSteps ≥ 1` with
   `3 ^ oddSteps < 2 ^ totalSteps` and `marginM * 2 ^ totalSteps ≤ (marginM + 1) * 3 ^ oddSteps`
   (i.e. `marginM / (marginM + 1) ≤ 3^oddSteps / 2^totalSteps < 1`).
3. **Rozier–Terracol Dyadic Paradoxical Cascade and Equivalent Bounded-Horizon Formulation
   (`infinite_paradoxicalTrajectories_of_infiniteStoppingTime`,
   `paradoxical_start_le_pow_three`,
   `bounded_paradoxical_horizon_iff_finite_paradoxicalTrajectories`,
   `collatzConjecture_of_bounded_paradoxical_length`,
   `collatzConjecture_of_finite_paradoxicalTrajectories`)**:
   Every integer `n ≥ 2` with `HasInfiniteStoppingTime n` generates paradoxical trajectories
   `(2 ^ dyadicExp * n, steps)` of arbitrarily large horizon `steps ≥ minSteps`. Because
   `paradoxical_start_upper_bound` implies `start ≤ 3 ^ steps` (`paradoxical_start_le_pow_three`),
   uniform boundedness of paradoxical trajectory lengths `steps` is equivalent to finiteness of
   `{p : ℕ × ℕ | IsParadoxicalAccelTrajectory p.1 p.2}`
   (`bounded_paradoxical_horizon_iff_finite_paradoxicalTrajectories`), and either equivalent
   hypothesis implies `CollatzConjectureStatement`.
4. **Five-Way Exact Structural Equivalence and Global Small-Parameter Thresholds
   (`collatzConjecture_fiveWay_equivalence`, `not_isParadoxicalAccelTrajectory_lt_eight`,
   `isParadoxicalAccelTrajectory_eight_iff`,
   `not_isParadoxicalAccelTrajectory_of_oddCount_le_four`)**:
   Unifies standard Collatz convergence, Terras stopping times, dyadic paradoxical cascades,
   Chang's repaired Syracuse valuation-reserve horizon, and floor-sustained Diophantine envelopes
   into a single five-way equivalence, and proves unconditionally across **all** lengths `steps ≥ 1`
   that no paradoxical trajectory has `≤ 4` odd steps, that `steps = 8` is the sharp minimum
   paradoxical length, and that `{7, 9, 18, 19, 25}` is the complete set of paradoxical starts at
   length `8`.
-/

set_option autoImplicit false

namespace CollatzBurstMixingAndParadoxicalCollapse

open scoped BigOperators

/-! ## Section 1: Multiplicative Drift-Excess Lower Bounds and Sharp Affine Upper Envelope -/

/-- The number of odd iterates across `steps` accelerated Collatz steps never exceeds `steps`. -/
theorem accelOddCount_le_steps (start steps : ℕ) :
    accelOddCount start steps ≤ steps := by
  unfold accelOddCount
  calc ((Finset.range steps).filter (fun idx => ((accelCollatz^[idx]) start) % 2 = 1)).card
      ≤ (Finset.range steps).card := Finset.card_filter_le _ _
    _ = steps := Finset.card_range steps

/-- Universal multiplicative lower bound:
`3 ^ accelOddCount start steps * start ≤ 2 ^ steps * (accelCollatz^[steps]) start`. -/
theorem pow_three_oddCount_mul_le_pow_two_accel (start steps : ℕ) :
    3 ^ accelOddCount start steps * start ≤ 2 ^ steps * (accelCollatz^[steps]) start := by
  induction steps with
  | zero => simp
  | succ k ih =>
      rw [accelOddCount_succ, Function.iterate_succ_apply']
      set cur : ℕ := (accelCollatz^[k]) start
      by_cases hOdd : cur % 2 = 1
      · simp only [hOdd, ↓reduceIte]
        have hStep : 2 * accelCollatz cur = 3 * cur + 1 := by
          rw [accelCollatz_of_odd hOdd]; omega
        calc 3 ^ (accelOddCount start k + 1) * start
            = 3 * (3 ^ accelOddCount start k * start) := by rw [pow_succ']; ring
          _ ≤ 3 * (2 ^ k * cur) := Nat.mul_le_mul_left 3 ih
          _ ≤ 2 ^ k * (3 * cur + 1) := by
                have hLin : 2 ^ k * (3 * cur + 1) = 3 * (2 ^ k * cur) + 2 ^ k := by ring
                rw [hLin]
                exact Nat.le_add_right (3 * (2 ^ k * cur)) (2 ^ k)
          _ = 2 ^ k * (2 * accelCollatz cur) := by rw [hStep]
          _ = 2 ^ (k + 1) * accelCollatz cur := by rw [pow_succ]; ring
      · simp only [hOdd, ↓reduceIte, add_zero]
        have hEven : cur % 2 = 0 := by omega
        have hStep : 2 * accelCollatz cur = cur := by
          rw [accelCollatz_of_even hEven]; omega
        calc 3 ^ accelOddCount start k * start
            ≤ 2 ^ k * cur := ih
          _ = 2 ^ k * (2 * accelCollatz cur) := by rw [hStep]
          _ = 2 ^ (k + 1) * accelCollatz cur := by rw [pow_succ]; ring

/-- **First-Odd-Step Multiplicative Drift-Excess Lower Bound**:
Every odd starting integer `n` enjoys the permanent strict multiplicative boost `(3 * n + 1) / (3 * n)`:
for all `steps ≥ 1`,
`3 ^ accelOddCount n steps * (3 * n + 1) ≤ 3 * 2 ^ steps * (accelCollatz^[steps]) n`. -/
theorem odd_firstStep_drift_excess_lower_bound {n steps : ℕ}
    (hOdd : n % 2 = 1) (hSteps : 1 ≤ steps) :
    3 ^ accelOddCount n steps * (3 * n + 1) ≤ 3 * 2 ^ steps * (accelCollatz^[steps]) n := by
  obtain ⟨rem, rfl⟩ : ∃ rem : ℕ, steps = 1 + rem := ⟨steps - 1, by omega⟩
  have hCountSplit : accelOddCount n (1 + rem) = 1 + accelOddCount (accelCollatz n) rem := by
    rw [accelOddCount_add]
    have hOne : accelOddCount n 1 = 1 := by
      rw [accelOddCount_succ, accelOddCount_zero]
      simp [hOdd]
    rw [hOne]
    rfl
  have hIterSplit : (accelCollatz^[1 + rem]) n = (accelCollatz^[rem]) (accelCollatz n) := by
    rw [add_comm, Function.iterate_add_apply]
    rfl
  have hFirst : 2 * accelCollatz n = 3 * n + 1 := by
    rw [accelCollatz_of_odd hOdd]; omega
  have hTail := pow_three_oddCount_mul_le_pow_two_accel (accelCollatz n) rem
  rw [hCountSplit, hIterSplit]
  calc 3 ^ (1 + accelOddCount (accelCollatz n) rem) * (3 * n + 1)
      = 3 * (3 ^ accelOddCount (accelCollatz n) rem * (2 * accelCollatz n)) := by
          rw [← hFirst, pow_add, pow_one]; ring
    _ = 6 * (3 ^ accelOddCount (accelCollatz n) rem * accelCollatz n) := by ring
    _ ≤ 6 * (2 ^ rem * (accelCollatz^[rem]) (accelCollatz n)) :=
          Nat.mul_le_mul_left 6 hTail
    _ = 3 * 2 ^ (1 + rem) * (accelCollatz^[rem]) (accelCollatz n) := by
          rw [pow_add, pow_one]; ring

/-- **Sharp Universal Accelerated-Collatz Affine Upper Envelope**:
For every `start : ℕ` and `steps : ℕ` (attained with equality whenever all even steps precede all
odd steps),
`2 ^ steps * (accelCollatz^[steps]) start ≤ 3 ^ q * start + 2 ^ (steps - q) * (3 ^ q - 2 ^ q)`
where `q = accelOddCount start steps`. -/
theorem accelCollatz_sharp_affine_upper_bound (start steps : ℕ) :
    2 ^ steps * (accelCollatz^[steps]) start ≤
      3 ^ accelOddCount start steps * start +
        2 ^ (steps - accelOddCount start steps) *
          (3 ^ accelOddCount start steps - 2 ^ accelOddCount start steps) := by
  induction steps with
  | zero => simp
  | succ k ih =>
      have hqLe : accelOddCount start k ≤ k := accelOddCount_le_steps start k
      have hTwoLeThree : 2 ^ accelOddCount start k ≤ 3 ^ accelOddCount start k :=
        two_pow_le_three_pow _
      rw [accelOddCount_succ, Function.iterate_succ_apply']
      set cur : ℕ := (accelCollatz^[k]) start
      set q : ℕ := accelOddCount start k
      by_cases hOdd : cur % 2 = 1
      · simp only [hOdd, ↓reduceIte]
        have hStep : 2 * accelCollatz cur = 3 * cur + 1 := by
          rw [accelCollatz_of_odd hOdd]; omega
        have hSubEq : k + 1 - (q + 1) = k - q := by omega
        have hPowSplit : 2 ^ k = 2 ^ (k - q) * 2 ^ q := by
          rw [← pow_add]
          congr 1
          omega
        have hThreeDiff :
            3 * (3 ^ q - 2 ^ q) + 2 ^ q = 3 ^ (q + 1) - 2 ^ (q + 1) := by
          have hA : 3 ^ (q + 1) = 3 * 3 ^ q := pow_succ' 3 q
          have hB : 2 ^ (q + 1) = 2 * 2 ^ q := pow_succ' 2 q
          omega
        rw [hSubEq]
        calc 2 ^ (k + 1) * accelCollatz cur
            = 2 ^ k * (2 * accelCollatz cur) := by rw [pow_succ]; ring
          _ = 3 * (2 ^ k * cur) + 2 ^ k := by rw [hStep]; ring
          _ ≤ 3 * (3 ^ q * start + 2 ^ (k - q) * (3 ^ q - 2 ^ q)) + 2 ^ k := by
                have hMul := Nat.mul_le_mul_left 3 ih
                omega
          _ = 3 ^ (q + 1) * start + 2 ^ (k - q) * (3 * (3 ^ q - 2 ^ q) + 2 ^ q) := by
                rw [hPowSplit]
                rw [pow_succ' 3 q]
                ring
          _ = 3 ^ (q + 1) * start + 2 ^ (k - q) * (3 ^ (q + 1) - 2 ^ (q + 1)) := by
                rw [hThreeDiff]
      · simp only [hOdd, ↓reduceIte, add_zero]
        have hEven : cur % 2 = 0 := by omega
        have hStep : 2 * accelCollatz cur = cur := by
          rw [accelCollatz_of_even hEven]; omega
        have hSubLe : k - q ≤ k + 1 - q := by omega
        have hPowMono : 2 ^ (k - q) ≤ 2 ^ (k + 1 - q) :=
          Nat.pow_le_pow_right (by decide) hSubLe
        calc 2 ^ (k + 1) * accelCollatz cur
            = 2 ^ k * (2 * accelCollatz cur) := by rw [pow_succ]; ring
          _ = 2 ^ k * cur := by rw [hStep]
          _ ≤ 3 ^ q * start + 2 ^ (k - q) * (3 ^ q - 2 ^ q) := ih
          _ ≤ 3 ^ q * start + 2 ^ (k + 1 - q) * (3 ^ q - 2 ^ q) :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ hPowMono) _

/-- **Explicit A Priori Upper Bound on Paradoxical Starting Integers**:
Every paradoxical trajectory `(start, steps)` with `q = accelOddCount start steps` satisfies
`(2 ^ steps - 3 ^ q) * start ≤ 2 ^ (steps - q) * (3 ^ q - 2 ^ q)`. -/
theorem paradoxical_start_upper_bound {start steps : ℕ}
    (hPar : IsParadoxicalAccelTrajectory start steps) :
    (2 ^ steps - 3 ^ accelOddCount start steps) * start ≤
      2 ^ (steps - accelOddCount start steps) *
        (3 ^ accelOddCount start steps - 2 ^ accelOddCount start steps) := by
  rcases hPar with ⟨_, _, hDriftLt, hReturn⟩
  have hEnv := accelCollatz_sharp_affine_upper_bound start steps
  have hLhs : 2 ^ steps * start ≤ 2 ^ steps * (accelCollatz^[steps]) start :=
    Nat.mul_le_mul_left _ hReturn
  have hComb : 2 ^ steps * start ≤
      3 ^ accelOddCount start steps * start +
        2 ^ (steps - accelOddCount start steps) *
          (3 ^ accelOddCount start steps - 2 ^ accelOddCount start steps) :=
    le_trans hLhs hEnv
  have hSubMul :
      (2 ^ steps - 3 ^ accelOddCount start steps) * start =
        2 ^ steps * start - 3 ^ accelOddCount start steps * start :=
    Nat.sub_mul _ _ _
  omega

/-- At every fixed horizon `steps`, all paradoxical starting integers obey
`start ≤ 2 ^ steps * 3 ^ steps`. -/
theorem paradoxicalStartsAtLength_bddAbove (steps : ℕ) :
    ∀ start : ℕ, IsParadoxicalAccelTrajectory start steps →
      start ≤ 2 ^ steps * 3 ^ steps := by
  intro start hPar
  have hBound := paradoxical_start_upper_bound hPar
  have hDriftLt := hPar.2.2.1
  have hGapPos : 1 ≤ 2 ^ steps - 3 ^ accelOddCount start steps := by omega
  have hqLe : accelOddCount start steps ≤ steps := accelOddCount_le_steps start steps
  have hPow2 : 2 ^ (steps - accelOddCount start steps) ≤ 2 ^ steps :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hPow3 : 3 ^ accelOddCount start steps - 2 ^ accelOddCount start steps ≤ 3 ^ steps :=
    le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) hqLe)
  calc start = 1 * start := (one_mul start).symm
    _ ≤ (2 ^ steps - 3 ^ accelOddCount start steps) * start :=
          Nat.mul_le_mul_right start hGapPos
    _ ≤ 2 ^ (steps - accelOddCount start steps) *
          (3 ^ accelOddCount start steps - 2 ^ accelOddCount start steps) := hBound
    _ ≤ 2 ^ steps * 3 ^ steps := Nat.mul_le_mul hPow2 hPow3

/-- Sharp exponential start ceiling: every paradoxical pair `(start, steps)` obeys
`start ≤ 3 ^ steps`, since `2 ^ steps - 3 ^ q ≥ 1` and
`2 ^ (steps - q) * (3 ^ q - 2 ^ q) ≤ 3 ^ (steps - q) * 3 ^ q = 3 ^ steps`. -/
theorem paradoxical_start_le_pow_three {start steps : ℕ}
    (hPar : IsParadoxicalAccelTrajectory start steps) :
    start ≤ 3 ^ steps := by
  have hBound := paradoxical_start_upper_bound hPar
  have hDriftLt := hPar.2.2.1
  have hGapPos : 1 ≤ 2 ^ steps - 3 ^ accelOddCount start steps := by omega
  have hqLe : accelOddCount start steps ≤ steps := accelOddCount_le_steps start steps
  have hPowTwoThree :
      2 ^ (steps - accelOddCount start steps) ≤ 3 ^ (steps - accelOddCount start steps) :=
    Nat.pow_le_pow_left (by decide) _
  have hSubLe :
      3 ^ accelOddCount start steps - 2 ^ accelOddCount start steps ≤
        3 ^ accelOddCount start steps := Nat.sub_le _ _
  calc start = 1 * start := (one_mul start).symm
    _ ≤ (2 ^ steps - 3 ^ accelOddCount start steps) * start :=
          Nat.mul_le_mul_right start hGapPos
    _ ≤ 2 ^ (steps - accelOddCount start steps) *
          (3 ^ accelOddCount start steps - 2 ^ accelOddCount start steps) := hBound
    _ ≤ 3 ^ (steps - accelOddCount start steps) * 3 ^ accelOddCount start steps :=
          Nat.mul_le_mul hPowTwoThree hSubLe
    _ = 3 ^ (steps - accelOddCount start steps + accelOddCount start steps) :=
          (pow_add 3 _ _).symm
    _ = 3 ^ steps := by rw [Nat.sub_add_cancel hqLe]

/-! ## Section 2: Pure-Arithmetic One-Sided Accumulation of `3^q / 2^E` at `1` From Below -/

private lemma exists_dyadicExp :
    ∀ x : ℕ, 1 ≤ x → ∃ e : ℕ, 2 ^ e ≤ x ∧ x < 2 ^ (e + 1) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h m ih =>
      intro hm
      by_cases hmOne : m = 1
      · subst hmOne
        exact ⟨0, by decide, by decide⟩
      · have hHalfPos : 1 ≤ m / 2 := by omega
        have hHalfLt : m / 2 < m := by omega
        rcases ih (m / 2) hHalfLt hHalfPos with ⟨e, heLow, heHigh⟩
        refine ⟨e + 1, ?_, ?_⟩
        · rw [pow_succ']; omega
        · rw [pow_succ' 2 (e + 1), pow_succ' 2 e]
          rw [pow_succ' 2 e] at heHigh
          omega

private lemma pigeonhole_fin_range :
    ∀ (numBins : ℕ) (binFn : ℕ → ℕ),
      (∀ idx ≤ numBins, binFn idx < numBins) →
      ∃ a b : ℕ, a < b ∧ b ≤ numBins ∧ binFn a = binFn b := by
  intro numBins
  induction numBins with
  | zero =>
      intro binFn hLt
      have h0 := hLt 0 (le_refl 0)
      omega
  | succ m ih =>
      intro binFn hLt
      by_cases hHitLast : ∃ a ≤ m, binFn a = binFn (m + 1)
      · rcases hHitLast with ⟨a, haLe, haEq⟩
        exact ⟨a, m + 1, by omega, le_refl _, haEq⟩
      · simp only [not_exists, not_and] at hHitLast
        let compressedFn : ℕ → ℕ := fun idx =>
          if binFn idx < binFn (m + 1) then binFn idx else binFn idx - 1
        have hCompLt : ∀ idx ≤ m, compressedFn idx < m := by
          intro idx hIdxLe
          have hA := hLt idx (by omega)
          have hB := hLt (m + 1) (le_refl _)
          have hNe := hHitLast idx hIdxLe
          dsimp [compressedFn]
          split_ifs <;> omega
        rcases ih compressedFn hCompLt with ⟨a, b, habLt, hbLe, hCompEq⟩
        refine ⟨a, b, habLt, by omega, ?_⟩
        have hNeA := hHitLast a (by omega)
        have hNeB := hHitLast b hbLe
        dsimp [compressedFn] at hCompEq
        split_ifs at hCompEq <;> omega

private lemma bernoulli_pow_succ_lower (base : ℕ) (_hBase : 1 ≤ base) :
    ∀ exp : ℕ, 1 ≤ exp → base ^ (exp - 1) * (base + exp) ≤ (base + 1) ^ exp := by
  intro exp hExp
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, exp = k + 1 := ⟨exp - 1, by omega⟩
  induction k with
  | zero => simp
  | succ r ih =>
      have hPrev := ih (by omega)
      simp only [Nat.add_sub_cancel] at hPrev ⊢
      calc base ^ (r + 1) * (base + (r + 1 + 1))
          = base ^ r * (base * base + base * (r + 2)) := by
              rw [pow_succ']; ring
        _ ≤ base ^ r * ((base + (r + 1)) * (base + 1)) := by
              apply Nat.mul_le_mul_left
              nlinarith
        _ = (base ^ r * (base + (r + 1))) * (base + 1) := by ring
        _ ≤ (base + 1) ^ (r + 1) * (base + 1) :=
              Nat.mul_le_mul_right _ hPrev
        _ = (base + 1) ^ (r + 1 + 1) := (pow_succ (base + 1) (r + 1)).symm

private lemma pow_three_odd (exp : ℕ) : 3 ^ exp % 2 = 1 := by
  induction exp with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', Nat.mul_mod, ih]

/-- **Pure-Arithmetic One-Sided Multiplicative Accumulation of `3^oddSteps / 2^totalSteps` at `1`
From Below**:
For every `marginM ≥ 1` and `minOddSteps : ℕ`, there exist `oddSteps ≥ minOddSteps` (`oddSteps ≥ 1`)
and `totalSteps ≥ 1` such that `3 ^ oddSteps < 2 ^ totalSteps` and
`marginM * 2 ^ totalSteps ≤ (marginM + 1) * 3 ^ oddSteps`. -/
theorem exists_arbitrarily_large_pow_three_just_below_pow_two
    (marginM minOddSteps : ℕ) (hMargin : 1 ≤ marginM) :
    ∃ oddSteps totalSteps : ℕ,
      minOddSteps ≤ oddSteps ∧
      1 ≤ oddSteps ∧
      1 ≤ totalSteps ∧
      3 ^ oddSteps < 2 ^ totalSteps ∧
      marginM * 2 ^ totalSteps ≤ (marginM + 1) * 3 ^ oddSteps := by
  let stepS : ℕ := max 1 minOddSteps
  have hStepPos : 1 ≤ stepS := le_max_left _ _
  have hStepMin : minOddSteps ≤ stepS := le_max_right _ _
  let numBins : ℕ := 2 * marginM + 2
  have hBinsGe : 4 ≤ numBins := by dsimp [numBins]; omega
  have hSamplePos : ∀ idx : ℕ, 1 ≤ 3 ^ (stepS * idx) :=
    fun idx => Nat.one_le_pow _ _ (by decide)
  let dyadE : ℕ → ℕ := fun idx => Classical.choose (exists_dyadicExp (3 ^ (stepS * idx)) (hSamplePos idx))
  have hDyadSpec : ∀ idx : ℕ,
      2 ^ dyadE idx ≤ 3 ^ (stepS * idx) ∧ 3 ^ (stepS * idx) < 2 ^ (dyadE idx + 1) :=
    fun idx => Classical.choose_spec (exists_dyadicExp (3 ^ (stepS * idx)) (hSamplePos idx))
  let binFn : ℕ → ℕ := fun idx =>
    (numBins * (3 ^ (stepS * idx) - 2 ^ dyadE idx)) / 2 ^ dyadE idx
  have hBinBounds : ∀ idx : ℕ,
      binFn idx < numBins ∧
      (numBins + binFn idx) * 2 ^ dyadE idx ≤ numBins * 3 ^ (stepS * idx) ∧
      numBins * 3 ^ (stepS * idx) < (numBins + binFn idx + 1) * 2 ^ dyadE idx := by
    intro idx
    have hLow := (hDyadSpec idx).1
    have hHigh := (hDyadSpec idx).2
    have hTwoNext : 2 ^ (dyadE idx + 1) = 2 * 2 ^ dyadE idx := pow_succ' 2 (dyadE idx)
    have hPowPos : 0 < 2 ^ dyadE idx := by positivity
    set rem : ℕ := 3 ^ (stepS * idx) - 2 ^ dyadE idx
    have hRemLt : rem < 2 ^ dyadE idx := by omega
    have hBinLt : binFn idx < numBins := by
      dsimp [binFn]
      rw [Nat.div_lt_iff_lt_mul hPowPos]
      nlinarith
    have hQuotLow : binFn idx * 2 ^ dyadE idx ≤ numBins * rem :=
      Nat.div_mul_le_self (numBins * rem) (2 ^ dyadE idx)
    have hQuotHigh : numBins * rem < (binFn idx + 1) * 2 ^ dyadE idx :=
      (Nat.div_lt_iff_lt_mul hPowPos).mp (Nat.lt_succ_self (binFn idx))
    refine ⟨hBinLt, ?_, ?_⟩
    · have hExpand : numBins * 3 ^ (stepS * idx) = numBins * rem + numBins * 2 ^ dyadE idx := by
        dsimp [rem]
        have hSub : 3 ^ (stepS * idx) - 2 ^ dyadE idx + 2 ^ dyadE idx = 3 ^ (stepS * idx) :=
          Nat.sub_add_cancel hLow
        nlinarith
      nlinarith
    · have hExpand : numBins * 3 ^ (stepS * idx) = numBins * rem + numBins * 2 ^ dyadE idx := by
        dsimp [rem]
        have hSub : 3 ^ (stepS * idx) - 2 ^ dyadE idx + 2 ^ dyadE idx = 3 ^ (stepS * idx) :=
          Nat.sub_add_cancel hLow
        nlinarith
      nlinarith
  rcases pigeonhole_fin_range numBins binFn (fun idx _ => (hBinBounds idx).1) with
    ⟨a, b, habLt, _, hBinEq⟩
  let dExp : ℕ := stepS * (b - a)
  have hdGeStep : stepS ≤ dExp := by
    dsimp [dExp]
    have hDiffPos : 1 ≤ b - a := by omega
    nlinarith
  have hdPos : 1 ≤ dExp := le_trans hStepPos hdGeStep
  have hPowSplit3 : 3 ^ (stepS * b) = 3 ^ (stepS * a) * 3 ^ dExp := by
    dsimp [dExp]
    rw [← pow_add]
    congr 1
    have hSub : stepS * a + stepS * (b - a) = stepS * b := by
      have hLin : a + (b - a) = b := by omega
      nlinarith
    exact hSub.symm
  have hEaLtEb : dyadE a + 1 ≤ dyadE b := by
    have hThreeGe : 3 ≤ 3 ^ dExp := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ dExp := Nat.pow_le_pow_right (by decide) hdPos
    have hLowA := (hDyadSpec a).1
    have hHighB := (hDyadSpec b).2
    have hXbGt : 2 ^ (dyadE a + 1) < 3 ^ (stepS * b) := by
      rw [hPowSplit3, pow_succ' 2 (dyadE a)]
      have hEaPos : 1 ≤ 2 ^ dyadE a := Nat.one_le_pow _ _ (by decide)
      calc 2 * 2 ^ dyadE a < 3 * 2 ^ dyadE a := by omega
        _ ≤ 3 ^ dExp * 3 ^ (stepS * a) := Nat.mul_le_mul hThreeGe hLowA
        _ = 3 ^ (stepS * a) * 3 ^ dExp := mul_comm _ _
    have hPowLt : 2 ^ (dyadE a + 1) < 2 ^ (dyadE b + 1) := lt_trans hXbGt hHighB
    by_contra hNotLe
    have hLe : dyadE b + 1 ≤ dyadE a + 1 := by omega
    have hMono := Nat.pow_le_pow_right (by decide : 0 < 2) hLe
    omega
  let sExp : ℕ := dyadE b - dyadE a
  have hsPos : 1 ≤ sExp := by dsimp [sExp]; omega
  have hPowSplit2 : 2 ^ dyadE b = 2 ^ dyadE a * 2 ^ sExp := by
    dsimp [sExp]
    rw [← pow_add]
    congr 1
    omega
  set binK : ℕ := binFn a
  have hALow : (numBins + binK) * 2 ^ dyadE a ≤ numBins * 3 ^ (stepS * a) :=
    (hBinBounds a).2.1
  have hAHigh : numBins * 3 ^ (stepS * a) < (numBins + binK + 1) * 2 ^ dyadE a :=
    (hBinBounds a).2.2
  have hBLow : (numBins + binK) * 2 ^ dyadE b ≤ numBins * 3 ^ (stepS * b) := by
    have h := (hBinBounds b).2.1
    rwa [← hBinEq] at h
  have hBHigh : numBins * 3 ^ (stepS * b) < (numBins + binK + 1) * 2 ^ dyadE b := by
    have h := (hBinBounds b).2.2
    rwa [← hBinEq] at h
  have hPowEaPos : 0 < 2 ^ dyadE a := by positivity
  -- Cross-multiplied ratio bounds between `3 ^ dExp` and `2 ^ sExp`:
  have hRatioUpper : (numBins + binK) * 3 ^ dExp < (numBins + binK + 1) * 2 ^ sExp := by
    have hScaled :
        2 ^ dyadE a * ((numBins + binK) * 3 ^ dExp) <
          2 ^ dyadE a * ((numBins + binK + 1) * 2 ^ sExp) := by
      calc 2 ^ dyadE a * ((numBins + binK) * 3 ^ dExp)
          = ((numBins + binK) * 2 ^ dyadE a) * 3 ^ dExp := by ring
        _ ≤ (numBins * 3 ^ (stepS * a)) * 3 ^ dExp := Nat.mul_le_mul_right _ hALow
        _ = numBins * 3 ^ (stepS * b) := by rw [hPowSplit3]; ring
        _ < (numBins + binK + 1) * 2 ^ dyadE b := hBHigh
        _ = 2 ^ dyadE a * ((numBins + binK + 1) * 2 ^ sExp) := by rw [hPowSplit2]; ring
    exact (Nat.mul_lt_mul_left hPowEaPos).mp hScaled
  have hRatioLower : (numBins + binK) * 2 ^ sExp < (numBins + binK + 1) * 3 ^ dExp := by
    have hScaled :
        2 ^ dyadE a * ((numBins + binK) * 2 ^ sExp) <
          2 ^ dyadE a * ((numBins + binK + 1) * 3 ^ dExp) := by
      calc 2 ^ dyadE a * ((numBins + binK) * 2 ^ sExp)
          = (numBins + binK) * 2 ^ dyadE b := by rw [hPowSplit2]; ring
        _ ≤ numBins * 3 ^ (stepS * b) := hBLow
        _ = (numBins * 3 ^ (stepS * a)) * 3 ^ dExp := by rw [hPowSplit3]; ring
        _ < ((numBins + binK + 1) * 2 ^ dyadE a) * 3 ^ dExp :=
              Nat.mul_lt_mul_of_pos_right hAHigh (by positivity)
        _ = 2 ^ dyadE a * ((numBins + binK + 1) * 3 ^ dExp) := by ring
    exact (Nat.mul_lt_mul_left hPowEaPos).mp hScaled
  have hMarginCross : marginM * (numBins + binK + 1) ≤ (marginM + 1) * (numBins + binK) := by
    have hGe : marginM ≤ numBins + binK := by dsimp [numBins]; omega
    nlinarith
  have hNeParity : 3 ^ dExp ≠ 2 ^ sExp := by
    intro hEq
    have hOdd3 := pow_three_odd dExp
    have hEven2 : 2 ^ sExp % 2 = 0 := by
      obtain ⟨r, hr⟩ : ∃ r, sExp = r + 1 := ⟨sExp - 1, by omega⟩
      rw [hr, pow_succ']; omega
    rw [hEq] at hOdd3
    omega
  by_cases hCaseLt : 3 ^ dExp < 2 ^ sExp
  · -- Case A: `3 ^ dExp < 2 ^ sExp` already lands directly in `[M/(M+1), 1)`.
    refine ⟨dExp, sExp, le_trans hStepMin hdGeStep, hdPos, hsPos, hCaseLt, ?_⟩
    have hDenPos : 0 < numBins + binK + 1 := by omega
    have hScaled :
        (numBins + binK + 1) * (marginM * 2 ^ sExp) ≤
          (numBins + binK + 1) * ((marginM + 1) * 3 ^ dExp) := by
      calc (numBins + binK + 1) * (marginM * 2 ^ sExp)
          = (marginM * (numBins + binK + 1)) * 2 ^ sExp := by ring
        _ ≤ ((marginM + 1) * (numBins + binK)) * 2 ^ sExp :=
              Nat.mul_le_mul_right _ hMarginCross
        _ = (marginM + 1) * ((numBins + binK) * 2 ^ sExp) := by ring
        _ ≤ (marginM + 1) * ((numBins + binK + 1) * 3 ^ dExp) :=
              Nat.mul_le_mul_left _ (le_of_lt hRatioLower)
        _ = (numBins + binK + 1) * ((marginM + 1) * 3 ^ dExp) := by ring
    exact Nat.le_of_mul_le_mul_left hScaled hDenPos
  · -- Case B: `2 ^ sExp < 3 ^ dExp`. Step powers `(3^dExp / 2^sExp)^r` up to the last `r ≥ 1`
    -- before crossing `2`.
    have hCaseGt : 2 ^ sExp < 3 ^ dExp := by omega
    have hAtOne : (3 ^ dExp) ^ 1 < 2 * (2 ^ sExp) ^ 1 := by
      simp only [pow_one]
      have hTwoNK : numBins + binK + 1 < 2 * (numBins + binK) := by
        dsimp [numBins] at *; omega
      have hScaled :
          (numBins + binK) * 3 ^ dExp < (numBins + binK) * (2 * 2 ^ sExp) := by
        calc (numBins + binK) * 3 ^ dExp
            < (numBins + binK + 1) * 2 ^ sExp := hRatioUpper
          _ < (2 * (numBins + binK)) * 2 ^ sExp :=
                Nat.mul_lt_mul_of_pos_right hTwoNK (by positivity)
          _ = (numBins + binK) * (2 * 2 ^ sExp) := by ring
      exact (Nat.mul_lt_mul_left (by omega : 0 < numBins + binK)).mp hScaled
    have hExceeds : ∃ r : ℕ, 1 ≤ r ∧ 2 * (2 ^ sExp) ^ r ≤ (3 ^ dExp) ^ r := by
      have hBasePos : 1 ≤ 2 ^ sExp := Nat.one_le_pow _ _ (by decide)
      have hrTopPos : 1 ≤ 2 ^ sExp + 1 := Nat.le_add_left 1 (2 ^ sExp)
      refine ⟨2 ^ sExp + 1, hrTopPos, ?_⟩
      have hBern := bernoulli_pow_succ_lower (2 ^ sExp) hBasePos (2 ^ sExp + 1) hrTopPos
      have hSubCancel : 2 ^ sExp + 1 - 1 = 2 ^ sExp := Nat.add_sub_cancel (2 ^ sExp) 1
      rw [hSubCancel] at hBern
      have hPowMono : (2 ^ sExp + 1) ^ (2 ^ sExp + 1) ≤ (3 ^ dExp) ^ (2 ^ sExp + 1) :=
        Nat.pow_le_pow_left (Nat.succ_le_of_lt hCaseGt) (2 ^ sExp + 1)
      have hTwoMul :
          2 * (2 ^ sExp) ^ (2 ^ sExp + 1) ≤
            (2 ^ sExp) ^ (2 ^ sExp) * (2 ^ sExp + (2 ^ sExp + 1)) := by
        calc 2 * (2 ^ sExp) ^ (2 ^ sExp + 1)
            = (2 ^ sExp) ^ (2 ^ sExp) * (2 * 2 ^ sExp) := by
                rw [pow_succ (2 ^ sExp) (2 ^ sExp)]; ring
          _ ≤ (2 ^ sExp) ^ (2 ^ sExp) * (2 ^ sExp + (2 ^ sExp + 1)) :=
                Nat.mul_le_mul_left _ (by have h := hBasePos; omega)
      exact le_trans hTwoMul (le_trans hBern hPowMono)
    -- Find the smallest `m ≥ 1` with `2 * (2^sExp)^m ≤ (3^dExp)^m`; since `m = 1` fails, `m = r + 1` with `r ≥ 1`.
    classical
    let firstCross : ℕ := Nat.find hExceeds
    have hCrossSpec := Nat.find_spec hExceeds
    have hCrossGtOne : 2 ≤ firstCross := by
      by_contra hLe1
      have hGe1 : 1 ≤ firstCross := hCrossSpec.1
      have hEq1 : firstCross = 1 := by omega
      have h1 : 2 * (2 ^ sExp) ^ firstCross ≤ (3 ^ dExp) ^ firstCross := hCrossSpec.2
      rw [hEq1] at h1
      exact absurd h1 (not_le_of_gt hAtOne)
    let multR : ℕ := firstCross - 1
    have hMultPos : 1 ≤ multR := by dsimp [multR]; omega
    have hSuccEq : multR + 1 = firstCross := by dsimp [multR]; omega
    have hBelowAtR : (3 ^ dExp) ^ multR < 2 * (2 ^ sExp) ^ multR := by
      by_contra hNotLt
      have hGe : 2 * (2 ^ sExp) ^ multR ≤ (3 ^ dExp) ^ multR := by omega
      have hMin := Nat.find_min hExceeds (m := multR) (by omega)
      exact hMin ⟨hMultPos, hGe⟩
    have hAboveAtSucc : 2 * (2 ^ sExp) ^ (multR + 1) ≤ (3 ^ dExp) ^ (multR + 1) := by
      rw [hSuccEq]; exact hCrossSpec.2
    refine ⟨dExp * multR, sExp * multR + 1, ?_, ?_, by omega, ?_, ?_⟩
    · calc minOddSteps ≤ stepS := hStepMin
        _ ≤ dExp := hdGeStep
        _ = dExp * 1 := (mul_one dExp).symm
        _ ≤ dExp * multR := Nat.mul_le_mul_left dExp hMultPos
    · exact Nat.mul_pos hdPos hMultPos
    · -- `3 ^ (dExp * multR) < 2 ^ (sExp * multR + 1)`
      rw [pow_mul 3 dExp multR, pow_succ' 2 (sExp * multR), pow_mul 2 sExp multR]
      exact hBelowAtR
    · -- `marginM * 2 ^ (sExp * multR + 1) ≤ (marginM + 1) * 3 ^ (dExp * multR)`
      have hCrossRatio :
          (numBins + binK) * 2 ^ (sExp * multR + 1) ≤
            (numBins + binK + 1) * 3 ^ (dExp * multR) := by
        have hPowS : 0 < 2 ^ sExp := by positivity
        have hScaledS :
            2 ^ sExp * ((numBins + binK) * 2 ^ (sExp * multR + 1)) ≤
              2 ^ sExp * ((numBins + binK + 1) * 3 ^ (dExp * multR)) := by
          calc 2 ^ sExp * ((numBins + binK) * 2 ^ (sExp * multR + 1))
              = (numBins + binK) * (2 * (2 ^ sExp) ^ (multR + 1)) := by
                  rw [pow_succ' 2 (sExp * multR), pow_mul 2 sExp multR, pow_succ (2 ^ sExp) multR]
                  ring
            _ ≤ (numBins + binK) * (3 ^ dExp) ^ (multR + 1) :=
                  Nat.mul_le_mul_left _ hAboveAtSucc
            _ = (3 ^ dExp) ^ multR * ((numBins + binK) * 3 ^ dExp) := by
                  rw [pow_succ (3 ^ dExp) multR]; ring
            _ ≤ (3 ^ dExp) ^ multR * ((numBins + binK + 1) * 2 ^ sExp) :=
                  Nat.mul_le_mul_left _ (le_of_lt hRatioUpper)
            _ = 2 ^ sExp * ((numBins + binK + 1) * 3 ^ (dExp * multR)) := by
                  rw [pow_mul 3 dExp multR]; ring
        exact Nat.le_of_mul_le_mul_left hScaledS hPowS
      have hDenPos : 0 < numBins + binK + 1 := by omega
      have hScaled :
          (numBins + binK + 1) * (marginM * 2 ^ (sExp * multR + 1)) ≤
            (numBins + binK + 1) * ((marginM + 1) * 3 ^ (dExp * multR)) := by
        calc (numBins + binK + 1) * (marginM * 2 ^ (sExp * multR + 1))
            = (marginM * (numBins + binK + 1)) * 2 ^ (sExp * multR + 1) := by ring
          _ ≤ ((marginM + 1) * (numBins + binK)) * 2 ^ (sExp * multR + 1) :=
                Nat.mul_le_mul_right _ hMarginCross
          _ = (marginM + 1) * ((numBins + binK) * 2 ^ (sExp * multR + 1)) := by ring
          _ ≤ (marginM + 1) * ((numBins + binK + 1) * 3 ^ (dExp * multR)) :=
                Nat.mul_le_mul_left _ hCrossRatio
          _ = (numBins + binK + 1) * ((marginM + 1) * 3 ^ (dExp * multR)) := by ring
      exact Nat.le_of_mul_le_mul_left hScaled hDenPos

/-! ## Section 3: Rozier–Terracol Dyadic Paradoxical Cascade and Bounded-Horizon Collapse -/

/-- Every integer `n ≥ 2` with infinite accelerated stopping time is odd and strictly greater
than `2`. -/
theorem odd_and_gt_two_of_infiniteStoppingTime {n : ℕ}
    (hn : 2 ≤ n) (hInf : HasInfiniteStoppingTime n) :
    2 < n ∧ n % 2 = 1 := by
  have hStep1 : n ≤ accelCollatz n := hInf 1 (le_refl 1)
  by_cases hEven : n % 2 = 0
  · rw [accelCollatz_of_even hEven] at hStep1
    omega
  · exact ⟨by omega, by omega⟩

/-- Every positive integer `n ≥ 1` attains every prescribed odd-step count `targetOdd : ℕ` at some
accelerated horizon `steps : ℕ`. -/
theorem exists_accelStep_with_exact_oddCount {n : ℕ} (hPos : 1 ≤ n) :
    ∀ targetOdd : ℕ, ∃ steps : ℕ, accelOddCount n steps = targetOdd := by
  intro targetOdd
  induction targetOdd with
  | zero => exact ⟨0, accelOddCount_zero n⟩
  | succ q ih =>
      rcases ih with ⟨steps, hSteps⟩
      let cur : ℕ := (accelCollatz^[steps]) n
      have hCurPos : 1 ≤ cur := accelCollatz_iterate_pos hPos steps
      let val : ℕ := twoValuation cur
      have hDecomp : cur = 2 ^ val * oddPart cur := (pow_twoValuation_mul_oddPart cur).symm
      have hOddPartOdd : oddPart cur % 2 = 1 := oddPart_mod_two hCurPos
      have hReachOdd : (accelCollatz^[steps + val]) n = oddPart cur := by
        rw [add_comm, Function.iterate_add_apply]
        change (accelCollatz^[val]) cur = oddPart cur
        nth_rw 1 [hDecomp]
        exact accelCollatz_pow_two_mul val (oddPart cur)
      have hCountAtVal : accelOddCount n (steps + val) = q := by
        rw [accelOddCount_add, hSteps]
        change q + accelOddCount cur val = q
        rw [hDecomp, accelOddCount_pow_two_mul, add_zero]
      refine ⟨steps + val + 1, ?_⟩
      rw [accelOddCount_succ, hCountAtVal, hReachOdd, hOddPartOdd]
      simp

/-- **Rozier–Terracol Theorem 3.2 (Arbitrarily Long Dyadic Paradoxical Cascade)**:
If `n ≥ 2` has infinite accelerated stopping time (`∀ j ≥ 1, n ≤ T^j(n)`), then for every
`minSteps : ℕ` there exist a dyadic exponent `dyadicExp : ℕ` and a horizon `steps ≥ minSteps` such
that `(2 ^ dyadicExp * n, steps)` is a paradoxical trajectory. -/
theorem infinite_paradoxicalTrajectories_of_infiniteStoppingTime {n : ℕ}
    (hn : 2 ≤ n) (hInf : HasInfiniteStoppingTime n) :
    ∀ minSteps : ℕ, ∃ dyadicExp steps : ℕ,
      minSteps ≤ steps ∧ IsParadoxicalAccelTrajectory (2 ^ dyadicExp * n) steps := by
  have ⟨hGtTwo, hOdd⟩ := odd_and_gt_two_of_infiniteStoppingTime hn hInf
  intro minSteps
  rcases exists_arbitrarily_large_pow_three_just_below_pow_two (3 * n) (max 1 minSteps) (by omega)
    with ⟨targetQ, totalE, hQGeMax, hQPos, _, hThreeLtTwoE, hWindowLow⟩
  rcases exists_accelStep_with_exact_oddCount (by omega : 1 ≤ n) targetQ with ⟨jSteps, hjOddEq⟩
  have hQLeJ : targetQ ≤ jSteps := by
    rw [← hjOddEq]
    exact accelOddCount_le_steps n jSteps
  have hjPos : 1 ≤ jSteps := le_trans hQPos hQLeJ
  have hjGeMin : minSteps ≤ jSteps := le_trans (le_max_right _ _) (le_trans hQGeMax hQLeJ)
  by_cases hAlreadyParadox : 3 ^ targetQ < 2 ^ jSteps
  · -- Subcase 1 (`3^targetQ < 2^jSteps`): `dyadicExp = 0` (`start = n`) is already paradoxical!
    refine ⟨0, jSteps, hjGeMin, ?_⟩
    simp only [pow_zero, one_mul]
    exact ⟨hGtTwo, hjPos, by rwa [hjOddEq], hInf jSteps hjPos⟩
  · -- Subcase 2 (`2^jSteps ≤ 3^targetQ < 2^totalE`): `jSteps < totalE`, lift by `k = totalE - jSteps ≥ 1`!
    have hTwoJLeThree : 2 ^ jSteps ≤ 3 ^ targetQ := by omega
    have hTwoJLtTwoE : 2 ^ jSteps < 2 ^ totalE := lt_of_le_of_lt hTwoJLeThree hThreeLtTwoE
    have hjLtE : jSteps < totalE := by
      by_contra hNotLt
      have hELeJ : totalE ≤ jSteps := by omega
      have hMono := Nat.pow_le_pow_right (by decide : 0 < 2) hELeJ
      omega
    let kLift : ℕ := totalE - jSteps
    have hkAddJ : kLift + jSteps = totalE := by dsimp [kLift]; omega
    refine ⟨kLift, totalE, le_trans hjGeMin (le_of_lt hjLtE), ?_⟩
    have hPowKPos : 1 ≤ 2 ^ kLift := Nat.one_le_pow _ _ (by decide)
    have hStartGtTwo : 2 < 2 ^ kLift * n := by nlinarith
    have hIterLift : (accelCollatz^[totalE]) (2 ^ kLift * n) = (accelCollatz^[jSteps]) n := by
      rw [← hkAddJ, add_comm kLift jSteps, Function.iterate_add_apply,
        accelCollatz_pow_two_mul kLift n]
    have hCountLift : accelOddCount (2 ^ kLift * n) totalE = targetQ := by
      rw [← hkAddJ, accelOddCount_add, accelOddCount_pow_two_mul kLift n, zero_add,
        accelCollatz_pow_two_mul kLift n, hjOddEq]
    have hReturnLift : 2 ^ kLift * n ≤ (accelCollatz^[totalE]) (2 ^ kLift * n) := by
      rw [hIterLift]
      have hDrift := odd_firstStep_drift_excess_lower_bound hOdd hjPos
      rw [hjOddEq] at hDrift
      have hFactor : 0 < 3 * 2 ^ jSteps := by positivity
      have hScaled :
          (3 * 2 ^ jSteps) * (2 ^ kLift * n) ≤
            (3 * 2 ^ jSteps) * (accelCollatz^[jSteps]) n := by
        calc (3 * 2 ^ jSteps) * (2 ^ kLift * n)
            = (3 * n) * (2 ^ kLift * 2 ^ jSteps) := by ring
          _ = (3 * n) * 2 ^ totalE := by rw [← pow_add, hkAddJ]
          _ ≤ (3 * n + 1) * 3 ^ targetQ := hWindowLow
          _ = 3 ^ targetQ * (3 * n + 1) := mul_comm _ _
          _ ≤ 3 * 2 ^ jSteps * (accelCollatz^[jSteps]) n := hDrift
          _ = (3 * 2 ^ jSteps) * (accelCollatz^[jSteps]) n := by ring
      exact Nat.le_of_mul_le_mul_left hScaled hFactor
    exact ⟨hStartGtTwo, by omega, by rwa [hCountLift], hReturnLift⟩

/-- **Terras Finite-Stopping-Time Equivalence (`Acta Arithmetica` 30, 1976)**:
`CollatzConjectureStatement` holds if and only if every integer `n ≥ 2` admits a finite accelerated
stopping time. -/
theorem collatzConjecture_iff_all_finiteStoppingTime :
    CollatzConjectureStatement ↔ ∀ n : ℕ, 2 ≤ n → HasFiniteStoppingTime n := by
  rw [collatzConjecture_iff_all_accelReachesOne]
  constructor
  · intro hAll n hnGe2
    rcases hAll n (by omega) with ⟨steps, hReach⟩
    have hStepsPos : 1 ≤ steps := by
      cases steps with
      | zero => simp at hReach; omega
      | succ s => omega
    exact ⟨steps, hStepsPos, by rw [hReach]; omega⟩
  · intro hStop n hnPos
    induction n using Nat.strong_induction_on with
    | h m ih =>
        by_cases hm1 : m ≤ 1
        · have hEq : m = 1 := by omega
          exact ⟨0, hEq⟩
        · rcases hStop m (by omega) with ⟨steps, _, hDrop⟩
          have hNextPos : 1 ≤ (accelCollatz^[steps]) m :=
            accelCollatz_iterate_pos (by omega) steps
          rcases ih ((accelCollatz^[steps]) m) hDrop hNextPos with ⟨rem, hRem⟩
          refine ⟨rem + steps, ?_⟩
          rw [Function.iterate_add_apply]
          exact hRem

/-- **Bounded-Horizon Paradoxical Collapse (Equivalent Formulation of Rozier–Terracol Corollary 3.3)**:
If the lengths `steps` of paradoxical Collatz trajectories are bounded above, then the full Collatz
conjecture holds. -/
theorem collatzConjecture_of_bounded_paradoxical_length
    (hBdd : ∃ maxSteps : ℕ, ∀ start steps : ℕ,
      IsParadoxicalAccelTrajectory start steps → steps ≤ maxSteps) :
    CollatzConjectureStatement := by
  rw [collatzConjecture_iff_all_finiteStoppingTime]
  rcases hBdd with ⟨maxSteps, hMax⟩
  intro n hnGe2
  by_contra hNotFin
  have hInf : HasInfiniteStoppingTime n := by
    intro steps hStepsPos
    by_contra hLt
    exact hNotFin ⟨steps, hStepsPos, by omega⟩
  rcases infinite_paradoxicalTrajectories_of_infiniteStoppingTime hnGe2 hInf (maxSteps + 1) with
    ⟨k, steps, hStepsGe, hPar⟩
  have hStepsLe := hMax (2 ^ k * n) steps hPar
  omega

/-- **Equivalence of Bounded Paradoxical Horizon and Rozier–Terracol Finiteness**:
Because `paradoxical_start_le_pow_three` bounds `start ≤ 3 ^ steps ≤ 3 ^ maxSteps` whenever
`steps ≤ maxSteps`, every paradoxical pair under a bounded horizon lies in the finite box
`[0, 3 ^ maxSteps] × [0, maxSteps]`, and conversely finitely many paradoxical pairs have bounded
lengths. -/
theorem bounded_paradoxical_horizon_iff_finite_paradoxicalTrajectories :
    (∃ maxSteps : ℕ, ∀ start steps : ℕ,
      IsParadoxicalAccelTrajectory start steps → steps ≤ maxSteps) ↔
    {p : ℕ × ℕ | IsParadoxicalAccelTrajectory p.1 p.2}.Finite := by
  constructor
  · rintro ⟨maxSteps, hMax⟩
    let box : Finset (ℕ × ℕ) :=
      Finset.range (3 ^ maxSteps + 1) ×ˢ Finset.range (maxSteps + 1)
    refine box.finite_toSet.subset ?_
    rintro ⟨start, steps⟩ hPar
    have hStepsLe : steps ≤ maxSteps := hMax start steps hPar
    have hStartLe : start ≤ 3 ^ maxSteps :=
      le_trans (paradoxical_start_le_pow_three hPar)
        (Nat.pow_le_pow_right (by decide) hStepsLe)
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
  · intro hFin
    refine ⟨∑ p ∈ hFin.toFinset, p.2, ?_⟩
    intro start steps hPar
    have hMem : (start, steps) ∈ hFin.toFinset := hFin.mem_toFinset.mpr hPar
    exact Finset.single_le_sum (f := fun p : ℕ × ℕ => p.2) (fun _ _ => Nat.zero_le _) hMem

/-- **Rozier–Terracol Corollary 3.3 (`Discrete Mathematics` 349, 115167, 2026)**:
If there are only finitely many paradoxical trajectories `(start, steps)`, then the Collatz
conjecture is true. -/
theorem collatzConjecture_of_finite_paradoxicalTrajectories
    (hFin : {p : ℕ × ℕ | IsParadoxicalAccelTrajectory p.1 p.2}.Finite) :
    CollatzConjectureStatement :=
  collatzConjecture_of_bounded_paradoxical_length
    (bounded_paradoxical_horizon_iff_finite_paradoxicalTrajectories.mpr hFin)

/-! ## Section 4: Five-Way Exact Structural Equivalence and Global Small-Parameter Thresholds -/

/-- **Five-Way Exact Structural Equivalence for the Collatz Conjecture**:
Unites (1) standard Collatz convergence, (2) universal Terras finite stopping time, (3) absence of
infinite dyadic paradoxical cascades, (4) Chang's repaired Syracuse valuation-reserve horizon, and
(5) absence of floor-sustained odd Syracuse orbits trapped inside the Diophantine envelope
`2 ^ cumulativeHalvings n steps * n ^ steps ≤ (3 * n + 1) ^ steps`. -/
theorem collatzConjecture_fiveWay_equivalence :
    (CollatzConjectureStatement ↔ ∀ n : ℕ, 2 ≤ n → HasFiniteStoppingTime n) ∧
    ((∀ n : ℕ, 2 ≤ n → HasFiniteStoppingTime n) ↔
      ¬ ∃ n : ℕ, 2 ≤ n ∧ HasInfiniteStoppingTime n ∧
        ∀ minSteps : ℕ, ∃ dyadicExp steps : ℕ,
          minSteps ≤ steps ∧ IsParadoxicalAccelTrajectory (2 ^ dyadicExp * n) steps) ∧
    (CollatzConjectureStatement ↔
      ∀ n : ℕ, 1 < n → n % 2 = 1 →
        ∃ steps : ℕ, 1 ≤ steps ∧
          3 ^ steps * n + syracuseAffineRemainder n steps <
            2 ^ cumulativeHalvings n steps * n) ∧
    (CollatzConjectureStatement ↔
      ¬ ∃ n : ℕ, 1 < n ∧ n % 2 = 1 ∧
        ∀ steps : ℕ,
          n ≤ syracuseOrbit n steps ∧
          2 ^ cumulativeHalvings n steps * n ^ steps ≤ (3 * n + 1) ^ steps) := by
  refine ⟨collatzConjecture_iff_all_finiteStoppingTime, ?_,
    collatzConjecture_iff_eventualSupercriticalHalvingWindow, ?_⟩
  · constructor
    · rintro hAllFin ⟨n, hnGe2, hInf, _⟩
      rcases hAllFin n hnGe2 with ⟨steps, hStepsPos, hLt⟩
      have hGe := hInf steps hStepsPos
      omega
    · intro hNoCascade n hnGe2
      by_contra hNotFin
      have hInf : HasInfiniteStoppingTime n := by
        intro steps hStepsPos
        by_contra hLt
        exact hNotFin ⟨steps, hStepsPos, by omega⟩
      exact hNoCascade
        ⟨n, hnGe2, hInf, infinite_paradoxicalTrajectories_of_infiniteStoppingTime hnGe2 hInf⟩
  · rw [collatzConjecture_iff_all_odd_syracuseReachesOne]
    constructor
    · rintro hAllSyr ⟨n, hnGt1, hnOdd, hFloorAll⟩
      rcases hAllSyr n hnOdd with ⟨steps, hReach1⟩
      have hFloorAt := (hFloorAll steps).1
      omega
    · intro hNoFloor n hnOdd
      by_contra hNotReach
      have hExistsBad : ∃ m : ℕ, 1 < m ∧ m % 2 = 1 ∧ ¬ SyracuseReachesOne m := by
        have hnGt1 : 1 < n := by
          by_contra hLe1
          have hEq1 : n = 1 := by omega
          exact hNotReach ⟨0, by simp [hEq1]⟩
        exact ⟨n, hnGt1, hnOdd, hNotReach⟩
      classical
      let minBad : ℕ := Nat.find hExistsBad
      have ⟨hMinGt1, hMinOdd, hMinNotReach⟩ := Nat.find_spec hExistsBad
      have hMinFloor : ∀ steps : ℕ, minBad ≤ syracuseOrbit minBad steps := by
        intro steps
        by_contra hLt
        have hOrbOdd := syracuseOrbit_mod_two hMinOdd steps
        have hOrbNe1 : syracuseOrbit minBad steps ≠ 1 := by
          intro hEq1
          exact hMinNotReach ⟨steps, hEq1⟩
        have hOrbPos : 1 ≤ syracuseOrbit minBad steps := by
          have hOddStep := syracuseOrbit_mod_two hMinOdd steps
          rcases Nat.eq_zero_or_pos (syracuseOrbit minBad steps) with hZ | hP
          · rw [hZ] at hOddStep; cases hOddStep
          · exact hP
        have hOrbGt1 : 1 < syracuseOrbit minBad steps :=
          Nat.lt_of_le_of_ne hOrbPos (Ne.symm hOrbNe1)
        have hNotBad := Nat.find_min hExistsBad (m := syracuseOrbit minBad steps) (Nat.lt_of_not_ge hLt)
        have hOrbReaches : SyracuseReachesOne (syracuseOrbit minBad steps) := by
          by_contra hOrbNo
          exact hNotBad ⟨hOrbGt1, hOrbOdd, hOrbNo⟩
        rcases hOrbReaches with ⟨rem, hRem⟩
        apply hMinNotReach
        refine ⟨steps + rem, ?_⟩
        rw [syracuseOrbit_add]
        exact hRem
      apply hNoFloor
      refine ⟨minBad, hMinGt1, hMinOdd, fun steps => ⟨hMinFloor steps, ?_⟩⟩
      exact floorSustained_syracuse_upper_aperture (le_of_lt hMinGt1)
        (fun t _ => hMinFloor t) (hMinFloor steps)

private def accelRun (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n, 0)
  | steps + 1 =>
      let prev := accelRun n steps
      (accelCollatz prev.1, prev.2 + if prev.1 % 2 = 1 then 1 else 0)

private lemma accelRun_spec (n steps : ℕ) :
    accelRun n steps = ((accelCollatz^[steps]) n, accelOddCount n steps) := by
  induction steps with
  | zero => simp [accelRun]
  | succ k ih =>
      simp only [accelRun, ih, accelOddCount_succ, Function.iterate_succ_apply']

private def isParadoxicalBool (start steps : ℕ) : Bool :=
  decide (2 < start) && decide (1 ≤ steps) &&
    let r := accelRun start steps
    decide (3 ^ r.2 < 2 ^ steps) && decide (start ≤ r.1)

private lemma isParadoxicalBool_iff (start steps : ℕ) :
    isParadoxicalBool start steps = true ↔ IsParadoxicalAccelTrajectory start steps := by
  unfold isParadoxicalBool IsParadoxicalAccelTrajectory
  simp only [accelRun_spec, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **Sharp Minimum Length `8` for Paradoxical Trajectories**:
No paradoxical accelerated Collatz trajectory exists of length `steps < 8`. -/
theorem not_isParadoxicalAccelTrajectory_lt_eight :
    ∀ start steps : ℕ, steps < 8 → ¬ IsParadoxicalAccelTrajectory start steps := by
  have hChecked :
      (List.range 8).all (fun s => (List.range 16).all (fun a => !isParadoxicalBool a s)) = true := by
    decide
  intro start steps hStepsLt hPar
  have hStartLe15 : start < 16 := by
    have hBound := paradoxical_start_upper_bound hPar
    have hStepsPos := hPar.2.1
    have hDriftLt := hPar.2.2.1
    have hqLe : accelOddCount start steps ≤ steps := accelOddCount_le_steps start steps
    -- Enumerate `(steps, q)` for `1 ≤ steps ≤ 7` and `q ≤ steps` with `3^q < 2^steps`:
    have hStepsCases :
        steps = 1 ∨ steps = 2 ∨ steps = 3 ∨ steps = 4 ∨
          steps = 5 ∨ steps = 6 ∨ steps = 7 := by omega
    rcases hStepsCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hq0 : accelOddCount start 1 = 0 := by
        by_contra hNe; have : 1 ≤ accelOddCount start 1 := by omega
        have : 3 ^ 1 ≤ 3 ^ accelOddCount start 1 := Nat.pow_le_pow_right (by decide) this
        omega
      rw [hq0] at hBound; norm_num at hBound; omega
    · have hqCases : accelOddCount start 2 = 0 ∨ accelOddCount start 2 = 1 := by
        by_contra hNe; have : 2 ≤ accelOddCount start 2 := by omega
        have : 3 ^ 2 ≤ 3 ^ accelOddCount start 2 := Nat.pow_le_pow_right (by decide) this
        omega
      rcases hqCases with hq | hq <;> (rw [hq] at hBound; norm_num at hBound; omega)
    · have hqCases : accelOddCount start 3 = 0 ∨ accelOddCount start 3 = 1 := by
        by_contra hNe; have : 2 ≤ accelOddCount start 3 := by omega
        have : 3 ^ 2 ≤ 3 ^ accelOddCount start 3 := Nat.pow_le_pow_right (by decide) this
        omega
      rcases hqCases with hq | hq <;> (rw [hq] at hBound; norm_num at hBound; omega)
    · have hqCases :
          accelOddCount start 4 = 0 ∨ accelOddCount start 4 = 1 ∨ accelOddCount start 4 = 2 := by
        by_contra hNe; have : 3 ≤ accelOddCount start 4 := by omega
        have : 3 ^ 3 ≤ 3 ^ accelOddCount start 4 := Nat.pow_le_pow_right (by decide) this
        omega
      rcases hqCases with hq | hq | hq <;> (rw [hq] at hBound; norm_num at hBound; omega)
    · have hqCases :
          accelOddCount start 5 = 0 ∨ accelOddCount start 5 = 1 ∨
            accelOddCount start 5 = 2 ∨ accelOddCount start 5 = 3 := by
        by_contra hNe; have : 4 ≤ accelOddCount start 5 := by omega
        have : 3 ^ 4 ≤ 3 ^ accelOddCount start 5 := Nat.pow_le_pow_right (by decide) this
        omega
      rcases hqCases with hq | hq | hq | hq <;> (rw [hq] at hBound; norm_num at hBound; omega)
    · have hqCases :
          accelOddCount start 6 = 0 ∨ accelOddCount start 6 = 1 ∨
            accelOddCount start 6 = 2 ∨ accelOddCount start 6 = 3 := by
        by_contra hNe; have : 4 ≤ accelOddCount start 6 := by omega
        have : 3 ^ 4 ≤ 3 ^ accelOddCount start 6 := Nat.pow_le_pow_right (by decide) this
        omega
      rcases hqCases with hq | hq | hq | hq <;> (rw [hq] at hBound; norm_num at hBound; omega)
    · have hqCases :
          accelOddCount start 7 = 0 ∨ accelOddCount start 7 = 1 ∨
            accelOddCount start 7 = 2 ∨ accelOddCount start 7 = 3 ∨
              accelOddCount start 7 = 4 := by
        by_contra hNe; have : 5 ≤ accelOddCount start 7 := by omega
        have : 3 ^ 5 ≤ 3 ^ accelOddCount start 7 := Nat.pow_le_pow_right (by decide) this
        omega
      rcases hqCases with hq | hq | hq | hq | hq <;> (rw [hq] at hBound; norm_num at hBound; omega)
  have hBoolTrue := (isParadoxicalBool_iff start steps).mpr hPar
  have hStepAll := (List.all_eq_true.mp hChecked) steps (List.mem_range.mpr hStepsLt)
  have hStartNot := (List.all_eq_true.mp hStepAll) start (List.mem_range.mpr hStartLe15)
  rw [hBoolTrue] at hStartNot
  cases hStartNot

/-- **Complete Classification of Minimum-Length (`steps = 8`) Paradoxical Trajectories**:
At the minimum achievable paradoxical horizon `steps = 8`, the paradoxical starting integers are
precisely `{7, 9, 18, 19, 25}`. -/
theorem isParadoxicalAccelTrajectory_eight_iff (start : ℕ) :
    IsParadoxicalAccelTrajectory start 8 ↔
      start ∈ ({7, 9, 18, 19, 25} : Finset ℕ) := by
  have hChecked :
      (List.range 130).all
        (fun s => isParadoxicalBool s 8 == decide (s = 7 ∨ s = 9 ∨ s = 18 ∨ s = 19 ∨ s = 25)) =
          true := by
    decide
  constructor
  · intro hPar
    have hStartLt130 : start < 130 := by
      have hBound := paradoxical_start_upper_bound hPar
      have hDriftLt := hPar.2.2.1
      have hqCases :
          accelOddCount start 8 = 0 ∨ accelOddCount start 8 = 1 ∨
            accelOddCount start 8 = 2 ∨ accelOddCount start 8 = 3 ∨
              accelOddCount start 8 = 4 ∨ accelOddCount start 8 = 5 := by
        by_contra hNe; have : 6 ≤ accelOddCount start 8 := by omega
        have : 3 ^ 6 ≤ 3 ^ accelOddCount start 8 := Nat.pow_le_pow_right (by decide) this
        omega
      rcases hqCases with hq | hq | hq | hq | hq | hq <;>
        (rw [hq] at hBound; norm_num at hBound; omega)
    have hEq := (List.all_eq_true.mp hChecked) start (List.mem_range.mpr hStartLt130)
    have hBool := (isParadoxicalBool_iff start 8).mpr hPar
    rw [hBool] at hEq
    have hDec : start = 7 ∨ start = 9 ∨ start = 18 ∨ start = 19 ∨ start = 25 := by
      simpa using hEq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hDec
  · intro hMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
    have hStartLt130 : start < 130 := by omega
    have hEq := (List.all_eq_true.mp hChecked) start (List.mem_range.mpr hStartLt130)
    have hRhs : decide (start = 7 ∨ start = 9 ∨ start = 18 ∨ start = 19 ∨ start = 25) = true :=
      decide_eq_true hMem
    rw [hRhs] at hEq
    have hBool : isParadoxicalBool start 8 = true := by simpa using hEq
    exact (isParadoxicalBool_iff start 8).mp hBool

private lemma accelCollatz_cycle_one_two :
    ∀ (m : ℕ), (m = 1 ∨ m = 2) → ∀ steps : ℕ, (accelCollatz^[steps]) m ≤ 2 := by
  intro m hm steps
  induction steps generalizing m with
  | zero => rcases hm with rfl | rfl <;> decide
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      rcases hm with rfl | rfl
      ·exact ih 2 (Or.inr rfl)
      ·exact ih 1 (Or.inl rfl)

/-- **Global All-Horizon Exclusion for `≤ 4` Odd Steps**:
Across **all** starting integers `start : ℕ` and **all** horizons `steps : ℕ` (unbounded `steps`),
no paradoxical accelerated Collatz trajectory has `accelOddCount start steps ≤ 4`. Thus `q = 5`
(first attained at `steps = 8`) is the sharp global minimum odd-step count of a paradoxical
trajectory. -/
theorem not_isParadoxicalAccelTrajectory_of_oddCount_le_four :
    ∀ start steps : ℕ, accelOddCount start steps ≤ 4 →
      ¬ IsParadoxicalAccelTrajectory start steps := by
  intro start steps hOddLe4 hPar
  by_cases hLt8 : steps < 8
  · exact not_isParadoxicalAccelTrajectory_lt_eight start steps hLt8 hPar
  · have hGe8 : 8 ≤ steps := by omega
    have hBound := paradoxical_start_upper_bound hPar
    have hStartGt2 := hPar.1
    have hRhsLe :
        2 ^ (steps - accelOddCount start steps) *
            (3 ^ accelOddCount start steps - 2 ^ accelOddCount start steps) ≤
          65 * 2 ^ (steps - 4) := by
      have hqCases :
          accelOddCount start steps = 0 ∨ accelOddCount start steps = 1 ∨
            accelOddCount start steps = 2 ∨ accelOddCount start steps = 3 ∨
              accelOddCount start steps = 4 := by omega
      rcases hqCases with hq | hq | hq | hq | hq
      · rw [hq]; simp
      · rw [hq]
        have hSub : steps - 1 = (steps - 4) + 3 := by omega
        rw [hSub, pow_add]; norm_num; omega
      · rw [hq]
        have hSub : steps - 2 = (steps - 4) + 2 := by omega
        rw [hSub, pow_add]; norm_num; omega
      · rw [hq]
        have hSub : steps - 3 = (steps - 4) + 1 := by omega
        rw [hSub, pow_add]; norm_num; omega
      · rw [hq]; norm_num; omega
    have hThreeLe81 : 3 ^ accelOddCount start steps ≤ 81 := by
      calc 3 ^ accelOddCount start steps ≤ 3 ^ 4 := Nat.pow_le_pow_right (by decide) hOddLe4
        _ = 81 := by norm_num
    have hPowSplit : 2 ^ steps = 16 * 2 ^ (steps - 4) := by
      have hSub : steps = 4 + (steps - 4) := by omega
      nth_rw 1 [hSub]
      rw [pow_add]; norm_num
    have hPowGe16 : 16 ≤ 2 ^ (steps - 4) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (steps - 4) := Nat.pow_le_pow_right (by decide) (by omega)
    have hLhsGe : (16 * 2 ^ (steps - 4) - 81) * start ≤ 65 * 2 ^ (steps - 4) := by
      have hGapGe : 16 * 2 ^ (steps - 4) - 81 ≤ 2 ^ steps - 3 ^ accelOddCount start steps := by
        rw [hPowSplit]; omega
      exact le_trans (Nat.mul_le_mul_right start hGapGe) (le_trans hBound hRhsLe)
    by_cases hEq8 : steps = 8
    · subst hEq8
      have hMem := (isParadoxicalAccelTrajectory_eight_iff start).mp hPar
      norm_num at hLhsGe
      have hStartLe5 : start ≤ 5 := by omega
      fin_cases hMem <;> omega
    · have hGe9 : 9 ≤ steps := by omega
      have hPowGe32 : 32 ≤ 2 ^ (steps - 4) := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ (steps - 4) := Nat.pow_le_pow_right (by decide) (by omega)
      have hStartLe4 : start ≤ 4 := by
        by_contra hGt4
        have hGe5 : 5 ≤ start := by omega
        have hMul5 :
            (16 * 2 ^ (steps - 4) - 81) * 5 ≤ (16 * 2 ^ (steps - 4) - 81) * start :=
          Nat.mul_le_mul_left _ hGe5
        have h5Le65 : (16 * 2 ^ (steps - 4) - 81) * 5 ≤ 65 * 2 ^ (steps - 4) :=
          le_trans hMul5 hLhsGe
        omega
      have hReturn := hPar.2.2.2
      have hStart3or4 : start = 3 ∨ start = 4 := by omega
      rcases hStart3or4 with rfl | rfl
      · have hSplit9 : steps = (steps - 4) + 4 := by omega
        rw [hSplit9, Function.iterate_add_apply] at hReturn
        have hFour3 : (accelCollatz^[4]) 3 = 2 := by decide
        rw [hFour3] at hReturn
        have hCycle := accelCollatz_cycle_one_two 2 (Or.inr rfl) (steps - 4)
        omega
      · have hSplit1 : steps = (steps - 1) + 1 := by omega
        rw [hSplit1, Function.iterate_add_apply] at hReturn
        have hOne4 : (accelCollatz^[1]) 4 = 2 := by decide
        rw [hOne4] at hReturn
        have hCycle := accelCollatz_cycle_one_two 2 (Or.inr rfl) (steps - 1)
        omega

end CollatzBurstMixingAndParadoxicalCollapse
