import TruthMines.CollatzBurstMixingAndParadoxicalCollapse.MapBalanceAndModThirtyTwoBottleneck

/-!
# Dual-Polarity Refutation of Chang's One-Bit Orbit-Mixing Open Problem and Valuation-Reserve Repair

In *A Structural Reduction of the Collatz Conjecture to One-Bit Orbit Mixing* (`arXiv:2603.25753v1`,
March 2026, §5.9 Open Problem Eq. 16 & Remark 5.17), Edward Y. Chang posed as the sole remaining
obstacle to the Collatz conjecture proving that for every odd `n₀ > 2^68`, along the burst-ending
times `t₁ < ⋯ < t_m` restricted to the dominant class `n_{t_i} ≡ 1 (mod 8)`, the empirical fraction
of `n_{t_i} ≡ 9 (mod 32)` among `n_{t_i} ≡ 9 or 25 (mod 32)` lies within `δ < δ_max < 1/2` of `1/2`.

This module proves three main structural results:
1. **Unconditional Dual-Polarity Disproof on Genuinely Convergent Orbits
   (`exists_convergent_all_twentyFive_burstEnd_orbit`,
   `exists_convergent_all_nine_burstEnd_orbit`,
   `not_changOneBitBurstEndBalanceStatement`)**:
   Using `3`-adic primitive-root Hensel lifting of `2^A` modulo `3^k` together with the modular
   resonance `16^k ≡ 27^k (mod 11)`, we construct two explicit infinite families of convergent odd
   starting integers `n₀ > minStart` (for arbitrary `minStart`, including `2^68`) with arbitrarily
   many burst-ending steps `m ≥ minBurstEnds` whose complete Syracuse orbits reach `1` in `2 m + 1`
   (resp. `3 m + 1`) steps, such that:
   - in the first family, **all `m` burst-ending iterates** satisfy `n_{t_i} ≡ 25 (mod 32)` (empirical
     ratio `0 / m = 0`, discrepancy `1/2`);
   - in the second family, **all `m` burst-ending iterates** satisfy `n_{t_i} ≡ 9 (mod 32)` (empirical
     ratio `m / m = 1`, discrepancy `1/2`).
   This refutes Open Problem 5.9 Eq. (16) for every margin `δ < 1/2`, even under arbitrarily large
   lower bounds on both `n₀` and the number `m` of dominant burst-ending times.
2. **Exact Valuation-Reserve Repair (`collatzConjecture_iff_eventualSupercriticalHalvingWindow`)**:
   Finite-orbit bit-`4` balance fails because a single terminal `2`-adic valuation spike
   `3 n_K + 1 = 2^(expA + 2)` can supply an arbitrarily large terminal halving burst (explicitly
   bracketed in one `3`-adic period `[minExp, minExp + 2 * 3^(k - 1))` by
   `exists_twoSided_pow_two_linear_mod_three_pow`) without creating any burst-ending transition.
   Accounting for cumulative halvings `V_K(n)` and the affine remainder `R_K(n)` repairs
   the reduction into an exact equivalence: the full Collatz conjecture holds if and only if every
   odd `n > 1` admits a horizon `K ≥ 1` with `3^K n + R_K(n) < 2^{V_K(n)} n`.
3. **Floor-Sustained Diophantine Aperture and Mean-Halving Collapse
   (`floorSustained_syracuse_upper_aperture`, `floorSustained_double_halving_collapses_to_one`)**:
   Along any window where `S^t(n) ≥ n` for all `t ≤ K` (automatic for every minimal counterexample),
   `2^{V_K(n)} * n^K ≤ (3 n + 1)^K`; in particular, `V_K(n) ≥ 2 K` forces `n = 1`.
-/

set_option autoImplicit false

namespace CollatzBurstMixingAndParadoxicalCollapse

/-! ## Section 1: Pure-Arithmetic `3`-Adic Hensel Lifting of Powers of `2` -/

private lemma mul_mod_three_ne_zero {x y : ℕ} (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) :
    (x * y) % 3 ≠ 0 := by
  have hxLt : x % 3 < 3 := Nat.mod_lt _ (by decide)
  have hyLt : y % 3 < 3 := Nat.mod_lt _ (by decide)
  have hxCases : x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hyCases : y % 3 = 1 ∨ y % 3 = 2 := by omega
  rw [Nat.mul_mod]
  rcases hxCases with h1 | h1 <;> rcases hyCases with h2 | h2 <;> simp [h1, h2]

/-- For every `k ≥ 1`, `2 ^ (2 * 3 ^ (k - 1)) = 1 + 3 ^ k * u` for some `u` not divisible by `3`. -/
theorem pow_two_totient_three_pow :
    ∀ k : ℕ, 1 ≤ k → ∃ u : ℕ, u % 3 ≠ 0 ∧ 2 ^ (2 * 3 ^ (k - 1)) = 1 + 3 ^ k * u := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero =>
      exact ⟨1, by decide, by norm_num⟩
  | succ n ih =>
      rcases ih (by omega) with ⟨u, huMod, huEq⟩
      have hExp : 2 * 3 ^ (n + 1 + 1 - 1) = 3 * (2 * 3 ^ (n + 1 - 1)) := by
        simp only [Nat.add_sub_cancel]
        ring
      let nextU : ℕ := u + 3 ^ (n + 1) * u ^ 2 + 3 ^ (2 * n + 1) * u ^ 3
      refine ⟨nextU, ?_, ?_⟩
      · dsimp [nextU]
        have hF :
            u + 3 ^ (n + 1) * u ^ 2 + 3 ^ (2 * n + 1) * u ^ 3 =
              u + 3 * (3 ^ n * u ^ 2 + 3 ^ (2 * n) * u ^ 3) := by
          rw [pow_succ' 3 n, pow_succ' 3 (2 * n)]
          ring
        rw [hF]
        omega
      · rw [hExp, mul_comm 3, pow_mul, huEq]
        dsimp [nextU]
        have hPowA : (3 ^ (n + 1)) ^ 2 = 3 ^ (n + 1 + 1) * 3 ^ n := by
          calc (3 ^ (n + 1)) ^ 2 = 3 ^ (n + 1) * 3 ^ (n + 1) := by ring
            _ = 3 ^ (n + 1) * (3 * 3 ^ n) := by rw [pow_succ']
            _ = (3 * 3 ^ (n + 1)) * 3 ^ n := by ring
            _ = 3 ^ (n + 1 + 1) * 3 ^ n := by rw [← pow_succ' 3 (n + 1)]
        have hPowB : (3 ^ (n + 1)) ^ 3 = 3 ^ (n + 1 + 1) * 3 ^ (2 * n + 1) := by
          have hSum : 3 * (n + 1) = (n + 1 + 1) + (2 * n + 1) := by omega
          calc (3 ^ (n + 1)) ^ 3 = 3 ^ ((n + 1) * 3) := (pow_mul 3 (n + 1) 3).symm
            _ = 3 ^ (3 * (n + 1)) := by rw [mul_comm]
            _ = 3 ^ ((n + 1 + 1) + (2 * n + 1)) := by rw [hSum]
            _ = 3 ^ (n + 1 + 1) * 3 ^ (2 * n + 1) := pow_add 3 _ _
        calc (1 + 3 ^ (n + 1) * u) ^ 3
            = 1 + 3 * 3 ^ (n + 1) * u + 3 * (3 ^ (n + 1)) ^ 2 * u ^ 2 +
                (3 ^ (n + 1)) ^ 3 * u ^ 3 := by ring
          _ = 1 + 3 ^ (n + 1 + 1) * u +
                3 ^ (n + 1 + 1) * (3 * 3 ^ n) * u ^ 2 +
                3 ^ (n + 1 + 1) * 3 ^ (2 * n + 1) * u ^ 3 := by
              rw [hPowA, hPowB]
              have hFirst : 3 * 3 ^ (n + 1) = 3 ^ (n + 1 + 1) := (pow_succ' 3 (n + 1)).symm
              rw [hFirst]
              ring
          _ = 1 + 3 ^ (n + 1 + 1) *
                (u + 3 ^ (n + 1) * u ^ 2 + 3 ^ (2 * n + 1) * u ^ 3) := by
              have hNext : 3 * 3 ^ n = 3 ^ (n + 1) := (pow_succ' 3 n).symm
              rw [hNext]
              ring

private lemma pow_two_not_dvd_three (exp : ℕ) : 2 ^ exp % 3 ≠ 0 := by
  induction exp with
  | zero => decide
  | succ k ih =>
      rw [pow_succ']
      exact mul_mod_three_ne_zero (by decide) ih

/-- **Arbitrarily Large `3`-Adic Linear Congruence Solver for `2^exp`**:
Whenever `a % 3 ≠ 0` and `b % 3 ≠ 0`, for every `k ≥ 1` and every `minExp : ℕ` there exists
`exp ≥ minExp` such that `3 ^ k ∣ a * 2 ^ exp + b`. -/
theorem exists_large_pow_two_linear_mod_three_pow
    {a b : ℕ} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    ∀ (k minExp : ℕ), 1 ≤ k → ∃ exp : ℕ, minExp ≤ exp ∧ 3 ^ k ∣ a * 2 ^ exp + b := by
  have hBase : ∀ k : ℕ, 1 ≤ k → ∃ exp : ℕ, 3 ^ k ∣ a * 2 ^ exp + b := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    induction m with
    | zero =>
        simp only [zero_add, pow_one]
        by_cases h0 : (a + b) % 3 = 0
        · refine ⟨0, ?_⟩
          simp only [pow_zero, mul_one]
          exact Nat.dvd_of_mod_eq_zero h0
        · refine ⟨1, ?_⟩
          simp only [pow_one]
          apply Nat.dvd_of_mod_eq_zero
          have haLt : a % 3 < 3 := Nat.mod_lt _ (by decide)
          have hbLt : b % 3 < 3 := Nat.mod_lt _ (by decide)
          have haCases : a % 3 = 1 ∨ a % 3 = 2 := by omega
          have hbCases : b % 3 = 1 ∨ b % 3 = 2 := by omega
          rw [Nat.add_mod] at h0
          rw [Nat.add_mod, Nat.mul_mod]
          rcases haCases with hA | hA <;> rcases hbCases with hB | hB <;> simp [hA, hB] at h0 ⊢
    | succ n ih =>
        rcases ih (by omega) with ⟨e0, q0, hq0⟩
        rcases pow_two_totient_three_pow (n + 1) (by omega) with ⟨u, huMod, huEq⟩
        let stepPeriod : ℕ := 2 * 3 ^ n
        have huEq' : 2 ^ stepPeriod = 1 + 3 ^ (n + 1) * u := by
          simpa [stepPeriod] using huEq
        let stepRem : ℕ := a * 2 ^ e0 * u
        have hStepNonzero : stepRem % 3 ≠ 0 :=
          mul_mod_three_ne_zero (mul_mod_three_ne_zero ha (pow_two_not_dvd_three e0)) huMod
        have hChoice : ∃ c : ℕ, c ≤ 2 ∧ (q0 + c * stepRem) % 3 = 0 := by
          have hqLt : q0 % 3 < 3 := Nat.mod_lt _ (by decide)
          have hsLt : stepRem % 3 < 3 := Nat.mod_lt _ (by decide)
          have hqCases : q0 % 3 = 0 ∨ q0 % 3 = 1 ∨ q0 % 3 = 2 := by omega
          have hsCases : stepRem % 3 = 1 ∨ stepRem % 3 = 2 := by omega
          rcases hqCases with hQ | hQ | hQ
          · exact ⟨0, by decide, by simpa using hQ⟩
          · rcases hsCases with hS | hS
            · refine ⟨2, by decide, ?_⟩
              rw [Nat.add_mod, Nat.mul_mod, hQ, hS]
            · refine ⟨1, by decide, ?_⟩
              rw [one_mul, Nat.add_mod, hQ, hS]
          · rcases hsCases with hS | hS
            · refine ⟨1, by decide, ?_⟩
              rw [one_mul, Nat.add_mod, hQ, hS]
            · refine ⟨2, by decide, ?_⟩
              rw [Nat.add_mod, Nat.mul_mod, hQ, hS]
        rcases hChoice with ⟨c, hcLe, hcMod⟩
        refine ⟨e0 + c * stepPeriod, ?_⟩
        have hPowSplit : 2 ^ (e0 + c * stepPeriod) = 2 ^ e0 * (2 ^ stepPeriod) ^ c := by
          rw [pow_add 2 e0 (c * stepPeriod), mul_comm c stepPeriod, pow_mul 2 stepPeriod c]
        rw [hPowSplit, huEq']
        have hExpand :
            ∃ tail : ℕ,
              (1 + 3 ^ (n + 1) * u) ^ c =
                1 + c * 3 ^ (n + 1) * u + 3 ^ (n + 2) * tail := by
          have hCases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
          rcases hCases with rfl | rfl | rfl
          · exact ⟨0, by simp⟩
          · exact ⟨0, by ring⟩
          · refine ⟨3 ^ n * u ^ 2, ?_⟩
            have hSq : (3 ^ (n + 1)) ^ 2 = 3 ^ (n + 2) * 3 ^ n := by
              calc (3 ^ (n + 1)) ^ 2 = 3 ^ (n + 1) * (3 * 3 ^ n) := by rw [sq, pow_succ']
                _ = (3 * 3 ^ (n + 1)) * 3 ^ n := by ring
                _ = 3 ^ (n + 2) * 3 ^ n := by rw [← pow_succ' 3 (n + 1)]
            calc (1 + 3 ^ (n + 1) * u) ^ 2
                = 1 + 2 * 3 ^ (n + 1) * u + (3 ^ (n + 1)) ^ 2 * u ^ 2 := by ring
              _ = 1 + 2 * 3 ^ (n + 1) * u + 3 ^ (n + 2) * (3 ^ n * u ^ 2) := by
                  rw [hSq]; ring
        rcases hExpand with ⟨tail, hTail⟩
        rw [hTail]
        rcases Nat.dvd_of_mod_eq_zero hcMod with ⟨mult, hMult⟩
        refine ⟨mult + a * 2 ^ e0 * tail, ?_⟩
        have hNextPow : 3 ^ (n + 1 + 1) = 3 ^ (n + 1) * 3 := pow_succ 3 (n + 1)
        calc a * (2 ^ e0 * (1 + c * 3 ^ (n + 1) * u + 3 ^ (n + 2) * tail)) + b
            = (a * 2 ^ e0 + b) + 3 ^ (n + 1) * (c * stepRem) +
                3 ^ (n + 2) * (a * 2 ^ e0 * tail) := by
              dsimp [stepRem]; ring
          _ = 3 ^ (n + 1) * (q0 + c * stepRem) +
                3 ^ (n + 2) * (a * 2 ^ e0 * tail) := by rw [hq0]; ring
          _ = 3 ^ (n + 1) * (3 * mult) + 3 ^ (n + 2) * (a * 2 ^ e0 * tail) := by rw [hMult]
          _ = 3 ^ (n + 1 + 1) * (mult + a * 2 ^ e0 * tail) := by
              rw [hNextPow]; ring
  intro k minExp hk
  rcases hBase k hk with ⟨e0, q0, hq0⟩
  rcases pow_two_totient_three_pow k hk with ⟨u, _, huEq⟩
  let period : ℕ := 2 * 3 ^ (k - 1)
  have hPowPeriod : ∀ s : ℕ, ∃ w : ℕ, (2 ^ period) ^ s = 1 + 3 ^ k * w := by
    intro s
    induction s with
    | zero => exact ⟨0, by simp⟩
    | succ r ih =>
        rcases ih with ⟨w, hw⟩
        rw [pow_succ, hw, huEq]
        exact ⟨w + u + 3 ^ k * w * u, by ring⟩
  rcases hPowPeriod minExp with ⟨w, hw⟩
  have hPeriodPos : 1 ≤ period := by
    dsimp [period]
    have hPowPos : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have hExpGe : minExp ≤ e0 + minExp * period := by
    have hMul : minExp * 1 ≤ minExp * period := Nat.mul_le_mul_left minExp hPeriodPos
    omega
  refine ⟨e0 + minExp * period, hExpGe, q0 + a * 2 ^ e0 * w, ?_⟩
  calc a * 2 ^ (e0 + minExp * period) + b
      = a * (2 ^ e0 * (2 ^ period) ^ minExp) + b := by
          rw [pow_add 2 e0 (minExp * period), mul_comm minExp period, pow_mul 2 period minExp]
    _ = (a * 2 ^ e0 + b) + 3 ^ k * (a * 2 ^ e0 * w) := by rw [hw]; ring
    _ = 3 ^ k * (q0 + a * 2 ^ e0 * w) := by rw [hq0]; ring

/-- **Two-Sided `3`-Adic Linear Congruence Solver for `2^exp` Within One Period `2 * 3^(k - 1)`**:
Whenever `a % 3 ≠ 0` and `b % 3 ≠ 0`, for every `k ≥ 1` and every `minExp : ℕ` there exists
`exp : ℕ` satisfying both `minExp ≤ exp` and `exp < minExp + 2 * 3 ^ (k - 1)` such that
`3 ^ k ∣ a * 2 ^ exp + b`. -/
theorem exists_twoSided_pow_two_linear_mod_three_pow
    {a b : ℕ} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    ∀ (k minExp : ℕ), 1 ≤ k →
      ∃ exp : ℕ, minExp ≤ exp ∧ exp < minExp + 2 * 3 ^ (k - 1) ∧ 3 ^ k ∣ a * 2 ^ exp + b := by
  intro k minExp hk
  rcases exists_large_pow_two_linear_mod_three_pow ha hb k minExp hk with
    ⟨rawExp, hRawGe, hRawDvd⟩
  rcases pow_two_totient_three_pow k hk with ⟨u, _, huEq⟩
  let period : ℕ := 2 * 3 ^ (k - 1)
  have hPeriodPos : 0 < period := by
    dsimp [period]
    have hPowPos : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  let exp : ℕ := minExp + (rawExp - minExp) % period
  let quot : ℕ := (rawExp - minExp) / period
  have hModLt : (rawExp - minExp) % period < period := Nat.mod_lt _ hPeriodPos
  have hDivMod : period * quot + (rawExp - minExp) % period = rawExp - minExp :=
    Nat.div_add_mod (rawExp - minExp) period
  have hRawSplit : rawExp = exp + period * quot := by
    dsimp [exp]; omega
  have hPowPeriod : ∀ s : ℕ, ∃ w : ℕ, (2 ^ period) ^ s = 1 + 3 ^ k * w := by
    intro s
    induction s with
    | zero => exact ⟨0, by simp⟩
    | succ r ih =>
        rcases ih with ⟨w, hw⟩
        rw [pow_succ, hw, huEq]
        exact ⟨w + u + 3 ^ k * w * u, by ring⟩
  rcases hPowPeriod quot with ⟨w, hw⟩
  have hLinearSplit :
      a * 2 ^ rawExp + b = (a * 2 ^ exp + b) + 3 ^ k * (a * 2 ^ exp * w) := by
    calc a * 2 ^ rawExp + b
        = a * (2 ^ exp * (2 ^ period) ^ quot) + b := by
            rw [hRawSplit, pow_add 2 exp (period * quot), pow_mul 2 period quot]
      _ = (a * 2 ^ exp + b) + 3 ^ k * (a * 2 ^ exp * w) := by rw [hw]; ring
  have hTailDvd : 3 ^ k ∣ 3 ^ k * (a * 2 ^ exp * w) := dvd_mul_right _ _
  have hExpDvd : 3 ^ k ∣ a * 2 ^ exp + b :=
    (Nat.dvd_add_left hTailDvd).mp (hLinearSplit ▸ hRawDvd)
  exact ⟨exp, by dsimp [exp]; omega, by dsimp [exp, period] at *; omega, hExpDvd⟩

/-! ## Section 2: Formalization and Dual-Polarity Disproof of Chang's Open Problem 5.9 Eq. (16) -/

/-- Set of burst-ending times `t < stopStep` in the Syracuse orbit of `n`. -/
def orbitBurstEndSteps (n stopStep : ℕ) : Finset ℕ :=
  (Finset.range stopStep).filter (fun t => isBurstEndingStep n t = true)

/-- Dominant `n_t ≡ 1 (mod 8)` burst-ending times `t < stopStep` (`arXiv:2603.25753v1`, §5.9). -/
def dominantModThirtyTwoBurstEnds (n stopStep : ℕ) : Finset ℕ :=
  (orbitBurstEndSteps n stopStep).filter (fun t => syracuseOrbit n t % 8 = 1)

/-- Subset of dominant burst-ending times landing in `n_t ≡ 9 (mod 32)` (bit `4` equal to `0`). -/
def longGapNineModThirtyTwoBurstEnds (n stopStep : ℕ) : Finset ℕ :=
  (dominantModThirtyTwoBurstEnds n stopStep).filter (fun t => syracuseOrbit n t % 32 = 9)

/-- Exact cross-multiplied statement of Edward Y. Chang's March 2026 One-Bit Orbit-Mixing Open
Problem (`arXiv:2603.25753v1`, §5.9 Open Problem Eq. 16): there exists a rational margin
`δ = numDelta / denDelta < 1 / 2` (`2 * numDelta < denDelta`) such that every convergent odd
starting integer `n > 2 ^ 68` with at least one dominant burst-ending step satisfies
`|#longGapNine / #dominant - 1/2| ≤ numDelta / denDelta`. -/
def ChangOneBitBurstEndBalanceStatement : Prop :=
  ∃ (numDelta denDelta : ℕ), 2 * numDelta < denDelta ∧
    ∀ (n stopStep : ℕ),
      2 ^ 68 < n →
      n % 2 = 1 →
      syracuseOrbit n stopStep = 1 →
      (∀ t < stopStep, 1 < syracuseOrbit n t) →
      1 ≤ (dominantModThirtyTwoBurstEnds n stopStep).card →
      denDelta * (dominantModThirtyTwoBurstEnds n stopStep).card ≤
        2 * denDelta * (longGapNineModThirtyTwoBurstEnds n stopStep).card +
          2 * numDelta * (dominantModThirtyTwoBurstEnds n stopStep).card ∧
      2 * denDelta * (longGapNineModThirtyTwoBurstEnds n stopStep).card ≤
        (denDelta + 2 * numDelta) * (dominantModThirtyTwoBurstEnds n stopStep).card

/-- **Polarity-Zero Counterexample Family (`100%` in `25 mod 32`, Ratio `0 / m = 0`)**:
For every lower bound `minStart` on `n₀` and every lower bound `minBurstEnds` on the number of
burst-ending times, there exists an odd integer `n > minStart` whose Syracuse orbit reaches `1` at
first hitting time `stopStep = 2 * m + 1`, has `m ≥ max 1 minBurstEnds` burst-ending times, all in
the dominant `1 (mod 8)` class and **all congruent to `25 (mod 32)`** (`longGapNine = ∅`). -/
theorem exists_convergent_all_twentyFive_burstEnd_orbit
    (minStart minBurstEnds : ℕ) :
    ∃ (n stopStep : ℕ),
      minStart < n ∧
      n % 2 = 1 ∧
      syracuseOrbit n stopStep = 1 ∧
      (∀ t < stopStep, 1 < syracuseOrbit n t) ∧
      minBurstEnds ≤ (dominantModThirtyTwoBurstEnds n stopStep).card ∧
      1 ≤ (dominantModThirtyTwoBurstEnds n stopStep).card ∧
      orbitBurstEndSteps n stopStep = dominantModThirtyTwoBurstEnds n stopStep ∧
      longGapNineModThirtyTwoBurstEnds n stopStep = ∅ := by
  obtain ⟨m, hm1, hmBurst, hmStart⟩ :
      ∃ m : ℕ, 1 ≤ m ∧ minBurstEnds ≤ m ∧ minStart + 1 ≤ m :=
    ⟨max 1 (max minBurstEnds (minStart + 1)), le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  rcases exists_twoSided_pow_two_linear_mod_three_pow (a := 1) (b := 5) (by decide) (by decide)
      (2 * m + 1) (max (4 * m + 4) (2 * 3 ^ (2 * m))) (by omega) with
    ⟨expA, hExpGeMax, _hExpLt, cPrime, hcPrime⟩
  have hExpGe : 4 * m + 4 ≤ expA := le_trans (le_max_left _ _) hExpGeMax
  rw [one_mul] at hcPrime
  have hcPrimePos : 1 ≤ cPrime := by
    rcases Nat.eq_zero_or_pos cPrime with rfl | hPos
    · simp at hcPrime
    · exact hPos
  obtain ⟨evenNode, hEvenNodeDef⟩ :
      ∃ f : ℕ → ℕ, ∀ i : ℕ, f i = 4 * 8 ^ (m - i) * 9 ^ i * cPrime - 7 :=
    ⟨fun i => 4 * 8 ^ (m - i) * 9 ^ i * cPrime - 7, fun _ => rfl⟩
  have hTwoBlock : ∀ i < m,
      evenNode i % 32 = 25 ∧
      1 < syracuseOrbit (evenNode 0) (2 * i) ∧
      1 < syracuseOrbit (evenNode 0) (2 * i + 1) ∧
      isBurstEndingStep (evenNode 0) (2 * i) = true ∧
      isBurstEndingStep (evenNode 0) (2 * i + 1) = false ∧
      syracuseOrbit (evenNode 0) (2 * i) = evenNode i ∧
      syracuseStep (syracuseOrbit (evenNode 0) (2 * i + 1)) = evenNode (i + 1) := by
    have hTrack : ∀ i ≤ m, syracuseOrbit (evenNode 0) (2 * i) = evenNode i := by
      intro i hi
      induction i with
      | zero => simp
      | succ j ih =>
          have hjLt : j < m := by omega
          have hPrev := ih (by omega)
          have hTwoIdx : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
          rw [hTwoIdx, syracuseOrbit_succ, syracuseOrbit_succ, hPrev]
          obtain ⟨blockB, hBlockBDef⟩ :
              ∃ b : ℕ, b = 8 ^ (m - (j + 1)) * 9 ^ j * cPrime := ⟨_, rfl⟩
          have hBlockPos : 1 ≤ blockB := by
            rw [hBlockBDef]
            have hA : 1 ≤ 8 ^ (m - (j + 1)) := Nat.one_le_pow _ _ (by decide)
            have hB : 1 ≤ 9 ^ j := Nat.one_le_pow _ _ (by decide)
            exact Nat.mul_pos (Nat.mul_pos hA hB) hcPrimePos
          have hEightSplit : 8 ^ (m - j) = 8 * 8 ^ (m - (j + 1)) := by
            have hSub : m - j = (m - (j + 1)) + 1 := by omega
            rw [hSub, pow_succ']
          have hNodeJ : evenNode j = 32 * blockB - 7 := by
            rw [hEvenNodeDef, hBlockBDef]
            have hF : 4 * 8 ^ (m - j) * 9 ^ j * cPrime =
                32 * (8 ^ (m - (j + 1)) * 9 ^ j * cPrime) := by
              rw [hEightSplit]; ring
            rw [hF]
          have hNodeNext : evenNode (j + 1) = 36 * blockB - 7 := by
            rw [hEvenNodeDef, hBlockBDef]
            have hF : 4 * 8 ^ (m - (j + 1)) * 9 ^ (j + 1) * cPrime =
                36 * (8 ^ (m - (j + 1)) * 9 ^ j * cPrime) := by
              rw [pow_succ']; ring
            rw [hF]
          obtain ⟨midVal, hMidDef⟩ : ∃ v : ℕ, v = 24 * blockB - 5 := ⟨_, rfl⟩
          have hStep1Prod : 2 ^ 2 * midVal = 3 * evenNode j + 1 := by
            rw [hNodeJ, hMidDef]; omega
          have hMidOdd : midVal % 2 = 1 := by rw [hMidDef]; omega
          rw [(syracuseHalving_and_step_eq hStep1Prod hMidOdd).2]
          have hStep2Prod : 2 ^ 1 * evenNode (j + 1) = 3 * midVal + 1 := by
            rw [hNodeNext, hMidDef]; omega
          have hNextOdd : evenNode (j + 1) % 2 = 1 := by
            rw [hNodeNext]; omega
          exact (syracuseHalving_and_step_eq hStep2Prod hNextOdd).2
    intro i hiLt
    have hOrb0 := hTrack i (by omega)
    obtain ⟨blockB, hBlockBDef⟩ :
        ∃ b : ℕ, b = 8 ^ (m - (i + 1)) * 9 ^ i * cPrime := ⟨_, rfl⟩
    have hBlockPos : 1 ≤ blockB := by
      rw [hBlockBDef]
      have hA : 1 ≤ 8 ^ (m - (i + 1)) := Nat.one_le_pow _ _ (by decide)
      have hB : 1 ≤ 9 ^ i := Nat.one_le_pow _ _ (by decide)
      exact Nat.mul_pos (Nat.mul_pos hA hB) hcPrimePos
    have hEightSplit : 8 ^ (m - i) = 8 * 8 ^ (m - (i + 1)) := by
      have hSub : m - i = (m - (i + 1)) + 1 := by omega
      rw [hSub, pow_succ']
    have hNodeI : evenNode i = 32 * blockB - 7 := by
      rw [hEvenNodeDef, hBlockBDef]
      have hF : 4 * 8 ^ (m - i) * 9 ^ i * cPrime =
          32 * (8 ^ (m - (i + 1)) * 9 ^ i * cPrime) := by
        rw [hEightSplit]; ring
      rw [hF]
    have hNodeNext : evenNode (i + 1) = 36 * blockB - 7 := by
      rw [hEvenNodeDef, hBlockBDef]
      have hF : 4 * 8 ^ (m - (i + 1)) * 9 ^ (i + 1) * cPrime =
          36 * (8 ^ (m - (i + 1)) * 9 ^ i * cPrime) := by
        rw [pow_succ']; ring
      rw [hF]
    obtain ⟨midVal, hMidDef⟩ : ∃ v : ℕ, v = 24 * blockB - 5 := ⟨_, rfl⟩
    have hStep1Prod : 2 ^ 2 * midVal = 3 * evenNode i + 1 := by
      rw [hNodeI, hMidDef]; omega
    have hMidOdd : midVal % 2 = 1 := by rw [hMidDef]; omega
    have hMidMod4 : midVal % 4 = 3 := by rw [hMidDef]; omega
    have hOrb1 : syracuseOrbit (evenNode 0) (2 * i + 1) = midVal := by
      rw [syracuseOrbit_succ, hOrb0]
      exact (syracuseHalving_and_step_eq hStep1Prod hMidOdd).2
    have hStep2Prod : 2 ^ 1 * evenNode (i + 1) = 3 * midVal + 1 := by
      rw [hNodeNext, hMidDef]; omega
    have hNextOdd : evenNode (i + 1) % 2 = 1 := by rw [hNodeNext]; omega
    have hOrb2Step : syracuseStep midVal = evenNode (i + 1) :=
      (syracuseHalving_and_step_eq hStep2Prod hNextOdd).2
    refine ⟨by rw [hNodeI]; omega, ?_, ?_, ?_, ?_, hOrb0, ?_⟩
    · rw [hOrb0, hNodeI]; omega
    · rw [hOrb1, hMidDef]; omega
    · unfold isBurstEndingStep
      rw [hOrb0, hOrb1, Bool.and_eq_true]
      exact ⟨(isBurstOdd_iff_mod_four (by rw [hNodeI]; omega)).mpr (by rw [hNodeI]; omega),
        (isGapOdd_iff_mod_four hMidOdd).mpr hMidMod4⟩
    · unfold isBurstEndingStep
      rw [hOrb1, Bool.and_eq_false_iff]
      left
      apply Bool.eq_false_iff.mpr
      intro hTrue
      have h1 := (isBurstOdd_iff_mod_four hMidOdd).mp hTrue
      omega
    · rw [hOrb1]; exact hOrb2Step
  have hAt2M : syracuseOrbit (evenNode 0) (2 * m) = evenNode m := by
    have hPred := hTwoBlock (m - 1) (by omega)
    have hIdx : 2 * m = (2 * (m - 1) + 1) + 1 := by omega
    have hSucc : m - 1 + 1 = m := by omega
    rw [hIdx, syracuseOrbit_succ, hPred.2.2.2.2.2.2, hSucc]
  have hNinePow : 9 ^ m = 3 ^ (2 * m) := by
    calc 9 ^ m = (3 ^ 2) ^ m := by norm_num
      _ = 3 ^ (2 * m) := (pow_mul 3 2 m).symm
  obtain ⟨tailM, hTailMDef⟩ : ∃ tm : ℕ, tm = 9 ^ m * cPrime := ⟨_, rfl⟩
  have hTailMGe : 9 ≤ tailM := by
    rw [hTailMDef]
    have h9 : 9 ≤ 9 ^ m := by
      calc 9 = 9 ^ 1 := by norm_num
        _ ≤ 9 ^ m := Nat.pow_le_pow_right (by decide) hm1
    calc 9 = 9 * 1 := by norm_num
      _ ≤ 9 ^ m * cPrime := Nat.mul_le_mul h9 hcPrimePos
  have hNodeM : evenNode m = 4 * tailM - 7 := by
    rw [hEvenNodeDef, hTailMDef]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hAssoc : 4 * 9 ^ m * cPrime = 4 * (9 ^ m * cPrime) := by ring
    rw [hAssoc]
  have hTerminalProd : 2 ^ (expA + 2) * 1 = 3 * evenNode m + 1 := by
    rw [hNodeM]
    have hSub : 3 * (4 * tailM - 7) + 1 = 12 * tailM - 20 := by omega
    rw [hSub, hTailMDef, hNinePow]
    have hThreePow : 12 * (3 ^ (2 * m) * cPrime) = 4 * (3 ^ (2 * m + 1) * cPrime) := by
      rw [pow_succ']; ring
    rw [hThreePow, ← hcPrime, pow_add 2 expA 2]
    have hR : 2 ^ expA * 2 ^ 2 * 1 = 4 * 2 ^ expA := by ring
    rw [hR]
    omega
  have hReach1 : syracuseOrbit (evenNode 0) (2 * m + 1) = 1 := by
    rw [syracuseOrbit_succ, hAt2M]
    exact (syracuseHalving_and_step_eq hTerminalProd (by decide)).2
  have hNotBurstEnd2M : isBurstEndingStep (evenNode 0) (2 * m) = false := by
    unfold isBurstEndingStep
    rw [hReach1, Bool.and_eq_false_iff]
    right
    unfold isGapOdd
    rw [syracuseHalving_one]
    decide
  have hBurstSetEq :
      orbitBurstEndSteps (evenNode 0) (2 * m + 1) =
        (Finset.range m).image (fun i => 2 * i) := by
    ext t
    simp only [orbitBurstEndSteps, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨htLt, hEnd⟩
      by_cases ht2M : t = 2 * m
      · rw [ht2M, hNotBurstEnd2M] at hEnd; cases hEnd
      · have hiLt : t / 2 < m := by omega
        have hBlk := hTwoBlock (t / 2) hiLt
        have hRem : t = 2 * (t / 2) ∨ t = 2 * (t / 2) + 1 := by omega
        rcases hRem with h0 | h1
        · exact ⟨t / 2, hiLt, h0.symm⟩
        · rw [h1, hBlk.2.2.2.2.1] at hEnd; cases hEnd
    · rintro ⟨i, hiLt, rfl⟩
      exact ⟨by omega, (hTwoBlock i hiLt).2.2.2.1⟩
  have hDomEqBurst :
      dominantModThirtyTwoBurstEnds (evenNode 0) (2 * m + 1) =
        orbitBurstEndSteps (evenNode 0) (2 * m + 1) := by
    ext t
    simp only [dominantModThirtyTwoBurstEnds, Finset.mem_filter, and_iff_left_iff_imp]
    intro htMem
    rw [hBurstSetEq] at htMem
    rcases Finset.mem_image.mp htMem with ⟨i, hiRange, rfl⟩
    have hBlk := hTwoBlock i (Finset.mem_range.mp hiRange)
    rw [hBlk.2.2.2.2.2.1]
    have hMod32 := hBlk.1
    omega
  have hLongEmpty :
      longGapNineModThirtyTwoBurstEnds (evenNode 0) (2 * m + 1) = ∅ := by
    ext t
    simp only [longGapNineModThirtyTwoBurstEnds, Finset.mem_filter, Finset.notMem_empty,
      iff_false, not_and]
    intro htMem
    rw [hDomEqBurst, hBurstSetEq] at htMem
    rcases Finset.mem_image.mp htMem with ⟨i, hiRange, rfl⟩
    have hBlk := hTwoBlock i (Finset.mem_range.mp hiRange)
    rw [hBlk.2.2.2.2.2.1]
    have hMod32 := hBlk.1
    omega
  have hCardDom :
      (dominantModThirtyTwoBurstEnds (evenNode 0) (2 * m + 1)).card = m := by
    rw [hDomEqBurst, hBurstSetEq,
      Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  refine ⟨evenNode 0, 2 * m + 1, ?_, ?_, hReach1, ?_, ?_, ?_, hDomEqBurst.symm, hLongEmpty⟩
  · have hPowGt : m < 8 ^ m := by
      have h1 : m < 2 ^ m := Nat.lt_two_pow_self
      have h2 : 2 ^ m ≤ 8 ^ m := Nat.pow_le_pow_left (by decide) m
      omega
    have hN0Eq : evenNode 0 = 4 * (8 ^ m * cPrime) - 7 := by
      rw [hEvenNodeDef]; simp [mul_assoc]
    rw [hN0Eq]
    have hProdGe : minStart + 2 ≤ 8 ^ m * cPrime := by
      have h8m : minStart + 2 ≤ 8 ^ m := by omega
      calc minStart + 2 = (minStart + 2) * 1 := by ring
        _ ≤ 8 ^ m * cPrime := Nat.mul_le_mul h8m hcPrimePos
    omega
  · have hMod32 := (hTwoBlock 0 (by omega)).1
    omega
  · intro t htLt
    by_cases ht2M : t = 2 * m
    · rw [ht2M, hAt2M, hNodeM]
      omega
    · have hiLt : t / 2 < m := by omega
      have hBlk := hTwoBlock (t / 2) hiLt
      have hRem : t = 2 * (t / 2) ∨ t = 2 * (t / 2) + 1 := by omega
      rcases hRem with h0 | h1
      · rw [h0]; exact hBlk.2.1
      · rw [h1]; exact hBlk.2.2.1
  · rw [hCardDom]; exact hmBurst
  · rw [hCardDom]; exact hm1

private lemma sixteen_pow_mod_eleven_eq_twentySeven_pow (k : ℕ) :
    16 ^ k % 11 = 27 ^ k % 11 := by
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [pow_succ, pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod (27 ^ m)]
      rw [Nat.mul_mod (27 ^ m) 16, Nat.mul_mod (27 ^ m) 27]

private lemma nine_threeStep_transition
    {nodeCur nodeNext blockK : ℕ}
    (hBlockGe : 16 ≤ blockK)
    (hCurEq : 11 * nodeCur + 29 = 64 * blockK)
    (hNextEq : 11 * nodeNext + 29 = 108 * blockK) :
    nodeCur % 32 = 9 ∧
      1 < nodeCur ∧
      1 < syracuseStep nodeCur ∧
      1 < syracuseStep (syracuseStep nodeCur) ∧
      syracuseStep (syracuseStep (syracuseStep nodeCur)) = nodeNext ∧
      isBurstOdd nodeCur = true ∧
      isGapOdd (syracuseStep nodeCur) = true ∧
      isBurstOdd (syracuseStep nodeCur) = false ∧
      isBurstOdd (syracuseStep (syracuseStep nodeCur)) = false := by
  have hMod32 : nodeCur % 32 = 9 := by omega
  obtain ⟨midOne, hMidOneDef⟩ : ∃ m1 : ℕ, m1 = (3 * nodeCur + 1) / 4 := ⟨_, rfl⟩
  have hElevenMidOne : 11 * midOne = 48 * blockK - 19 := by rw [hMidOneDef]; omega
  have hStep1Prod : 2 ^ 2 * midOne = 3 * nodeCur + 1 := by rw [hMidOneDef]; omega
  have hMidOneOdd : midOne % 2 = 1 := by omega
  have hMidOneMod4 : midOne % 4 = 3 := by omega
  have hStep1 : syracuseStep nodeCur = midOne :=
    (syracuseHalving_and_step_eq hStep1Prod hMidOneOdd).2
  obtain ⟨midTwo, hMidTwoDef⟩ : ∃ m2 : ℕ, m2 = (3 * midOne + 1) / 2 := ⟨_, rfl⟩
  have hElevenMidTwo : 11 * midTwo = 72 * blockK - 23 := by rw [hMidTwoDef]; omega
  have hStep2Prod : 2 ^ 1 * midTwo = 3 * midOne + 1 := by rw [hMidTwoDef]; omega
  have hMidTwoOdd : midTwo % 2 = 1 := by omega
  have hMidTwoMod4 : midTwo % 4 = 3 := by omega
  have hStep2 : syracuseStep midOne = midTwo :=
    (syracuseHalving_and_step_eq hStep2Prod hMidTwoOdd).2
  have hStep3Prod : 2 ^ 1 * nodeNext = 3 * midTwo + 1 := by omega
  have hNextOdd : nodeNext % 2 = 1 := by omega
  have hStep3 : syracuseStep midTwo = nodeNext :=
    (syracuseHalving_and_step_eq hStep3Prod hNextOdd).2
  refine ⟨hMod32, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hStep1]; omega
  · rw [hStep1, hStep2]; omega
  · rw [hStep1, hStep2, hStep3]
  · exact (isBurstOdd_iff_mod_four (by omega)).mpr (by omega)
  · rw [hStep1]; exact (isGapOdd_iff_mod_four hMidOneOdd).mpr hMidOneMod4
  · rw [hStep1]
    apply Bool.eq_false_iff.mpr
    intro hTrue
    have h1 := (isBurstOdd_iff_mod_four hMidOneOdd).mp hTrue
    omega
  · rw [hStep1, hStep2]
    apply Bool.eq_false_iff.mpr
    intro hTrue
    have h1 := (isBurstOdd_iff_mod_four hMidTwoOdd).mp hTrue
    omega

/-- **Polarity-One Counterexample Family (`100%` in `9 mod 32`, Ratio `m / m = 1`)**:
For every lower bound `minStart` on `n₀` and every lower bound `minBurstEnds` on the number of
burst-ending times, there exists an odd integer `n > minStart` whose Syracuse orbit reaches `1` at
first hitting time `stopStep = 3 * m + 1`, has `m ≥ max 1 minBurstEnds` burst-ending times, all in
the dominant `1 (mod 8)` class and **all congruent to `9 (mod 32)`**. -/
theorem exists_convergent_all_nine_burstEnd_orbit
    (minStart minBurstEnds : ℕ) :
    ∃ (n stopStep : ℕ),
      minStart < n ∧
      n % 2 = 1 ∧
      syracuseOrbit n stopStep = 1 ∧
      (∀ t < stopStep, 1 < syracuseOrbit n t) ∧
      minBurstEnds ≤ (dominantModThirtyTwoBurstEnds n stopStep).card ∧
      1 ≤ (dominantModThirtyTwoBurstEnds n stopStep).card ∧
      orbitBurstEndSteps n stopStep = dominantModThirtyTwoBurstEnds n stopStep ∧
      longGapNineModThirtyTwoBurstEnds n stopStep =
        dominantModThirtyTwoBurstEnds n stopStep := by
  obtain ⟨m, hm1, hmBurst, hmStart⟩ :
      ∃ m : ℕ, 1 ≤ m ∧ minBurstEnds ≤ m ∧ minStart + 1 ≤ m :=
    ⟨max 1 (max minBurstEnds (minStart + 1)), le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  rcases exists_twoSided_pow_two_linear_mod_three_pow (a := 11) (b := 19) (by decide) (by decide)
      (3 * m + 1) (max (6 * m + 8) (2 * 3 ^ (3 * m))) (by omega) with
    ⟨expA, hExpGeMax, _hExpLt, dPrime, hdPrime⟩
  have hExpGe : 6 * m + 8 ≤ expA := le_trans (le_max_left _ _) hExpGeMax
  have hdPrimeGe : 16 ≤ dPrime := by
    have hPowCmp : 16 * 3 ^ (3 * m + 1) < 11 * 2 ^ expA + 19 := by
      have hTwoLower : 2 ^ (6 * m + 8) ≤ 2 ^ expA := Nat.pow_le_pow_right (by decide) hExpGe
      have hSplitPow : 2 ^ (6 * m + 8) = 256 * 4 ^ (3 * m) := by
        have hEq : 6 * m + 8 = 8 + 2 * (3 * m) := by omega
        rw [hEq, pow_add, pow_mul]
        norm_num
      have hThreePow : 3 ^ (3 * m + 1) = 3 * 3 ^ (3 * m) := pow_succ' 3 (3 * m)
      have hThreeLeFour : 3 ^ (3 * m) ≤ 4 ^ (3 * m) := Nat.pow_le_pow_left (by decide) (3 * m)
      rw [hSplitPow] at hTwoLower
      rw [hThreePow]
      omega
    rw [hdPrime] at hPowCmp
    by_contra hLt16
    have hdLe15 : dPrime ≤ 15 := by omega
    have hMulLe : 3 ^ (3 * m + 1) * dPrime ≤ 3 ^ (3 * m + 1) * 15 :=
      Nat.mul_le_mul_left _ hdLe15
    omega
  have hTwentySevenPow : 27 ^ m = 3 ^ (3 * m) := by
    calc 27 ^ m = (3 ^ 3) ^ m := by norm_num
      _ = 3 ^ (3 * m) := (pow_mul 3 3 m).symm
  have hBaseMod11 : (4 * 27 ^ m * dPrime) % 11 = 7 := by
    have h3 : 3 * (4 * 27 ^ m * dPrime) = 4 * (3 ^ (3 * m + 1) * dPrime) := by
      rw [hTwentySevenPow, pow_succ']; ring
    have hRHS : (4 * (3 ^ (3 * m + 1) * dPrime)) % 11 = 10 := by
      rw [← hdPrime]
      have hF : 4 * (11 * 2 ^ expA + 19) = 11 * (4 * 2 ^ expA + 6) + 10 := by ring
      rw [hF]; omega
    rw [← h3] at hRHS
    omega
  have hNodeMod11 : ∀ i ≤ m, (4 * 16 ^ (m - i) * 27 ^ i * dPrime) % 11 = 7 := by
    intro i hi
    have hEqMod :
        (4 * 16 ^ (m - i) * 27 ^ i * dPrime) % 11 = (4 * 27 ^ m * dPrime) % 11 := by
      have hSplitM : 27 ^ m = 27 ^ (m - i) * 27 ^ i := by
        have hAdd : m = (m - i) + i := by omega
        nth_rw 1 [hAdd]; exact pow_add 27 (m - i) i
      rw [hSplitM]
      have h16 := sixteen_pow_mod_eleven_eq_twentySeven_pow (m - i)
      calc (4 * 16 ^ (m - i) * 27 ^ i * dPrime) % 11
          = ((16 ^ (m - i) % 11) * ((4 * 27 ^ i * dPrime) % 11)) % 11 := by
              have hR : 4 * 16 ^ (m - i) * 27 ^ i * dPrime =
                  16 ^ (m - i) * (4 * 27 ^ i * dPrime) := by ring
              rw [hR, Nat.mul_mod]
        _ = ((27 ^ (m - i) % 11) * ((4 * 27 ^ i * dPrime) % 11)) % 11 := by rw [h16]
        _ = (4 * (27 ^ (m - i) * 27 ^ i) * dPrime) % 11 := by
              rw [← Nat.mul_mod]
              have hR : 27 ^ (m - i) * (4 * 27 ^ i * dPrime) =
                  4 * (27 ^ (m - i) * 27 ^ i) * dPrime := by ring
              rw [hR]
    rw [hEqMod, hBaseMod11]
  obtain ⟨nodeVal, hNodeDef⟩ :
      ∃ f : ℕ → ℕ, ∀ i : ℕ, f i = (4 * 16 ^ (m - i) * 27 ^ i * dPrime - 29) / 11 :=
    ⟨fun i => (4 * 16 ^ (m - i) * 27 ^ i * dPrime - 29) / 11, fun _ => rfl⟩
  have hNodeEq : ∀ i ≤ m, 11 * nodeVal i + 29 = 4 * 16 ^ (m - i) * 27 ^ i * dPrime := by
    intro i hi
    have hMod := hNodeMod11 i hi
    have hGe64 : 64 ≤ 4 * 16 ^ (m - i) * 27 ^ i * dPrime := by
      have hA : 1 ≤ 16 ^ (m - i) := Nat.one_le_pow _ _ (by decide)
      have hB : 1 ≤ 27 ^ i := Nat.one_le_pow _ _ (by decide)
      calc 64 = 4 * 1 * 1 * 16 := by norm_num
        _ ≤ 4 * 16 ^ (m - i) * 27 ^ i * dPrime :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hA) hB) hdPrimeGe
    rw [hNodeDef]
    omega
  have hStepProps : ∀ i < m,
      nodeVal i % 32 = 9 ∧
      1 < nodeVal i ∧
      1 < syracuseStep (nodeVal i) ∧
      1 < syracuseStep (syracuseStep (nodeVal i)) ∧
      syracuseStep (syracuseStep (syracuseStep (nodeVal i))) = nodeVal (i + 1) ∧
      isBurstOdd (nodeVal i) = true ∧
      isGapOdd (syracuseStep (nodeVal i)) = true ∧
      isBurstOdd (syracuseStep (nodeVal i)) = false ∧
      isBurstOdd (syracuseStep (syracuseStep (nodeVal i))) = false := by
    intro i hiLt
    have hBlockGe : 16 ≤ 16 ^ (m - (i + 1)) * 27 ^ i * dPrime := by
      have hA : 1 ≤ 16 ^ (m - (i + 1)) := Nat.one_le_pow _ _ (by decide)
      have hB : 1 ≤ 27 ^ i := Nat.one_le_pow _ _ (by decide)
      calc 16 = 1 * 1 * 16 := by norm_num
        _ ≤ 16 ^ (m - (i + 1)) * 27 ^ i * dPrime :=
            Nat.mul_le_mul (Nat.mul_le_mul hA hB) hdPrimeGe
    have hCur : 11 * nodeVal i + 29 = 64 * (16 ^ (m - (i + 1)) * 27 ^ i * dPrime) := by
      rw [hNodeEq i (by omega)]
      have h16 : 16 ^ (m - i) = 16 * 16 ^ (m - (i + 1)) := by
        have hSub : m - i = (m - (i + 1)) + 1 := by omega
        rw [hSub, pow_succ']
      rw [h16]; ring
    have hNext : 11 * nodeVal (i + 1) + 29 = 108 * (16 ^ (m - (i + 1)) * 27 ^ i * dPrime) := by
      rw [hNodeEq (i + 1) (by omega), pow_succ']; ring
    exact nine_threeStep_transition hBlockGe hCur hNext
  have hTrack : ∀ i ≤ m, syracuseOrbit (nodeVal 0) (3 * i) = nodeVal i := by
    intro i hi
    induction i with
    | zero => simp
    | succ j ih =>
        have hPrev := ih (by omega)
        have hIdx : 3 * (j + 1) = ((3 * j + 1) + 1) + 1 := by omega
        rw [hIdx, syracuseOrbit_succ, syracuseOrbit_succ, syracuseOrbit_succ, hPrev]
        exact (hStepProps j (by omega)).2.2.2.2.1
  have hThreeBlock : ∀ i < m,
      nodeVal i % 32 = 9 ∧
      1 < syracuseOrbit (nodeVal 0) (3 * i) ∧
      1 < syracuseOrbit (nodeVal 0) (3 * i + 1) ∧
      1 < syracuseOrbit (nodeVal 0) (3 * i + 2) ∧
      isBurstEndingStep (nodeVal 0) (3 * i) = true ∧
      isBurstEndingStep (nodeVal 0) (3 * i + 1) = false ∧
      isBurstEndingStep (nodeVal 0) (3 * i + 2) = false ∧
      syracuseOrbit (nodeVal 0) (3 * i) = nodeVal i ∧
      syracuseStep (syracuseOrbit (nodeVal 0) (3 * i + 2)) = nodeVal (i + 1) := by
    intro i hiLt
    have hP := hStepProps i hiLt
    have hOrb0 := hTrack i (by omega)
    have hOrb1 : syracuseOrbit (nodeVal 0) (3 * i + 1) = syracuseStep (nodeVal i) := by
      rw [syracuseOrbit_succ, hOrb0]
    have hOrb2 : syracuseOrbit (nodeVal 0) (3 * i + 2) =
        syracuseStep (syracuseStep (nodeVal i)) := by
      have hIdx : 3 * i + 2 = (3 * i + 1) + 1 := by omega
      rw [hIdx, syracuseOrbit_succ, hOrb1]
    refine ⟨hP.1, by rw [hOrb0]; exact hP.2.1, by rw [hOrb1]; exact hP.2.2.1,
      by rw [hOrb2]; exact hP.2.2.2.1, ?_, ?_, ?_, hOrb0,
      by rw [hOrb2]; exact hP.2.2.2.2.1⟩
    · unfold isBurstEndingStep
      rw [hOrb0, hOrb1, Bool.and_eq_true]
      exact ⟨hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1⟩
    · unfold isBurstEndingStep
      rw [hOrb1, hP.2.2.2.2.2.2.2.1]; rfl
    · unfold isBurstEndingStep
      rw [hOrb2, hP.2.2.2.2.2.2.2.2]; rfl
  have hAt3M : syracuseOrbit (nodeVal 0) (3 * m) = nodeVal m := by
    have hPred := hThreeBlock (m - 1) (by omega)
    have hIdx : 3 * m = (3 * (m - 1) + 2) + 1 := by omega
    have hSucc : m - 1 + 1 = m := by omega
    rw [hIdx, syracuseOrbit_succ, hPred.2.2.2.2.2.2.2.2, hSucc]
  have hNmEq := hNodeEq m (le_refl m)
  simp only [Nat.sub_self, pow_zero, mul_one] at hNmEq
  have hTerminalProd : 2 ^ (expA + 2) * 1 = 3 * nodeVal m + 1 := by
    have hElevenLhs : 11 * (2 ^ (expA + 2) * 1) = 11 * (3 * nodeVal m + 1) := by
      have hR : 11 * (3 * nodeVal m + 1) = 3 * (11 * nodeVal m + 29) - 76 := by omega
      rw [hR, hNmEq, hTwentySevenPow]
      have h3 : 3 * (4 * 3 ^ (3 * m) * dPrime) = 4 * (3 ^ (3 * m + 1) * dPrime) := by
        rw [pow_succ']; ring
      rw [h3, ← hdPrime, pow_add 2 expA 2]
      have hR2 : 11 * (2 ^ expA * 2 ^ 2 * 1) = 44 * 2 ^ expA := by ring
      rw [hR2]
      omega
    omega
  have hReach1 : syracuseOrbit (nodeVal 0) (3 * m + 1) = 1 := by
    rw [syracuseOrbit_succ, hAt3M]
    exact (syracuseHalving_and_step_eq hTerminalProd (by decide)).2
  have hNotBurstEnd3M : isBurstEndingStep (nodeVal 0) (3 * m) = false := by
    unfold isBurstEndingStep
    rw [hReach1, Bool.and_eq_false_iff]
    right
    unfold isGapOdd
    rw [syracuseHalving_one]
    decide
  have hBurstSetEq :
      orbitBurstEndSteps (nodeVal 0) (3 * m + 1) =
        (Finset.range m).image (fun i => 3 * i) := by
    ext t
    simp only [orbitBurstEndSteps, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨htLt, hEnd⟩
      by_cases ht3M : t = 3 * m
      · rw [ht3M, hNotBurstEnd3M] at hEnd; cases hEnd
      · have hiLt : t / 3 < m := by omega
        have hBlk := hThreeBlock (t / 3) hiLt
        have hRem : t = 3 * (t / 3) ∨ t = 3 * (t / 3) + 1 ∨ t = 3 * (t / 3) + 2 := by omega
        rcases hRem with h0 | h1 | h2
        · exact ⟨t / 3, hiLt, h0.symm⟩
        · rw [h1, hBlk.2.2.2.2.2.1] at hEnd; cases hEnd
        · rw [h2, hBlk.2.2.2.2.2.2.1] at hEnd; cases hEnd
    · rintro ⟨i, hiLt, rfl⟩
      exact ⟨by omega, (hThreeBlock i hiLt).2.2.2.2.1⟩
  have hDomEqBurst :
      dominantModThirtyTwoBurstEnds (nodeVal 0) (3 * m + 1) =
        orbitBurstEndSteps (nodeVal 0) (3 * m + 1) := by
    ext t
    simp only [dominantModThirtyTwoBurstEnds, Finset.mem_filter, and_iff_left_iff_imp]
    intro htMem
    rw [hBurstSetEq] at htMem
    rcases Finset.mem_image.mp htMem with ⟨i, hiRange, rfl⟩
    have hBlk := hThreeBlock i (Finset.mem_range.mp hiRange)
    rw [hBlk.2.2.2.2.2.2.2.1]
    have hMod32 := hBlk.1
    omega
  have hLongEqDom :
      longGapNineModThirtyTwoBurstEnds (nodeVal 0) (3 * m + 1) =
        dominantModThirtyTwoBurstEnds (nodeVal 0) (3 * m + 1) := by
    ext t
    simp only [longGapNineModThirtyTwoBurstEnds, Finset.mem_filter, and_iff_left_iff_imp]
    intro htMem
    rw [hDomEqBurst, hBurstSetEq] at htMem
    rcases Finset.mem_image.mp htMem with ⟨i, hiRange, rfl⟩
    have hBlk := hThreeBlock i (Finset.mem_range.mp hiRange)
    rw [hBlk.2.2.2.2.2.2.2.1]
    exact hBlk.1
  have hCardDom :
      (dominantModThirtyTwoBurstEnds (nodeVal 0) (3 * m + 1)).card = m := by
    rw [hDomEqBurst, hBurstSetEq,
      Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  refine ⟨nodeVal 0, 3 * m + 1, ?_, ?_, hReach1, ?_, ?_, ?_, hDomEqBurst.symm, hLongEqDom⟩
  · have hN0 := hNodeEq 0 (by omega)
    simp only [Nat.sub_zero, pow_zero, mul_one] at hN0
    have hPowGt : m < 16 ^ m := by
      have h1 : m < 2 ^ m := Nat.lt_two_pow_self
      have h2 : 2 ^ m ≤ 16 ^ m := Nat.pow_le_pow_left (by decide) m
      omega
    have hProdGe : 64 * (minStart + 2) ≤ 4 * 16 ^ m * dPrime := by
      have h16m : minStart + 2 ≤ 16 ^ m := by omega
      calc 64 * (minStart + 2) = 4 * (minStart + 2) * 16 := by ring
        _ ≤ 4 * 16 ^ m * dPrime := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h16m) hdPrimeGe
    omega
  · have hMod32 := (hThreeBlock 0 (by omega)).1
    omega
  · intro t htLt
    by_cases ht3M : t = 3 * m
    · rw [ht3M, hAt3M]
      have h27 : 1 ≤ 27 ^ m := Nat.one_le_pow _ _ (by decide)
      have hProd64 : 64 ≤ 4 * 27 ^ m * dPrime := by
        calc 64 = 4 * 1 * 16 := by norm_num
          _ ≤ 4 * 27 ^ m * dPrime := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h27) hdPrimeGe
      omega
    · have hiLt : t / 3 < m := by omega
      have hBlk := hThreeBlock (t / 3) hiLt
      have hRem : t = 3 * (t / 3) ∨ t = 3 * (t / 3) + 1 ∨ t = 3 * (t / 3) + 2 := by omega
      rcases hRem with h0 | h1 | h2
      · rw [h0]; exact hBlk.2.1
      · rw [h1]; exact hBlk.2.2.1
      · rw [h2]; exact hBlk.2.2.2.1
  · rw [hCardDom]; exact hmBurst
  · rw [hCardDom]; exact hm1

/-- **Unconditional Refutation of Chang's One-Bit Orbit-Mixing Open Problem
(`arXiv:2603.25753v1`, §5.9 Eq. 16)**:
No margin `δ = numDelta / denDelta < 1 / 2` bounds the dominant mod-`32` bit-`4` discrepancy across
convergent odd starting integers `n > 2 ^ 68` (indeed both extreme ratios `0` and `1` occur for
arbitrarily large `n` and arbitrarily large dominant burst-end counts). -/
theorem not_changOneBitBurstEndBalanceStatement :
    ¬ ChangOneBitBurstEndBalanceStatement := by
  rintro ⟨numDelta, denDelta, hMargin, hAll⟩
  rcases exists_convergent_all_twentyFive_burstEnd_orbit (2 ^ 68) 1 with
    ⟨n, stopStep, hnGt, hnOdd, hReach, hAboveOne, _, hCardPos, _, hEmptyLong⟩
  have hSpec := (hAll n stopStep hnGt hnOdd hReach hAboveOne hCardPos).1
  rw [hEmptyLong, Finset.card_empty, mul_zero, zero_add] at hSpec
  nlinarith

/-! ## Section 3: Exact Valuation-Reserve Repair and Floor-Sustained Diophantine Aperture -/

/-- **Exact Valuation-Reserve Horizon Equivalence for the Full Collatz Conjecture**:
`CollatzConjectureStatement` holds if and only if every odd integer `n > 1` admits a Syracuse
horizon `steps ≥ 1` where cumulative halvings beat the affine remainder:
`3 ^ steps * n + syracuseAffineRemainder n steps < 2 ^ cumulativeHalvings n steps * n`. -/
theorem collatzConjecture_iff_eventualSupercriticalHalvingWindow :
    CollatzConjectureStatement ↔
      ∀ n : ℕ, 1 < n → n % 2 = 1 →
        ∃ steps : ℕ, 1 ≤ steps ∧
          3 ^ steps * n + syracuseAffineRemainder n steps <
            2 ^ cumulativeHalvings n steps * n := by
  rw [collatzConjecture_iff_all_odd_syracuseReachesOne]
  constructor
  · intro hSyr n hnGt hnOdd
    rcases hSyr n hnOdd with ⟨steps, hReach⟩
    have hStepsPos : 1 ≤ steps := by
      cases steps with
      | zero => simp at hReach; omega
      | succ k => omega
    refine ⟨steps, hStepsPos, ?_⟩
    rw [← syracuse_affine_identity n steps, hReach, mul_one]
    have hPowPos : 0 < 2 ^ cumulativeHalvings n steps := by positivity
    nlinarith
  · intro hWin n hnOdd
    induction n using Nat.strong_induction_on with
    | h m ih =>
        by_cases hm1 : m ≤ 1
        · have hmEq : m = 1 := by omega
          exact ⟨0, hmEq⟩
        · have hmGt : 1 < m := by omega
          rcases hWin m hmGt hnOdd with ⟨steps, _, hStrict⟩
          rw [← syracuse_affine_identity m steps] at hStrict
          have hPowPos : 0 < 2 ^ cumulativeHalvings m steps := by positivity
          have hLt : syracuseOrbit m steps < m := by nlinarith
          have hNextOdd := syracuseOrbit_mod_two hnOdd steps
          rcases ih (syracuseOrbit m steps) hLt hNextOdd with ⟨remSteps, hRem⟩
          refine ⟨steps + remSteps, ?_⟩
          rw [syracuseOrbit_add]
          exact hRem

private lemma floorSustained_syracuse_scaled_bound (n : ℕ) :
    ∀ steps : ℕ, (∀ t < steps, n ≤ syracuseOrbit n t) →
      2 ^ cumulativeHalvings n steps * n ^ steps * syracuseOrbit n steps ≤
        (3 * n + 1) ^ steps * n := by
  intro steps
  induction steps with
  | zero => intro _; simp
  | succ k ih =>
      intro hFloorPrefix
      have hPrev := ih (fun t ht => hFloorPrefix t (by omega))
      have hAtK : n ≤ syracuseOrbit n k := hFloorPrefix k (by omega)
      have hStepEq := pow_syracuseHalving_mul_syracuseStep (syracuseOrbit n k)
      have hStepBound :
          2 ^ syracuseHalving (syracuseOrbit n k) * syracuseOrbit n (k + 1) * n ≤
            (3 * n + 1) * syracuseOrbit n k := by
        rw [syracuseOrbit_succ, hStepEq]
        nlinarith
      calc 2 ^ cumulativeHalvings n (k + 1) * n ^ (k + 1) * syracuseOrbit n (k + 1)
          = (2 ^ cumulativeHalvings n k * n ^ k) *
              (2 ^ syracuseHalving (syracuseOrbit n k) * syracuseOrbit n (k + 1) * n) := by
                rw [cumulativeHalvings_succ, pow_add, pow_succ]
                ring
        _ ≤ (2 ^ cumulativeHalvings n k * n ^ k) *
              ((3 * n + 1) * syracuseOrbit n k) :=
            Nat.mul_le_mul_left _ hStepBound
        _ = (3 * n + 1) * (2 ^ cumulativeHalvings n k * n ^ k * syracuseOrbit n k) := by
            ring
        _ ≤ (3 * n + 1) * ((3 * n + 1) ^ k * n) :=
            Nat.mul_le_mul_left _ hPrev
        _ = (3 * n + 1) ^ (k + 1) * n := by
            rw [pow_succ']; ring

/-- **Floor-Sustained Syracuse Upper Aperture**:
Whenever an odd integer `n ≥ 1` stays at or above its initial floor across `steps` Syracuse steps
(`∀ t < steps, n ≤ syracuseOrbit n t` and `n ≤ syracuseOrbit n steps`), cumulative halvings obey
`2 ^ cumulativeHalvings n steps * n ^ steps ≤ (3 * n + 1) ^ steps`. -/
theorem floorSustained_syracuse_upper_aperture {n steps : ℕ}
    (hPos : 1 ≤ n)
    (hFloorPrefix : ∀ t < steps, n ≤ syracuseOrbit n t)
    (hFloorEnd : n ≤ syracuseOrbit n steps) :
    2 ^ cumulativeHalvings n steps * n ^ steps ≤ (3 * n + 1) ^ steps := by
  have hScaled := floorSustained_syracuse_scaled_bound n steps hFloorPrefix
  have hLhsLe :
      (2 ^ cumulativeHalvings n steps * n ^ steps) * n ≤
        2 ^ cumulativeHalvings n steps * n ^ steps * syracuseOrbit n steps :=
    Nat.mul_le_mul_left _ hFloorEnd
  exact Nat.le_of_mul_le_mul_right (le_trans hLhsLe hScaled) (by omega)

/-- **Mean-Halving Floor-Sustained Collapse (`V_K ≥ 2 K ⟹ n = 1`)**:
If an odd `n ≥ 1` stays at or above `n` across `steps ≥ 1` Syracuse steps
(`∀ t ≤ steps, n ≤ syracuseOrbit n t`) and achieves average halving rate at least `2`
(`2 * steps ≤ cumulativeHalvings n steps`), then `n = 1`. -/
theorem floorSustained_double_halving_collapses_to_one {n steps : ℕ}
    (hPos : 1 ≤ n) (hSteps : 1 ≤ steps)
    (hFloor : ∀ t ≤ steps, n ≤ syracuseOrbit n t)
    (hHalvings : 2 * steps ≤ cumulativeHalvings n steps) :
    n = 1 := by
  have hAperture :=
    floorSustained_syracuse_upper_aperture hPos (fun t ht => hFloor t (by omega))
      (hFloor steps (le_refl steps))
  have hFourPow : (4 * n) ^ steps ≤ 2 ^ cumulativeHalvings n steps * n ^ steps := by
    rw [mul_pow]
    have h4 : 4 ^ steps = 2 ^ (2 * steps) := by
      calc 4 ^ steps = (2 ^ 2) ^ steps := by norm_num
        _ = 2 ^ (2 * steps) := (pow_mul 2 2 steps).symm
    rw [h4]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hHalvings)
  have hCmpPow : (4 * n) ^ steps ≤ (3 * n + 1) ^ steps := le_trans hFourPow hAperture
  by_contra hNe1
  have hGt : 3 * n + 1 < 4 * n := by omega
  have hStrictPow : (3 * n + 1) ^ steps < (4 * n) ^ steps :=
    Nat.pow_lt_pow_left hGt (by omega)
  omega

end CollatzBurstMixingAndParadoxicalCollapse
