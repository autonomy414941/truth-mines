import TruthMines.Frontier
import TruthMines.ErdosMoserPowerSum.DoubleBaseRabbitsJointSquarefreeAndKellner

/-!
# Named Questions and Frontier for the Erdős–Moser (1953) and Kellner–Erdős–Moser (2011) Power-Sum Conjectures

This module registers the **Erdős–Moser Power-Sum Conjecture** (Paul Erdős ~1950; Leo Moser,
*Scripta Math.* **19** (1953), 84–88) and **Kellner's Consecutive Power-Sum Ratio Conjecture**
(Bernd C. Kellner, 2011) in the Truth Mines frontier together with five settled pure-kernel
theorems:

1. complete unconditional settlements of `k = 1`, `k = 2`, all odd exponents `r`, and all even
   bases `m`, yielding the exact non-weakening reduction `ErdosMoserConjecture ↔
   RestrictedErdosMoserConjecture` (`Even k`, `4 ≤ k`, `m % 8 = 3`, `11 ≤ m`);
2. the Clausen–Moser prime power-sum dichotomy, `p`-adic base-prime exclusion
   (`p ∣ m ⟹ ¬ (p - 1 ∣ k)`, `2 ∤ m`, `3 ∤ m`, `m % 24 ∈ {11, 19}`), and Moser's First & Second
   Harmonic Rabbits on `m - 1` and `(m + 1) / 2`;
3. Moser's Third & Fourth Harmonic Rabbits on `2 m - 1` and `2 m + 1` together with joint
   squarefreeness, `(p - 1) ∣ k` prime-divisor structure, and base-coprimality (`Nat.Coprime M m`)
   of Moser's master auxiliary integer `M = (m - 1)(m + 1)(2 m - 1)(2 m + 1) / 12`;
4. complete unconditional classification of the Kellner–Erdős–Moser equation `a * S_k(m) = m^k` at
   `m = 3` (via Levi ben Gerson's `1 + 2^k = 3^c`) and across **all odd exponents `k`** for all
   `m ≥ 3` and `a ≥ 1`, together with general squarefreeness, `Nat.Coprime a (m - 1)`, and `p`-adic
   base-prime exclusion for `m ≥ 4`;
5. the machine-checked single-rabbit obstruction at the primary pseudoperfect witness `m = 43`
   (`m - 1 = 42 = 2 · 3 · 7`).
-/

set_option autoImplicit false

namespace TruthMines.ErdosMoserPowerSum

/-! ## Open Frontier Questions -/

/-- **The Erdős–Moser Diophantine Power-Sum Conjecture (Erdős ~1950; Moser 1953)**:
In positive integers `(m, k)`, `∑_{j=1}^{m-1} j^k = m^k` holds if and only if `(m, k) = (3, 1)`. -/
@[open_question, search_keys "Erdos-Moser conjecture" "Erdos Moser equation" "1^k + 2^k + ... + (m-1)^k = m^k" "Leo Moser 1953" "power sum Diophantine equation"]
def ErdosMoserPowerSumConjecture : Prop :=
  ErdosMoserConjecture

/-- **The Kellner–Erdős–Moser Consecutive Power-Sum Ratio Conjecture (Kellner 2011)**:
For all integers `m > 3`, `k ≥ 1`, and `a ≥ 1`, `a * ∑_{j=1}^{m-1} j^k ≠ m^k`
(equivalently, `S_k(m) ∤ S_k(m + 1)` for all `m > 3`). -/
@[open_question, search_keys "Kellner conjecture power sums" "Kellner-Erdos-Moser equation" "a S_k(m) = m^k" "consecutive power sum integer ratio"]
def KellnerErdosMoserIntegerRatioConjecture : Prop :=
  KellnerErdosMoserConjecture

/-! ## Settled Frontier Reductions, Four Harmonic Rabbits, Master Squarefreeness, and Obstruction -/

/-- **Odd-Exponent Settlement, `2`-Adic Even-Base Exclusion, and Non-Weakening `m ≡ 3 (mod 8)` Reduction**:
1. `ErdosMoserSolution m 1 ↔ m = 3` and `¬ ErdosMoserSolution m 2` for all `m`.
2. For **every** odd exponent `r`, `ErdosMoserSolution m r ↔ (m = 3 ∧ r = 1)`.
3. For every `s ≥ 1`, `a ≥ 1`, and odd `v`, `2^a ∤ S_{2 s}(2^a v)`, so every Erdős–Moser solution
   has `Odd m`.
4. `ErdosMoserPowerSumConjecture ↔ RestrictedErdosMoserConjecture` (`Even k`, `4 ≤ k`,
   `m % 8 = 3`, `11 ≤ m`). -/
@[open_question, search_keys "Erdos-Moser odd exponents" "Erdos-Moser 2-adic parity" "Erdos-Moser mod 8 = 3" "restricted Erdos-Moser equivalence"]
def ErdosMoserOddExponentAndModEightReduction : Prop :=
  (∀ m : ℕ, (ErdosMoserSolution m 1 ↔ m = 3) ∧ ¬ ErdosMoserSolution m 2) ∧
  (∀ m r : ℕ, Odd r → (ErdosMoserSolution m r ↔ (m = 3 ∧ r = 1))) ∧
  (∀ s v a : ℕ, 1 ≤ s → Odd v → 1 ≤ a → ¬ (2 ^ a ∣ powerSum (2 * s) (2 ^ a * v))) ∧
  (ErdosMoserPowerSumConjecture ↔ RestrictedErdosMoserConjecture)

theorem erdosMoserOddExponentAndModEightReduction_proved :
    ErdosMoserOddExponentAndModEightReduction :=
  ⟨fun m => ⟨erdosMoserSolution_k_eq_one_iff m, not_erdosMoserSolution_k_eq_two m⟩,
   fun _ _ hr => erdosMoserSolution_odd_exp_iff hr,
   fun _ _ a hs hv ha => two_pow_not_dvd_powerSum_even hs hv a ha,
   erdosMoser_iff_restricted⟩

/-- **Clausen–Moser Base-Prime Exclusion, Mod-24 Narrowing, and Moser's First & Second Harmonic Rabbits**:
For every nontrivial solution `(m, k) ≠ (3, 1)` of `S_k(m) = m^k`:
1. No prime `p ∣ m` satisfies `(p - 1) ∣ k`; in particular `¬ (2 ∣ m)`, `¬ (3 ∣ m)`, and
   `m % 24 = 11 ∨ m % 24 = 19`.
2. `m - 1` is squarefree, and every prime `p ∣ (m - 1)` satisfies `(p - 1) ∣ k` and
   `p ∣ ((m - 1) / p + 1)`.
3. `(m + 1) / 2` is squarefree, and every odd prime `p ∣ (m + 1)` satisfies `(p - 1) ∣ k` and
   `p ∣ ((m + 1) / p + 2)`. -/
@[open_question, search_keys "Moser mathemagical rabbits" "Clausen-Moser prime power sum" "Erdos-Moser squarefree m - 1" "Erdos-Moser mod 24"]
def ErdosMoserBasePrimeExclusionAndHarmonicRabbits : Prop :=
  ∀ m k : ℕ, ErdosMoserSolution m k → ¬ (m = 3 ∧ k = 1) →
    (∀ p : ℕ, Nat.Prime p → p ∣ m → ¬ (p - 1 ∣ k)) ∧
    ¬ (2 ∣ m) ∧
    ¬ (3 ∣ m) ∧
    (m % 24 = 11 ∨ m % 24 = 19) ∧
    (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ m - 1)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ m - 1 → p - 1 ∣ k ∧ p ∣ (m - 1) / p + 1) ∧
    (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ (m + 1) / 2)) ∧
    (∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ∣ m + 1 → p - 1 ∣ k ∧ p ∣ (m + 1) / p + 2)

theorem erdosMoserBasePrimeExclusionAndHarmonicRabbits_proved :
    ErdosMoserBasePrimeExclusionAndHarmonicRabbits := by
  intro m k hsol hne
  rcases not_pred_prime_dvd_exp_of_prime_dvd_base hsol hne with ⟨hbase, h2, h3, h24⟩
  rcases moser_first_and_second_rabbits hsol hne with ⟨hsq1, hr1, hsq2, hr2⟩
  exact ⟨hbase, h2, h3, h24, hsq1, hr1, hsq2, hr2⟩

/-- **Moser's Third & Fourth Harmonic Rabbits (`2 m - 1`, `2 m + 1`) and Joint Squarefreeness of
`M = (m - 1)(m + 1)(2 m - 1)(2 m + 1) / 12`**:
For every nontrivial solution `(m, k) ≠ (3, 1)` of `S_k(m) = m^k`:
1. `2 m - 1` and `2 m + 1` are both squarefree; every prime `p ∣ (2 m - 1)` satisfies `p ≠ 2`,
   `(p - 1) ∣ k`, and `p ∣ ((2 m - 1) / p + 2)`; every prime `p ∣ (2 m + 1)` satisfies `p ≠ 2`,
   `(p - 1) ∣ k`, and `p ∣ ((2 m + 1) / p + 4)`.
2. `M = moserMasterProduct m` satisfies `12 * M = (m - 1)(m + 1)(2 m - 1)(2 m + 1)`, `2 ∣ M`,
   `3 ∣ M`, `∀ p, Nat.Prime p → ¬ (p^2 ∣ M)`, `Nat.Coprime M m`, and `(p - 1) ∣ k` for every prime
   `p ∣ M`. -/
@[open_question, search_keys "Moser four mathemagical rabbits" "2m - 1 2m + 1 harmonic" "(m^2 - 1)(4m^2 - 1)/12 squarefree" "Moser master product"]
def ErdosMoserDoubleBaseRabbitsAndMasterSquarefree : Prop :=
  ∀ m k : ℕ, ErdosMoserSolution m k → ¬ (m = 3 ∧ k = 1) →
    let M := moserMasterProduct m
    (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ 2 * m - 1)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ 2 * m - 1 →
      p ≠ 2 ∧ p - 1 ∣ k ∧ p ∣ (2 * m - 1) / p + 2) ∧
    (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ 2 * m + 1)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ 2 * m + 1 →
      p ≠ 2 ∧ p - 1 ∣ k ∧ p ∣ (2 * m + 1) / p + 4) ∧
    12 * M = (m - 1) * (m + 1) * (2 * m - 1) * (2 * m + 1) ∧
    2 ∣ M ∧
    3 ∣ M ∧
    (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ M)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ M → p - 1 ∣ k ∧ ¬ (p ∣ m)) ∧
    Nat.Coprime M m

theorem erdosMoserDoubleBaseRabbitsAndMasterSquarefree_proved :
    ErdosMoserDoubleBaseRabbitsAndMasterSquarefree := by
  intro m k hsol hne
  rcases moser_third_and_fourth_rabbits hsol hne with ⟨hsq3, hr3, hsq4, hr4⟩
  rcases moser_master_product_squarefree_and_divisors hsol hne with
    ⟨h12, h2M, h3M, hsqM, hdivM, hcopM⟩
  exact ⟨hsq3, hr3, hsq4, hr4, h12, h2M, h3M, hsqM, hdivM, hcopM⟩

/-- **Kellner–Erdős–Moser Ratio Equivalence, Complete Odd-Exponent Classification, and `m ≥ 4` Structural Laws**:
1. For all `m ≥ 2` and `k ≥ 1`, `S_k(m) ∣ S_k(m + 1) ↔ ∃ a, KellnerErdosMoserSolution a m k`.
2. For all `a : ℕ`, `m ≥ 3`, and **odd** `k`, `KellnerErdosMoserSolution a m k ↔
   (a = 1 ∧ m = 3 ∧ k = 1) ∨ (a = 3 ∧ m = 3 ∧ k = 3)` (settling Kellner's conjecture for all odd
   exponents `k`).
3. For every `KellnerErdosMoserSolution a m k` with `4 ≤ m`, `Even k`, `Nat.Coprime a (m - 1)`,
   `m - 1` is squarefree, every prime `p ∣ (m - 1)` satisfies `(p - 1) ∣ k` and
   `p ∣ (a * ((m - 1) / p) + 1)`, and `Odd a → Odd m ∧ m % 4 = 3`. -/
@[open_question, search_keys "Kellner-Erdos-Moser odd exponents" "Levi ben Gerson 1 + 2^k = 3^c" "a S_k(m) = m^k structural laws" "Baoulina Moree"]
def KellnerErdosMoserOddExponentAndGeneralLaws : Prop :=
  (∀ m k : ℕ, 2 ≤ m → 1 ≤ k →
    (powerSum k m ∣ powerSum k (m + 1) ↔ ∃ a : ℕ, KellnerErdosMoserSolution a m k)) ∧
  (∀ a m k : ℕ, 3 ≤ m → Odd k →
    (KellnerErdosMoserSolution a m k ↔
      (a = 1 ∧ m = 3 ∧ k = 1) ∨ (a = 3 ∧ m = 3 ∧ k = 3))) ∧
  (∀ a m k : ℕ, KellnerErdosMoserSolution a m k → 4 ≤ m →
    Even k ∧
    Nat.Coprime a (m - 1) ∧
    (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ m - 1)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ m - 1 → p - 1 ∣ k ∧ p ∣ a * ((m - 1) / p) + 1) ∧
    (Odd a → Odd m ∧ m % 4 = 3))

theorem kellnerErdosMoserOddExponentAndGeneralLaws_proved :
    KellnerErdosMoserOddExponentAndGeneralLaws := by
  refine ⟨fun _ _ hm2 hk1 => kellner_ratio_dvd_iff_exists_multiplier hm2 hk1,
    fun _ _ _ hm3 hodd => kellnerErdosMoser_odd_exp_classification hm3 hodd, ?_⟩
  intro a m k hsol hm4
  rcases kellnerErdosMoser_general_structural_laws hsol hm4 with
    ⟨hev, _, hcop, hsq, hr1, _, hodd_imp, _⟩
  exact ⟨hev, hcop, hsq, hr1, hodd_imp⟩

/-- **Single-Rabbit Primary Pseudoperfect Obstruction at `(m, k) = (43, 12)`**:
`m = 43` (`m - 1 = 42 = 2 · 3 · 7`) is prime with `43 % 24 = 19`, `42` is squarefree and primary
pseudoperfect (`1 + 42/2 + 42/3 + 42/7 = 42`) satisfying Moser's First Rabbit and base-prime
exclusion at `k = 12`, yet Moser's Second Rabbit at `p = 11 ∣ 44` (`¬ (11 ∣ 44 / 11 + 2)`) rules
out `ErdosMoserSolution 43 k` for all `k`. -/
@[open_question, search_keys "Erdos-Moser primary pseudoperfect 42" "Moser single rabbit obstruction m = 43" "Butske Jaje Mayernik"]
def ErdosMoserPrimaryPseudoperfectSingleRabbitObstruction : Prop :=
  Nat.Prime 43 ∧
  43 % 24 = 19 ∧
  1 + 42 / 2 + 42 / 3 + 42 / 7 = 42 ∧
  (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ 42)) ∧
  (∀ p : ℕ, Nat.Prime p → p ∣ 42 → p - 1 ∣ 12 ∧ p ∣ 42 / p + 1) ∧
  (∀ q : ℕ, Nat.Prime q → q ∣ 43 → ¬ (q - 1 ∣ 12)) ∧
  (Nat.Prime 11 ∧ 11 ∣ 43 + 1 ∧ ¬ (11 ∣ (43 + 1) / 11 + 2)) ∧
  (∀ k : ℕ, ¬ ErdosMoserSolution 43 k)

theorem erdosMoserPrimaryPseudoperfectSingleRabbitObstruction_proved :
    ErdosMoserPrimaryPseudoperfectSingleRabbitObstruction :=
  moser_first_rabbit_obstruction_at_43

end TruthMines.ErdosMoserPowerSum
