import TruthMines.Frontier
import TruthMines.ScholzAdditionChains.CliftFortySevenAndNineMillionChains

set_option autoImplicit false

/-!
# Settled Theorems, Method Obstructions, and Open Frontier Questions on Scholz's Conjecture

Kernel-checked theorems, structural obstructions, and open frontier questions on **Arnold Scholz's
Conjecture on Addition Chains** (*Jahresber. Deutsch. Math.-Verein.* 47 (1937), Abt. II, 41–42):

* `BrauerHansenAndSchonhageMersenneBounds` (settled): Brauer's 1939 star-chain Mersenne bound
  `starChainLength (2^n - 1) ≤ n - 1 + starChainLength n`, Hansen's 1959 underlined-chain bound
  `chainLength (2^n - 1) ≤ n - 1 + hansenChainLength n`, unconditional Scholz bounds for all
  Hansen numbers (`chainLength n = hansenChainLength n`), all `2^k`, and all `2^a + 2^b` (`b < a`),
  and Schönhage's 1975 strict integer potential lower bound `4 * m * 6^s < 5 * 2^r * 5^s` with
  `binaryPopcount m ≤ 2^s`.
* `HansenPolynomialDecisionAndMultigraphBarriers` (settled): exact dynamic-programming decision
  equivalence `checkHansenChainBool c = true ↔ ∃ u, IsHansenUnderlinedChain c u n`, rescue of
  Knuth's minimal non-Brauer number `12,509` (`chainLength (2^12509 - 1) ≤ 12525`), upper bound
  `chainLength 5784689 ≤ 27` together with non-Hansen certification across all `16` listed
  length-`27` chains in `cliftSixteenOptimalChains` for `5,784,689`, and the incomparable-branch
  carry-free bit-path DAG doubling-budget obstruction (`IsCarryFreeDAGLabeling`) across all
  summand-pair orientations of the fixed length-`41` chain `cliftMonsterChain` for
  `32,428,466,573`.
* `CliftFortySevenObstructionAndNineMillionMersenneBound` (settled): universal general-to-strict
  addition-chain compression preserving all entries `≤ n`, exact evaluation `chainLength 47 = 8`,
  proof that no optimal addition chain for `47` contains both `11` and `24` (whereas Clift's
  length-`54` chain for `2^47 - 1` builds from `2^3(2^11 - 1)`, `2^2(2^23 - 1)`, and `2^24 - 1`),
  and unconditional symbolic verification of `chainLength (2^9307543 - 1) ≤ 9307570`,
  `chainLength 9307543 ≤ 29`, and the reduction
  `29 ≤ chainLength 9307543 → chainLength (2^9307543 - 1) < 9307543 - 1 + chainLength 9307543`.
* `ScholzMersenneAdditionChainConjecture` (open): `ℓ(2^n - 1) ≤ n - 1 + ℓ(n)` for all `n ≥ 1`.
* `StrictScholzInequalityAtNineMillionWitness` (open in pure kernel pending `29 ≤ chainLength 9307543`):
  `chainLength (2 ^ 9307543 - 1) < 9307543 - 1 + chainLength 9307543` (refuting strict equality in
  Knuth TAOCP Vol. 2 §4.6.3 Exercise 34/43 once `29 ≤ chainLength 9307543` is discharged).
* `InfinitelyManyNonHansenNumbersConjecture` (open): existence of infinitely many `n` with
  `chainLength n < hansenChainLength n`.
-/

namespace TruthMines.ScholzAdditionChains

/-- **Theorem A (Brauer's Star-Chain Lift, Hansen's `ℓ⁰` Theorem, and Schönhage's Potential Bound)**:
unconditional Mersenne upper bounds via star chains and Hansen underlined chains, unconditional
Scholz bounds on all Hansen numbers, powers of two, and two-bit integers `2^a + 2^b` (`b < a`),
together with Schönhage's strict integer potential lower bound `4 * m * 6^s < 5 * 2^r * 5^s` and
binary popcount bound `binaryPopcount m ≤ 2^s`. -/
@[open_question, search_keys "Scholz conjecture" "Brauer theorem addition chains"
  "Hansen underlined addition chains" "Schonhage addition chain lower bound"]
def BrauerHansenAndSchonhageMersenneBounds : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    chainLength (2 ^ n - 1) ≤ starChainLength (2 ^ n - 1) ∧
      starChainLength (2 ^ n - 1) ≤ n - 1 + starChainLength n ∧
      chainLength (2 ^ n - 1) ≤ n - 1 + hansenChainLength n) ∧
  (∀ n : ℕ, 1 ≤ n → chainLength n = hansenChainLength n →
    chainLength (2 ^ n - 1) ≤ n - 1 + chainLength n) ∧
  (∀ k : ℕ, chainLength (2 ^ (2 ^ k) - 1) ≤ 2 ^ k - 1 + chainLength (2 ^ k)) ∧
  (∀ a b : ℕ, b < a →
    chainLength (2 ^ a + 2 ^ b) = a + 1 ∧
      chainLength (2 ^ (2 ^ a + 2 ^ b) - 1) ≤
        (2 ^ a + 2 ^ b) - 1 + chainLength (2 ^ a + 2 ^ b)) ∧
  (∀ (c : List ℕ) (m : ℕ), IsStrictAdditionChain c m →
    let r := c.length - 1
    let s := smallStepCount c r
    binaryPopcount m ≤ 2 ^ s ∧
      4 * m * 6 ^ s < 5 * 2 ^ r * 5 ^ s)

theorem brauerHansenAndSchonhageMersenneBounds_proved :
    BrauerHansenAndSchonhageMersenneBounds :=
  ⟨fun _ hn =>
    ⟨(brauer_mersenne_star_bound hn).1,
     (brauer_mersenne_star_bound hn).2,
     hansen_mersenne_underlined_bound hn⟩,
   fun _ hn hEq => scholz_holds_of_hansen_number hn hEq,
   scholz_holds_two_pow,
   fun _ _ hba =>
    ⟨(scholz_holds_two_pow_add_two_pow hba).1,
     (scholz_holds_two_pow_add_two_pow hba).2.2⟩,
   fun c m hc =>
    ⟨binaryPopcount_target_le_two_pow_smallSteps hc.1, by
      by_cases hTwo : 2 ≤ c.length
      · exact schonhage_strict_integer_lower_bound hc hTwo
      · have hOne : c.length = 1 := by have := hc.1.1; omega
        have hmEq : m = 1 := by
          have hLast := hc.1.2.2.1
          rw [hOne, Nat.sub_self, hc.1.2.1] at hLast
          exact hLast.symm
        subst hmEq
        simp [hOne, smallStepCount]⟩⟩

/-- **Theorem B (Polynomial-Time Hansen `ℓ⁰` Decision Equivalence and Carry-Free DAG Barriers)**:
exact dynamic-programming decision equivalence for Hansen chains, certification of Knuth's
minimal non-Brauer number `12,509` (`chainLength (2^12509 - 1) ≤ 12525`), upper bound
`chainLength 5784689 ≤ 27` with non-Hansen certification across the `16` listed length-`27` chains
in `cliftSixteenOptimalChains`, and the incomparable-branch carry-free bit-path DAG
doubling-budget obstruction (`IsCarryFreeDAGLabeling`) across all summand-pair orientations of the
fixed length-`41` chain `cliftMonsterChain` for `32,428,466,573`. -/
@[open_question, search_keys "Hansen addition chain" "5784689" "12509"
  "32428466573" "Neill Clift Scholz-Brauer"]
def HansenPolynomialDecisionAndMultigraphBarriers : Prop :=
  (∀ (c : List ℕ) (n : ℕ), IsStrictAdditionChain c n →
    (checkHansenChainBool c = true ↔ ∃ u : List Bool, IsHansenUnderlinedChain c u n)) ∧
  (hansenChainLength 12509 ≤ 17 ∧ chainLength (2 ^ 12509 - 1) ≤ 12525) ∧
  (chainLength 5784689 ≤ 27 ∧
    ∀ c ∈ cliftSixteenOptimalChains,
      IsStrictAdditionChain c 5784689 ∧
        c.length - 1 = 27 ∧
        ∀ u : List Bool, ¬ IsHansenUnderlinedChain c u 5784689) ∧
  (IsStrictAdditionChain cliftMonsterChain 32428466573 ∧
    cliftMonsterChain.length - 1 = 41 ∧
    ∀ (leftSrc rightSrc : ℕ → ℕ) (edgeLabel : ℕ → Bool → ℕ),
      IsCarryFreeDAGLabeling cliftMonsterChain 32428466573 leftSrc rightSrc edgeLabel →
        32428466573 ≤
          ∑ u ∈ Finset.range (cliftMonsterChain.length - 1),
            vertexDoublingDemand (cliftMonsterChain.length - 1) leftSrc rightSrc edgeLabel u)

theorem hansenPolynomialDecisionAndMultigraphBarriers_proved :
    HansenPolynomialDecisionAndMultigraphBarriers :=
  ⟨fun _ _ hc => checkHansenChainBool_eq_true_iff hc,
   scholz_bound_at_minimal_nonBrauer,
   clift_sixteen_chains_valid_and_nonHansen,
   clift_thirtyTwoBillion_unique_dag_doubling_obstruction⟩

/-- **Theorem C (Clift's `m = 47` Impossible Building-Block Chain and `n = 9,307,543` Symbolic Bound)**:
universal general-to-strict addition-chain compression, exact optimal length `chainLength 47 = 8`,
absence of `{11, 24}` from every optimal addition chain for `47` versus Clift's length-`54`
shifted-Mersenne chain for `2^47 - 1`, and unconditional symbolic verification of
`chainLength (2^9307543 - 1) ≤ 9307570`, `chainLength 9307543 ≤ 29`, and the strict-gap reduction
`29 ≤ chainLength 9307543 → chainLength (2^9307543 - 1) < 9307543 - 1 + chainLength 9307543`. -/
@[open_question, search_keys "Exact equality in the Scholz-Brauer conjecture"
  "9307543" "2^47 - 1 addition chain" "Neill Clift addition chains"]
def CliftFortySevenObstructionAndNineMillionMersenneBound : Prop :=
  (∀ (c : List ℕ) (n : ℕ), IsAdditionChain c n →
    ∃ s : List ℕ, IsStrictAdditionChain s n ∧ s.length ≤ c.length ∧ ∀ x ∈ c, x ≤ n → x ∈ s) ∧
  chainLength 47 = 8 ∧
  (∀ c : List ℕ, IsAdditionChain c 47 → c.length - 1 ≤ chainLength 47 → ¬ (11 ∈ c ∧ 24 ∈ c)) ∧
  (∃ c : List ℕ,
    IsAdditionChain c (2 ^ 47 - 1) ∧
      c.length = 55 ∧
      InChain c (2 ^ 3 * (2 ^ 11 - 1)) ∧
      InChain c (2 ^ 2 * (2 ^ 23 - 1)) ∧
      InChain c (2 ^ 0 * (2 ^ 24 - 1))) ∧
  chainLength (2 ^ 9307543 - 1) ≤ 9307570 ∧
  chainLength 9307543 ≤ 29 ∧
  (29 ≤ chainLength 9307543 →
    chainLength (2 ^ 9307543 - 1) < 9307543 - 1 + chainLength 9307543)

theorem cliftFortySevenObstructionAndNineMillionMersenneBound_proved :
    CliftFortySevenObstructionAndNineMillionMersenneBound := by
  obtain ⟨cFS, hcFS, hLenFS, hB11, hB23, hB24, _⟩ := clift_fortySeven_mersenne_chain_with_blocks
  exact ⟨fun _ _ hc => strictAdditionChain_compression hc,
    chainLength_fortySeven_eq_eight,
    fun _ hc hOpt => no_optimal_fortySeven_chain_contains_eleven_and_twentyFour hc hOpt,
    ⟨cFS, hcFS, hLenFS, hB11, hB23, hB24⟩,
    clift_nineMillion_mersenne_upper_bound,
    clift_nineMillion_exponent_upper_bound.1,
    clift_nineMillion_exponent_upper_bound.2⟩

/-! ### Open Frontier Questions -/

/-- **Open Frontier — Arnold Scholz's Conjecture on Addition Chains (1937)**:
for every positive integer `n ≥ 1`, the minimum addition-chain length `ℓ(2^n - 1)` satisfies
`ℓ(2^n - 1) ≤ n - 1 + ℓ(n)`. -/
@[open_question, search_keys "Scholz conjecture" "Scholz-Brauer conjecture"
  "addition chain 2^n - 1" "Knuth 4.6.3"]
def ScholzMersenneAdditionChainConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → chainLength (2 ^ n - 1) ≤ n - 1 + chainLength n

/-- **Open Frontier — Strict Scholz Inequality at Clift's Witness `n = 9,307,543`**:
`chainLength (2 ^ 9307543 - 1) < 9307543 - 1 + chainLength 9307543`, which refutes universal
equality `ℓ(2^n - 1) = n - 1 + ℓ(n)` (Knuth, *TAOCP* Vol. 2, §4.6.3, Exercise 34/43) and is reduced
by `clift_nineMillion_exponent_upper_bound` to the single finite lower bound
`29 ≤ chainLength 9307543`. -/
@[open_question, search_keys "Exact equality in the Scholz-Brauer conjecture"
  "9307543" "l(2^n - 1) = n - 1 + l(n)" "Neill Clift"]
def StrictScholzInequalityAtNineMillionWitness : Prop :=
  chainLength (2 ^ 9307543 - 1) < 9307543 - 1 + chainLength 9307543

/-- **Open Frontier — Infinitely Many Non-Hansen Numbers (`ℓ(n) < ℓ⁰(n)`)**:
for every threshold `B : ℕ`, there exists `n ≥ B` whose optimal addition-chain length is strictly
smaller than its optimal Hansen underlined-chain length (`chainLength n < hansenChainLength n`). -/
@[open_question, search_keys "Hansen chain" "non-Hansen numbers"
  "l(n) < l^0(n)" "Thurber Clift addition chains"]
def InfinitelyManyNonHansenNumbersConjecture : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ chainLength n < hansenChainLength n

end TruthMines.ScholzAdditionChains
