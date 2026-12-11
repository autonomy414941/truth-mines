import TruthMines.Frontier
import TruthMines.WieferichNumbersAndAbcBounds.WieferichNumberClassification
import TruthMines.WieferichNumbersAndAbcBounds.SuperFermatAndQuarticExclusions
import TruthMines.WieferichNumbersAndAbcBounds.AlpogeAbcAndWittSieveBarriers

/-!
# Named Questions and Frontier for Wieferich Numbers, Quartic / Mersenne Exclusions, and Quantitative Alpöge-`abc` Prime Bounds

Registers:
- the settled local-global `p`-adic valuation classification of all odd Wieferich numbers
  (`n^2 ∣ (a^φ(n) - 1)`), the OEIS A077816 finiteness equivalence
  (`{n | IsWieferichNumber 2 n}.Finite ↔ {p | IsWieferichPrime 2 p}.Finite` and for all bases
  `a ≥ 2`), and the complete tripartite resolution of open MathOverflow Question `mo-435208`
  (`WieferichNumberClassificationAndMo435208Resolution`),
- the settled universal prime-factor rigidity of super-Fermat numbers (`M^2 ∣ (a^(M - 1) - 1)`),
  all-Mersenne exclusion, pure-kernel (`0 native_decide`) certification of `1093` and `3511`,
  quartic `n^4 + 1` mod-`8` Wieferich reduction, exact Fermat-number residue formula, and
  unconditional proof of `mo-470571` Conjecture 1 and quadratic-scale growth along the infinite
  even dyadic tower `n = 2^(2^m)` (`SuperFermatMersenneAndQuarticDyadicTower`),
- the settled quantitative effective non-Wieferich prime counting lower bound from Alpöge's
  `AbcInequalityRationals.lean` (`n = 1`, `alpogeTower 3 102`) together with the Zsigmondy
  primitive-divisor valuation blindness theorem, Eisenstein Fermat-quotient identity, Big-Witt
  Fermat-defect symmetry/Wieferich criterion, and CRT finite-modulus base-sieve barrier
  (`AlpogeAbcEffectiveNonWieferichAndSieveBarriers`), and
- the open unconditional prime-distribution conjectures (`InfiniteNonWieferichPrimesConjecture` and
  `InfiniteWieferichPrimesConjecture`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.WieferichNumbersAndAbcBounds

/-! ## Settled classifications, reductions, and methodological barriers -/

/-- **Exact Valuation Classification of Wieferich Numbers, OEIS A077816 Finiteness Equivalence,
and Complete Tripartite Resolution of MathOverflow Question `mo-435208`**:
1. An odd integer `n ≥ 1` coprime to `a ≥ 2` satisfies `n^2 ∣ (a^φ(n) - 1)` iff every prime factor
   `p` of `n` obeys `v_p(n) + 1 ≤ v_p(a^(p - 1) - 1) + ∑_{q ∣ n, q ≠ p} v_p(q - 1)` (holding for
   **all** `n` when `Even a`, including `a = 2`).
2. The set of odd Wieferich numbers in base `a ≥ 2` is finite iff the set of odd Wieferich primes
   in base `a` is finite (settling the OEIS A077816 finiteness claim at `a = 2`).
3. For `mo-435208`: (i) unconditionally (with zero hypothesis on Wieferich primes), odd
   non-Wieferich numbers have arbitrarily large smallest prime factor (`n.minFac ≥ B`);
   (ii) restricted to squarefree odd non-Wieferich numbers, `n.minFac` is bounded above by any
   upper bound `M` on `IsNonWieferichPrime a`; and (iii) in base `2`, there are unconditionally
   infinitely many squarefree non-Wieferich numbers. -/
@[open_question, search_keys "wieferich-and-non-wieferich-primes" "mo-435208" "A077816 Wieferich numbers"]
def WieferichNumberClassificationAndMo435208Resolution : Prop :=
  (∀ {a n : ℕ}, 2 ≤ a → Odd n →
    (IsWieferichNumber a n ↔
      1 ≤ n ∧ Nat.Coprime a n ∧
      ∀ p ∈ n.primeFactors,
        padicValNat p n + 1 ≤
          padicValNat p (a ^ (p - 1) - 1) +
            ∑ q ∈ n.primeFactors.erase p, padicValNat p (q - 1))) ∧
  ({n : ℕ | IsWieferichNumber 2 n}.Finite ↔ {p : ℕ | IsWieferichPrime 2 p}.Finite) ∧
  (∀ a B : ℕ, 2 ≤ a →
    ∃ n : ℕ, 2 ≤ n ∧ Odd n ∧ IsNonWieferichNumber a n ∧ B ≤ n.minFac) ∧
  (∀ {a M n : ℕ}, 2 ≤ a → (∀ p : ℕ, IsNonWieferichPrime a p → p ≤ M) →
    Odd n → Squarefree n → IsNonWieferichNumber a n → n.minFac ≤ M) ∧
  {n : ℕ | Squarefree n ∧ IsNonWieferichNumber 2 n}.Infinite

theorem wieferichNumberClassificationAndMo435208Resolution_proved :
    WieferichNumberClassificationAndMo435208Resolution :=
  ⟨fun ha hodd => isWieferichNumber_odd_iff ha hodd,
   finite_wieferichNumbers_base_two_iff,
   exists_odd_nonWieferichNumber_minFac_ge,
   fun ha hbound hodd hsq hnw => squarefree_odd_nonWieferichNumber_minFac_le ha hbound hodd hsq hnw,
   infinite_squarefree_nonWieferichNumbers_base_two⟩

/-- **Super-Fermat Prime-Factor Rigidity, All-Mersenne Exclusion, Quartic `n^4 + 1` Mod-8
Reduction, and Infinite Even Dyadic-Tower Settlement (`mo-470571`)**:
1. Every odd prime factor of a super-Fermat number `M` (`M^2 ∣ (a^(M - 1) - 1)`) in base `a ≥ 2`
   is a Wieferich prime in base `a`; `1093` and `3511` are base-`2` Wieferich primes, whereas no
   Mersenne number `2^r - 1` (`r ≥ 2`) or Fermat number `2^(2^r) + 1` (`r ≥ 0`) is super-Fermat or
   Wieferich.
2. If `(n^4 + 1)^2 ∣ (2^(n^4) - 1)` for `n ≥ 1` with `n^4 + 1` odd, every prime factor `p ∣ (n^4 + 1)`
   is a base-`2` Wieferich prime satisfying `p % 8 = 1`.
3. Along the infinite even dyadic tower `n = 2^(2^m)` (`m ≥ 1`), Conjecture 1 of `mo-470571`
   (`0 < J(n^2 + 1) < J(n^4 + 1)`) and the quadratic-scale bound
   `7 * (n^4 + 1)^2 < 8 * J(n^4 + 1) < 8 * (n^4 + 1)^2` hold unconditionally. -/
@[open_question, search_keys "mo-470571" "quartic Wieferich prime" "Mersenne Fermat Wieferich exclusion"]
def SuperFermatMersenneAndQuarticDyadicTower : Prop :=
  (∀ {a M p : ℕ}, 2 ≤ a → IsSuperFermatNumber a M → Nat.Prime p → Odd p → p ∣ M →
    IsWieferichPrime a p) ∧
  (IsWieferichPrime 2 1093 ∧ IsWieferichPrime 2 3511) ∧
  (∀ r : ℕ, 2 ≤ r → ¬ IsSuperFermatNumber 2 (2 ^ r - 1)) ∧
  (∀ r : ℕ, ¬ IsWieferichPrime 2 (2 ^ (2 ^ r) + 1)) ∧
  (∀ {n p : ℕ}, 1 ≤ n → Odd (n ^ 4 + 1) → (n ^ 4 + 1) ^ 2 ∣ 2 ^ (n ^ 4) - 1 →
    Nat.Prime p → p ∣ n ^ 4 + 1 → IsWieferichPrime 2 p ∧ p % 8 = 1) ∧
  (∀ {m : ℕ}, 1 ≤ m →
    let n := 2 ^ (2 ^ m)
    Even n ∧
    0 < superFermatResidue 2 (n ^ 2 + 1) ∧
    superFermatResidue 2 (n ^ 2 + 1) < superFermatResidue 2 (n ^ 4 + 1) ∧
    7 * (n ^ 4 + 1) ^ 2 < 8 * superFermatResidue 2 (n ^ 4 + 1) ∧
    superFermatResidue 2 (n ^ 4 + 1) < (n ^ 4 + 1) ^ 2)

theorem superFermatMersenneAndQuarticDyadicTower_proved :
    SuperFermatMersenneAndQuarticDyadicTower :=
  ⟨fun ha hM hp hodd hpM => isWieferichPrime_of_dvd_superFermat ha hM hp hodd hpM,
   ⟨isWieferichPrime_two_1093, isWieferichPrime_two_3511⟩,
   fun _ hr => mersenne_not_superFermat hr,
   fermatPrime_not_wieferichPrime,
   fun hn hodd hdvd hp hp_dvd =>
     quartic_add_one_superFermat_imp_mod_eight_wieferich hn hodd hdvd hp hp_dvd,
   fun hm => dyadic_quartic_conjecture_one_and_scale hm⟩

/-- **Explicit Effective Non-Wieferich Prime Lower Bound from Alpöge's `AbcInequalityRationals`
and Zsigmondy / Big-Witt / CRT Base-Sieve Obstructions**:
1. Under Alpöge's `AlpogeRationalAbcStatement` (`AbcInequalityRationals.lean`), for every precision
   level `n ≥ 1`, base `a ≥ 2`, `m ≥ 1`, and `Q : ℕ`,
   `(a^m)^n ≤ (alpogeTower 3 (12 * n + 90))^(2 * n + 2) * a^(2 * n + 4) * (linearCore (a^m - 1))^(n + 2)`
   and the count of odd non-Wieferich primes `p ≤ a^Q` is at least the number of primes in
   `(alpogeWieferichThreshold n, Q]`.
2. Without `abc`: (i) at `d = orderOf (a mod p)`, `v_p(a^d - 1) = v_p(a^(p - 1) - 1)`, so
   Zsigmondy primitive divisors have valuation `≥ 2` iff `p` is Wieferich; (ii) the integral Witt
   defect `L_p(x) = ((1 + x)^p - 1 - x^p) / p` satisfies `L_p(-1 - x) = L_p(x)` and
   `p ∣ L_p(1) ↔ IsWieferichPrime 2 p`; and (iii) CRT produces arbitrarily large bases `a'`
   preserving Wieferich status on any finite set `S` while making every prime in any disjoint
   finite set `T` simultaneously Wieferich. -/
@[open_question, search_keys "AbcInequalityRationals" "Silverman non-Wieferich primes" "wittFermatDefect"]
def AlpogeAbcEffectiveNonWieferichAndSieveBarriers : Prop :=
  (AlpogeRationalAbcStatement →
    ∀ {n a : ℕ}, 1 ≤ n → 2 ≤ a →
      (∀ {m : ℕ}, 1 ≤ m →
        (a ^ m) ^ n ≤
          (alpogeTower 3 (12 * n + 90)) ^ (2 * n + 2) * a ^ (2 * n + 4) *
            (linearCore (a ^ m - 1)) ^ (n + 2)) ∧
      (∀ Q : ℕ, ((Finset.Ioc (alpogeWieferichThreshold n) Q).filter Nat.Prime).card ≤
        ((Finset.range (a ^ Q + 1)).filter (IsNonWieferichPrime a)).card)) ∧
  (∀ {a p : ℕ}, 2 ≤ a → Nat.Prime p → Odd p → ∀ hcop : Nat.Coprime a p,
    let u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop
    padicValNat p (a ^ orderOf u - 1) = padicValNat p (a ^ (p - 1) - 1) ∧
    (IsWieferichPrime a p ↔ 2 ≤ padicValNat p (a ^ orderOf u - 1))) ∧
  (∀ {p : ℕ}, Nat.Prime p → Odd p →
    (∀ x : ℤ, wittFermatDefect p (-1 - x) = wittFermatDefect p x) ∧
    ((p : ℤ) ∣ wittFermatDefect p 1 ↔ IsWieferichPrime 2 p)) ∧
  (∀ {a : ℕ}, 2 ≤ a → ∀ B : ℕ, ∀ {S T : Finset ℕ},
    (∀ p ∈ S, Nat.Prime p ∧ Odd p) → (∀ q ∈ T, Nat.Prime q ∧ Odd q) → Disjoint S T →
    ∃ a' : ℕ, B < a' ∧ 2 ≤ a' ∧
      (∀ p ∈ S, Nat.Coprime a p → (IsWieferichPrime a' p ↔ IsWieferichPrime a p)) ∧
      (∀ q ∈ T, IsWieferichPrime a' q))

theorem alpogeAbcEffectiveNonWieferichAndSieveBarriers_proved :
    AlpogeAbcEffectiveNonWieferichAndSieveBarriers :=
  ⟨fun hAbc {n} _ hn ha =>
    ⟨fun hm => alpogeAbc_linearCore_pow_lower_bound hAbc n ha hm,
     alpogeAbc_effective_nonWieferich_prime_count hAbc hn ha⟩,
   fun ha hp hodd hcop => primitive_divisor_valuation_eq_wieferich_valuation ha hp hodd hcop,
   fun hp hodd => wittFermatDefect_symmetry_and_wieferich_iff hp hodd,
   fun ha B _ _ hS hT hdisj => crt_local_base_sieve_indistinguishability ha B hS hT hdisj⟩

/-! ## Open unconditional prime-distribution conjectures -/

/-- **Unconditional Infinitude of Non-Wieferich Primes in Every Base `a ≥ 2`**
(`wieferich-and-non-wieferich-primes`, `WieferichPrime.infinite_isNonWieferichPrimeBase`). -/
@[open_question, search_keys "infinitely many non-Wieferich primes" "non-Wieferich primes unconditional"]
def InfiniteNonWieferichPrimesConjecture : Prop :=
  ∀ a : ℕ, 2 ≤ a → {p : ℕ | IsNonWieferichPrime a p}.Infinite

/-- **Infinitude of Base-`2` Wieferich Primes** (`wieferich-and-non-wieferich-primes`,
`WieferichPrime.infinite_isWieferichPrime`). -/
@[open_question, search_keys "infinitely many Wieferich primes" "WieferichPrime.infinite_isWieferichPrime"]
def InfiniteWieferichPrimesConjecture : Prop :=
  {p : ℕ | IsWieferichPrime 2 p}.Infinite

end TruthMines.WieferichNumbersAndAbcBounds
