import TruthMines.Frontier
import TruthMines.MersenneAndFermatPrimes.FermatDivisorLawsAndPepinCriterion
import TruthMines.MersenneAndFermatPrimes.SquarefreenessAndWieferichBarriers
import TruthMines.MersenneAndFermatPrimes.MersenneWagstaffAndDoubleMersenneBarriers

/-!
# Open Questions and Non-Weakening Frontier Reductions for Mersenne and Fermat Primes

This module registers the primary open problems on Mersenne numbers `M_p = 2^p - 1` and Fermat
numbers `F_n = 2^{2^n} + 1` with `@[open_question, search_keys ...]` and proves sharp,
non-weakening equivalences and conditional reductions connecting them to the structural theorems
and pure-kernel certificates in:

- `FermatDivisorLawsAndPepinCriterion.lean`
- `SquarefreenessAndWieferichBarriers.lean`
- `MersenneWagstaffAndDoubleMersenneBarriers.lean`
-/

set_option autoImplicit false

namespace TruthMines.MersenneAndFermatPrimes

/-! ## Open Frontier I: Infinitude of Mersenne Primes -/

/-- **Lenstra–Pomerance–Wagstaff / Classical Mersenne Infinitude Conjecture**
(*Formal Conjectures* `Mersenne.infinitely_many_mersenne_primes`): there exist infinitely many
exponents `p` such that `M_p = 2^p - 1` is prime. -/
@[open_question, search_keys "Mersenne.infinitely_many_mersenne_primes" "infinitely many Mersenne primes" "Lenstra-Pomerance-Wagstaff"]
def InfinitelyManyMersennePrimesConjecture : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime (mersenneNumber p)

/-- Non-weakening restriction to prime exponents: `M_p` is prime infinitely often if and only if
there exist arbitrarily large prime exponents `p` with `M_p` prime. -/
theorem infinitelyManyMersennePrimes_iff_prime_exponents :
    InfinitelyManyMersennePrimesConjecture ↔
      ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime (mersenneNumber p) := by
  constructor
  · intro h N
    rcases h N with ⟨p, hpN, hMp⟩
    exact ⟨p, hpN, prime_of_mersenneNumber_prime hMp, hMp⟩
  · intro h N
    rcases h N with ⟨p, hpN, _, hMp⟩
    exact ⟨p, hpN, hMp⟩

/-! ## Open Frontier II: Finiteness of Fermat Primes Above `F_4 = 65537` -/

/-- **Eisenstein–Hardy–Wright Fermat Compositeness Conjecture**
(*Formal Conjectures* `Fermat.fermat_number_are_composite`, dual to `Fermat.infinite_fermat_primes`):
every Fermat number `F_n = 2^{2^n} + 1` with `n ≥ 5` is composite, so `3, 5, 17, 257, 65537` are
the only Fermat primes. -/
@[open_question, search_keys "Fermat.fermat_number_are_composite" "Fermat.infinite_fermat_primes" "Fermat primes"]
def FinitelyManyFermatPrimesConjecture : Prop :=
  ∀ n : ℕ, 5 ≤ n → ¬ Nat.Prime (fermatNumber n)

/-- **Non-Weakening Pépin Reduction to the Unfactored Frontier `n ≥ 14`**: because `F_5` through
`F_{13}` are certified composite in pure kernel (`fermatNumber_prime_iff_le_four_below_fourteen`)
and Pépin's test (`pepin_primality_iff`) is an exact equivalence, `FinitelyManyFermatPrimesConjecture`
holds if and only if `(3 : ZMod F_n)^{2^{2^n - 1}} ≠ -1` for every `n ≥ 14`. -/
theorem finitelyManyFermatPrimes_iff_pepin_above_thirteen :
    FinitelyManyFermatPrimesConjecture ↔
      ∀ n : ℕ, 14 ≤ n → (3 : ZMod (fermatNumber n)) ^ (2 ^ (2 ^ n - 1)) ≠ -1 := by
  constructor
  · intro h n hn14 hpepin
    have hn5 : 5 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    exact h n hn5 ((pepin_primality_iff hn1).mpr hpepin)
  · intro h n hn5 hprime
    by_cases hn13 : n ≤ 13
    · have hle4 : n ≤ 4 := (fermatNumber_prime_iff_le_four_below_fourteen hn13).mp hprime
      omega
    · have hn14 : 14 ≤ n := by omega
      have hn1 : 1 ≤ n := by omega
      exact h n hn14 ((pepin_primality_iff hn1).mp hprime)

/-! ## Open Frontier III: Jakóbczyk's Squarefreeness Hypothesis on `F_n` and Prime-Index `M_p` -/

/-- **Jakóbczyk's Squarefreeness Hypothesis (1951; Klaška *INTEGERS* 26 (2026), #A77)**
(*Formal Conjectures* `Fermat.exists_fermat_not_squarefree` and
`Mersenne.squarefree_mersenne_of_prime`): every Fermat number `F_n` (`n : ℕ`) and every
prime-index Mersenne number `M_p` (`p` prime) is square-free. -/
@[open_question, search_keys "Fermat.exists_fermat_not_squarefree" "Mersenne.squarefree_mersenne_of_prime" "Jakobczyk hypothesis" "Klaska 2026"]
def JakobczykSquarefreeFermatAndMersenneConjecture : Prop :=
  (∀ n : ℕ, Squarefree (fermatNumber n)) ∧
    (∀ p : ℕ, Nat.Prime p → Squarefree (mersenneNumber p))

/-- **Exact Wieferich Multiplicative-Order Equivalence for Jakóbczyk's Hypothesis**
(Klaška *INTEGERS* 26 (2026), #A77, Theorems 4–5 + Mersenne duality): every `F_n` and every
prime-index `M_p` is square-free if and only if no Wieferich prime `q` (`2^{q-1} ≡ 1 (mod q^2)`)
has multiplicative order `ord_q(2)` equal to either a power of two `2^{n+1}` (`n ≥ 0`) or a prime
`p`. -/
theorem jakobczykSquarefree_iff_no_wieferich_power_two_or_prime_order :
    JakobczykSquarefreeFermatAndMersenneConjecture ↔
      (∀ n q : ℕ, Nat.Prime q → IsWieferichPrime q →
        orderOf (2 : ZMod q) ≠ 2 ^ (n + 1)) ∧
      (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → IsWieferichPrime q →
        orderOf (2 : ZMod q) ≠ p) := by
  constructor
  · rintro ⟨hF, hM⟩
    refine ⟨fun n q hq hw hord => ?_, fun p q hp hq hw hord => ?_⟩
    · have hsq : q ^ 2 ∣ fermatNumber n :=
        (prime_sq_dvd_fermatNumber_iff hq).mpr ⟨hw, hord⟩
      have hFsf := hF n
      rw [Nat.squarefree_iff_prime_squarefree] at hFsf
      apply hFsf q hq
      rwa [← sq]
    · have hq_ne2 : q ≠ 2 := fun h2 => not_isWieferichPrime_two (h2 ▸ hw)
      have : Fact (Nat.Prime q) := ⟨hq⟩
      have hpow1 : (2 : ZMod q) ^ p = 1 := by
        rw [← hord]
        exact pow_orderOf_eq_one (2 : ZMod q)
      have hq_dvd : q ∣ mersenneNumber p := by
        rw [← ZMod.natCast_eq_zero_iff]
        unfold mersenneNumber
        rw [Nat.cast_sub (Nat.one_le_pow p 2 (by decide)), Nat.cast_pow, Nat.cast_two,
          Nat.cast_one, hpow1, sub_self]
      have hsq : q ^ 2 ∣ mersenneNumber p :=
        (prime_sq_dvd_mersenne_prime_index_iff hp hq).mpr ⟨hq_dvd, hw⟩
      have hMsf := hM p hp
      rw [Nat.squarefree_iff_prime_squarefree] at hMsf
      apply hMsf q hq
      rwa [← sq]
  · rintro ⟨hnoF, hnoM⟩
    refine ⟨fun n => squarefree_of_no_prime_sq_dvd fun q hq hsq => ?_,
      fun p hp => squarefree_of_no_prime_sq_dvd fun q hq hsq => ?_⟩
    · rcases (prime_sq_dvd_fermatNumber_iff hq).mp hsq with ⟨hw, hord⟩
      exact hnoF n q hq hw hord
    · rcases (prime_sq_dvd_mersenne_prime_index_iff hp hq).mp hsq with ⟨hq_dvd, hw⟩
      by_cases hp2 : p = 2
      · subst hp2
        have hq3 : q ∣ 3 := hq_dvd
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3 with h1 | rfl
        · exact hq.ne_one h1
        · have hnot : ((2 : ℕ) : ZMod (3 ^ 2)) ^ (3 - 1) ≠ 1 := by decide
          exact hnot hw.2.2
      · have hord := (mersenne_prime_index_divisor_laws hp hp2 hq hq_dvd).1
        exact hnoM p q hp hq hw hord

/-- **Beeger's Wieferich Uniqueness Conjecture** (`{1093, 3511}` are the only base-`2` Wieferich
primes) unconditionally implies `JakobczykSquarefreeFermatAndMersenneConjecture`. -/
theorem beeger_implies_jakobczykSquarefree
    (hbeeger : ∀ q : ℕ, IsWieferichPrime q → q = 1093 ∨ q = 3511) :
    JakobczykSquarefreeFermatAndMersenneConjecture :=
  beeger_conjecture_implies_fermat_and_mersenne_squarefree hbeeger

/-! ## Open Frontier IV: Bateman–Selfridge–Wagstaff New Mersenne Conjecture (1989) -/

/-- **Bateman–Selfridge–Wagstaff New Mersenne Conjecture** (*Amer. Math. Monthly* 96 (1989),
125–128; Wagstaff *J. Integer Seq.* 28 (2025), Article 25.7.2; *Formal Conjectures*
`Mersenne.new_mersenne_conjecture`): for every odd integer `p ≥ 3`, if any two of
`IsNewMersenneExponentShape p`, `Nat.Prime (mersenneNumber p)`, and `Nat.Prime (wagstaffNumber p)`
hold, then so does the third. -/
@[open_question, search_keys "Mersenne.new_mersenne_conjecture" "New Mersenne Conjecture" "Bateman-Selfridge-Wagstaff" "A107360"]
def NewMersenneConjecture : Prop :=
  ∀ p : ℕ, 3 ≤ p → Odd p → NewMersenneConjectureAt p

/-- **Non-Weakening Reduction to Prime Exponents `p > 127`**: because all odd `3 ≤ p ≤ 127`
(including all nine known triple-coincidence primes in OEIS A107360, `W_{61}`, and the 38-digit
`W_{127}`) are verified in pure kernel (`newMersenneConjecture_holds_up_to_hundred_twenty_seven`)
and composite odd `p` admit neither Mersenne nor Wagstaff primes, `NewMersenneConjecture` is
equivalent without loss to prime exponents `p > 127`. -/
theorem newMersenneConjecture_iff_prime_above_hundred_twenty_seven :
    NewMersenneConjecture ↔
      ∀ p : ℕ, 127 < p → Nat.Prime p → NewMersenneConjectureAt p := by
  constructor
  · intro h p hp_gt hp_prime
    have hp_ne2 : p ≠ 2 := by omega
    have hp_odd : Odd p := hp_prime.eq_two_or_odd'.resolve_left hp_ne2
    exact h p (by omega) hp_odd
  · intro h p hp3 hodd
    by_cases hp_le : p ≤ 127
    · exact newMersenneConjecture_holds_up_to_hundred_twenty_seven hp3 hp_le hodd
    · by_cases hp_prime : Nat.Prime p
      · exact h p (by omega) hp_prime
      · have hnotM : ¬ Nat.Prime (mersenneNumber p) :=
          fun hM => hp_prime (prime_of_mersenneNumber_prime hM)
        have hnotW : ¬ Nat.Prime (wagstaffNumber p) :=
          fun hW => hp_prime (odd_prime_of_wagstaffNumber_prime hp3 hodd hW)
        exact ⟨fun h1 => False.elim (hnotM h1.2),
          fun h2 => False.elim (hnotW h2.2),
          fun h3 => False.elim (hnotM h3.1)⟩

/-! ## Open Frontier V: Catalan–Mersenne Tower `c_5` and Double-Mersenne Primes Above `p = 31` -/

/-- **Catalan's Fifth Mersenne Tower Question (1876)** (*Formal Conjectures*
`Mersenne.catalans_mersenne_conjecture`, first unresolved term `c_5 = 2^{2^{127} - 1} - 1`, OEIS
A007013): whether `c_5 = M_{M_{127}}` is prime. -/
@[open_question, search_keys "Mersenne.catalans_mersenne_conjecture" "Catalan-Mersenne" "A007013"]
def CatalanMersenneFifthPrimeConjecture : Prop :=
  Nat.Prime (catalanMersenne 5)

/-- **Existence of a Fifth Double-Mersenne Prime (`M_{M_p}` for `p ≥ 61`)** (OEIS A263686):
whether there exists any exponent `p ≥ 61` for which `M_{M_p} = 2^{2^p - 1} - 1` is prime
(starting at the first open candidate `M_{M_{61}} = 2^{2305843009213693951} - 1`). -/
@[open_question, search_keys "double Mersenne prime" "A263686" "Catalan-Mersenne"]
def DoubleMersenneAboveThirtyOneExistenceQuestion : Prop :=
  ∃ p : ℕ, 61 ≤ p ∧ Nat.Prime (doubleMersenneNumber p)

/-- **Complete Double-Mersenne Frontier Split**: for every `n : ℕ`, `M_{M_n}` is prime if and only
if either `n ∈ {2, 3, 5, 7}` (giving the four known double-Mersenne primes `7, 127, 2^{31}-1,
2^{127}-1`) or `n ≥ 61` is a prime Mersenne-prime exponent (`Nat.Prime n ∧ Nat.Prime M_n`) with
`M_{M_n}` prime. -/
theorem doubleMersenne_prime_frontier_split (n : ℕ) :
    Nat.Prime (doubleMersenneNumber n) ↔
      (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7) ∨
        (61 ≤ n ∧ Nat.Prime n ∧ Nat.Prime (mersenneNumber n) ∧
          Nat.Prime (doubleMersenneNumber n)) := by
  by_cases hn61 : n < 61
  · constructor
    · intro h
      exact Or.inl ((doubleMersenne_prime_iff_below_sixty_one hn61).mp h)
    · rintro (hmem | ⟨hge, _⟩)
      · exact (doubleMersenne_prime_iff_below_sixty_one hn61).mpr hmem
      · omega
  · have hge61 : 61 ≤ n := by omega
    constructor
    · intro hMM
      have hM : Nat.Prime (mersenneNumber n) := prime_of_mersenneNumber_prime hMM
      have hn_p : Nat.Prime n := prime_of_mersenneNumber_prime hM
      exact Or.inr ⟨hge61, hn_p, hM, hMM⟩
    · rintro (hmem | ⟨_, _, _, hMM⟩)
      · rcases hmem with rfl | rfl | rfl | rfl <;> omega
      · exact hMM

/-- Primality of Catalan's fifth term `c_5 = M_{M_{127}}` settles
`DoubleMersenneAboveThirtyOneExistenceQuestion` affirmatively at `p = 127`. -/
theorem catalanMersenneFifth_implies_doubleMersenneAboveThirtyOne
    (h : CatalanMersenneFifthPrimeConjecture) :
    DoubleMersenneAboveThirtyOneExistenceQuestion := by
  refine ⟨127, by decide, ?_⟩
  have heq : doubleMersenneNumber 127 = catalanMersenne 5 := rfl
  rwa [heq]

/-! ## Open Frontier VI: Chen's 2025 Smallest-Modulus Conjecture & Wagstaff's Order Barrier -/

/-- **Xinyao Chen's 2025 Mersenne Conjecture** (Wagstaff, *J. Integer Seq.* 28 (2025),
Article 25.7.2, Conjecture 2): for every Mersenne prime `M_p`, `M_p` is the smallest Mersenne prime
congruent to `1` modulo `p`. -/
@[open_question, search_keys "Two Mersenne Prime Conjectures" "Wagstaff 2025" "Xinyao Chen" "Article 25.7.2"]
def ChenMersenneSmallestModulusConjecture : Prop :=
  ∀ p : ℕ, ChenMersenneConjectureAt p

/-- **Wagstaff's Non-Weakening Multiplicative-Order Equivalence for Chen's Conjecture**
(*J. Integer Seq.* 28 (2025), §3): `ChenMersenneSmallestModulusConjecture` holds if and only if
for every pair of Mersenne-prime exponents `q < p`, `ord_p(2)` does not divide `q - 1`. -/
theorem chenMersenneSmallestModulus_iff_orderOf_barrier :
    ChenMersenneSmallestModulusConjecture ↔
      ∀ p q : ℕ, q < p →
        Nat.Prime (mersenneNumber p) → Nat.Prime (mersenneNumber q) →
          ¬ (orderOf (2 : ZMod p) ∣ (q - 1)) := by
  constructor
  · intro h p q hq_lt hMp hMq hdvd
    have hp : Nat.Prime p := prime_of_mersenneNumber_prime hMp
    have hq : Nat.Prime q := prime_of_mersenneNumber_prime hMq
    have hq2 : 2 ≤ q := hq.two_le
    have hp_ne2 : p ≠ 2 := by omega
    have hmod : mersenneNumber q % p = 1 :=
      (mersenne_mod_eq_one_iff_orderOf_dvd_pred hp hp_ne2 (by omega)).mpr hdvd
    exact h p hMp ⟨q, hq_lt, hMq, hmod⟩
  · intro hord p hMp ⟨q, hq_lt, hMq, hmod⟩
    have hp : Nat.Prime p := prime_of_mersenneNumber_prime hMp
    have hq : Nat.Prime q := prime_of_mersenneNumber_prime hMq
    have hq2 : 2 ≤ q := hq.two_le
    have hp_ne2 : p ≠ 2 := by omega
    have hdvd : orderOf (2 : ZMod p) ∣ (q - 1) :=
      (mersenne_mod_eq_one_iff_orderOf_dvd_pred hp hp_ne2 (by omega)).mp hmod
    exact hord p q hq_lt hMp hMq hdvd

/-- **Global Double-Mersenne Obstruction to Chen's Conjecture at Open Frontiers `p = 89, 107`**
(Wagstaff *J. Integer Seq.* 28 (2025), §3): `ChenMersenneSmallestModulusConjecture` is incompatible
with `Nat.Prime M_{M_{89}}` (given `Nat.Prime M_{19937}`) and with `Nat.Prime M_{M_{107}}` (given
`Nat.Prime M_{86243}`). -/
theorem chenMersenne_incompatible_with_open_doubleMersenne_frontiers
    (hchen : ChenMersenneSmallestModulusConjecture) :
    ¬ Nat.Prime (doubleMersenneNumber 13) ∧
    (Nat.Prime (mersenneNumber 19937) → ¬ Nat.Prime (doubleMersenneNumber 89)) ∧
    (Nat.Prime (mersenneNumber 86243) → ¬ Nat.Prime (doubleMersenneNumber 107)) := by
  rcases wagstaff_doubleMersenne_chen_frontier_barriers with
    ⟨⟨_, _, _, h13⟩, ⟨_, _, _, h89⟩, ⟨_, _, _, h107⟩⟩
  exact ⟨h13 (hchen (mersenneNumber 13)),
    fun hM19937 => h89 hM19937 (hchen (mersenneNumber 89)),
    fun hM86243 => h107 hM86243 (hchen (mersenneNumber 107))⟩

end TruthMines.MersenneAndFermatPrimes
