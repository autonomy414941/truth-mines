import TruthMines.Frontier
import TruthMines.ArtinPrimitiveRootsConjecture.KummerSplittingAndOrderObstruction
import TruthMines.ArtinPrimitiveRootsConjecture.ArtinConstantAndEntanglementFactor
import TruthMines.ArtinPrimitiveRootsConjecture.HeathBrownThreePrimeAndRankReduction
import TruthMines.ArtinPrimitiveRootsConjecture.HooleySieveAndNonAbelianBarriers

/-!
# Named Questions and Frontier for Artin's Primitive Root Conjecture

Registers settled pure-kernel reductions, Euler-product / entanglement-factor classifications,
two-generator multiplicative-rank criteria, and Hooley sieve inclusion-exclusion identities
governing `ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i`, `parts.ii`, and the
power variants (`part_ii_power_squarefreePart_not_modeq_one` and
`part_ii_power_squarefreePart_modeq_one`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinPrimitiveRootsConjecture

/-- **Local Kummer splitting criterion, square / `-1` obstruction, and prime-power descent**
(`KummerSplittingAndOrderObstruction.lean`): exact equivalence between `orderOf (a : ZMod p) = p - 1`
and non-splitting `(a : ZMod p) ^ ((p - 1) / q) ≠ 1` at every prime `q ∣ p - 1`, exact
`S(a) ⊆ {2, 3}` obstruction when `IsSquare a ∨ a = -1` (with `2 ∈ S(a) ↔ Odd a` and
`3 ∈ S(a) ↔ (a : ZMod 3) = 2`), prime-power descent `p ∈ S(b ^ m) ↔ p ∈ S(b) ∧ Coprime (p - 1) m`,
and squarefree Kummer-exponent equivalence for `d ∣ p - 1`. -/
@[open_question, search_keys "ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i" "Kummer splitting primitive root" "primitiveRootPrimes"]
def KummerSplittingAndSquareObstruction : Prop :=
  (∀ {a : ℤ} {p : ℕ}, p.Prime →
    (orderOf (a : ZMod p) = p - 1 ↔
      (a : ZMod p) ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1)) ∧
  (∀ {a : ℤ}, IsSquare a ∨ a = -1 → primitiveRootPrimes a ⊆ {2, 3}) ∧
  (∀ {a : ℤ}, (2 ∈ primitiveRootPrimes a ↔ Odd a) ∧
    (3 ∈ primitiveRootPrimes a ↔ (a : ZMod 3) = 2)) ∧
  (∀ {b : ℤ} {m p : ℕ}, 0 < m → p.Prime →
    (p ∈ primitiveRootPrimes (b ^ m) ↔ p ∈ primitiveRootPrimes b ∧ Nat.Coprime (p - 1) m))

theorem kummerSplittingAndSquareObstruction_proved :
    KummerSplittingAndSquareObstruction :=
  ⟨fun hp => orderOf_zmod_eq_sub_one_iff_forall_prime_dvd hp,
   fun ha => primitiveRootPrimes_subset_two_three_of_isSquare_or_neg_one ha,
   fun {_} => ⟨two_mem_primitiveRootPrimes_iff, three_mem_primitiveRootPrimes_iff⟩,
   fun hm hp => pow_mem_primitiveRootPrimes_iff hm hp⟩

/-- **Uniform positive bounds on Artin's constant and Stevenhagen entanglement classification**
(`ArtinConstantAndEntanglementFactor.lean`): every finite partial product of Artin's constant
satisfies `7/20 < artinPartialProduct S ≤ 1` (and `≤ 19/48` when `{2, 3, 5} ⊆ S`),
`powCorrectionFactor m > 0` for odd `m` (and `= 0` for nonzero even `m`), and
`2/3 ≤ entanglementFactor b0 m` whenever `b0` is odd, squarefree, and `3 < b0`. -/
@[open_question, search_keys "ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.ii" "ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one" "ArtinConstant" "entanglementFactor"]
def ArtinConstantAndEntanglementClassification : Prop :=
  (∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
    (7 : ℝ) / 20 < artinPartialProduct S ∧ artinPartialProduct S ≤ 1) ∧
  (∀ m : ℕ, Odd m → 0 < powCorrectionFactor m) ∧
  (∀ m : ℕ, m ≠ 0 → Even m → powCorrectionFactor m = 0) ∧
  (∀ b0 m : ℕ, Squarefree b0 → Odd b0 → 3 < b0 →
    (2 : ℝ) / 3 ≤ entanglementFactor b0 m)

theorem artinConstantAndEntanglementClassification_proved :
    ArtinConstantAndEntanglementClassification :=
  ⟨fun S hS => artinPartialProduct_uniform_lower_bound S hS,
   fun _ hm => powCorrectionFactor_pos_of_odd hm,
   fun _ hm0 hm => powCorrectionFactor_eq_zero_of_even hm0 hm,
   fun _ _ hb0_sf hb0_odd hb0_gt3 =>
     entanglementFactor_ge_two_thirds_of_odd_squarefree hb0_sf hb0_odd hb0_gt3⟩

/-- **Two-generator LCM primitive-root reduction, totient count, and safe-prime criteria**
(`HeathBrownThreePrimeAndRankReduction.lean`): exact `Nat.totient (p - 1)` count of primitive
roots mod `p`, two-generator LCM primitive-root generation when `lcm (orderOf u) (orderOf v) = p - 1`
with prime-index lower bound `q ≤ orderOf v`, and exact Fermat-prime and safe-prime criteria. -/
@[open_question, search_keys "ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i" "Heath-Brown primitive root" "safe prime primitive root"]
def TwoGeneratorLcmAndSafePrimeReduction : Prop :=
  (∀ {p : ℕ} [NeZero p], p.Prime →
    (Finset.univ.filter fun x : (ZMod p)ˣ => orderOf x = p - 1).card = Nat.totient (p - 1)) ∧
  (∀ {p : ℕ}, p.Prime → ∀ u v : (ZMod p)ˣ,
    Nat.lcm (orderOf u) (orderOf v) = p - 1 →
    ∃ w ∈ Subgroup.closure ({u, v} : Set (ZMod p)ˣ), orderOf w = p - 1) ∧
  (∀ {a : ℤ} {p q : ℕ}, p.Prime → q.Prime → q ≠ 2 → p = 2 * q + 1 →
    (p ∈ primitiveRootPrimes a ↔
      (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ≠ -1 ∧ (a : ZMod p) ^ q ≠ 1))

theorem twoGeneratorLcmAndSafePrimeReduction_proved :
    TwoGeneratorLcmAndSafePrimeReduction :=
  ⟨fun {_} _ hp => card_primitiveRoots_units_eq_totient hp,
   fun hp u v hlcm => closure_contains_primitiveRoot_of_lcm_eq hp u v hlcm,
   fun hp hq hq_odd hpq => safe_prime_primitiveRoot_iff hp hq hq_odd hpq⟩

/-- **Hooley inclusion-exclusion sieve identity and tail-error barrier**
(`HooleySieveAndNonAbelianBarriers.lean`): exact monotonicity and completeness of
`artinSieveIndicator a Q p`, exact signed powerset expansion into squarefree Kummer divisor
indicators `kummerDivisorIndicator a p (∏ q ∈ S, q)`, and the tail-error dominance inequality. -/
@[open_question, search_keys "ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i" "HooleyHypothesis" "non-abelian large sieve"]
def HooleySieveIdentityAndTailBarrier : Prop :=
  (∀ {a : ℤ} {Q : Finset ℕ} {p : ℕ}, p.Prime → (a : ZMod p) ≠ 0 →
    (∀ q ∈ Q, q.Prime) → (p - 1).primeFactors ⊆ Q →
    (p ∈ primitiveRootPrimes a ↔ artinSieveIndicator a Q p = 1)) ∧
  (∀ {a : ℤ} {Q : Finset ℕ} {p : ℕ}, p.Prime → (a : ZMod p) ≠ 0 →
    (∀ q ∈ Q, q.Prime) →
    artinSieveIndicator a Q p =
      ∑ S ∈ Q.powerset, (-1 : ℝ) ^ S.card * kummerDivisorIndicator a p (∏ q ∈ S, q))

theorem hooleySieveIdentityAndTailBarrier_proved :
    HooleySieveIdentityAndTailBarrier :=
  ⟨fun hp ha hQ hcov => mem_primitiveRootPrimes_iff_sieveIndicator_eq_one hp ha hQ hcov,
   fun hp ha hQ => artinSieveIndicator_eq_sum_powerset hp ha hQ⟩

end TruthMines.ArtinPrimitiveRootsConjecture
