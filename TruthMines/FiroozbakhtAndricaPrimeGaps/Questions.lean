import TruthMines.Frontier
import TruthMines.FiroozbakhtAndricaPrimeGaps.ImplicationHierarchy
import TruthMines.FiroozbakhtAndricaPrimeGaps.FiroozbakhtImpliesAndricaAndGranvilleBarrier

/-!
# Named Questions and Frontier for Firoozbakht's, Andrica's, Oppermann's, and Granville's Conjectures

Registers the open prime-gap conjectures (`Firoozbakht.firoozbakht_conjecture`,
`Andrica.andrica_conjecture`, `Oppermann.oppermann_conjecture`, and
`CramerConjecture.cramer_conjecture.variants.granville`) together with the unconditionally
proved implication and mutual-incompatibility theorems in
`TruthMines.FiroozbakhtAndricaPrimeGaps`.
-/

set_option autoImplicit false

namespace TruthMines.FiroozbakhtAndricaPrimeGaps

/-! ## Open Prime-Gap Conjectures -/

/-- **Firoozbakht's Conjecture (1982)**: `p_{n+1}^{1/(n+1)} < p_n^{1/n}` for all `n ≥ 1`. -/
@[open_question, search_keys "Firoozbakht conjecture" "Firoozbakht.firoozbakht_conjecture" "prime root sequence"]
def FiroozbakhtPrimeRootConjecture : Prop :=
  FiroozbakhtConjecture

/-- **Andrica's Conjecture (1986)**: `√p_{n+1} - √p_n < 1` for all `n ≥ 1`. -/
@[open_question, search_keys "Andrica conjecture" "Andrica.andrica_conjecture" "prime gap square root"]
def AndricaSquareRootPrimeGapConjecture : Prop :=
  AndricaConjecture

/-- **Oppermann's Conjecture (1882)**: Both `(m(m - 1), m^2)` and `(m^2, m(m + 1))` contain a
prime for every `m ≥ 2`. -/
@[open_question, search_keys "Oppermann conjecture" "Oppermann.oppermann_conjecture" "half-square prime intervals"]
def OppermannHalfSquareConjecture : Prop :=
  OppermannConjecture

/-- **Granville's Refinement of Cramér's Conjecture (1995)**:
`limsup_{n → ∞} (p_{n+1} - p_n) / (log p_n)^2 ≥ 2 e^{-γ}`. -/
@[open_question, search_keys "Granville conjecture" "CramerConjecture.cramer_conjecture.variants.granville" "Maier matrix prime gaps"]
def GranvilleCramerModelConjecture : Prop :=
  GranvilleCramerRefinementConjecture

/-! ## Unconditionally Settled Implication, Chebyshev, and Incompatibility Theorems -/

/-- **Firoozbakht Unconditionally Implies Andrica**: `FiroozbakhtConjecture → AndricaConjecture`
across all `n ≥ 1`, proved unconditionally via Chebyshev's `30`-adic bound and the certified
`169`-prime prefix table. -/
@[open_question, search_keys "Firoozbakht implies Andrica" "Firoozbakht conjecture" "Andrica conjecture"]
def FiroozbakhtImpliesAndricaTheorem : Prop :=
  FiroozbakhtConjecture → AndricaConjecture

theorem firoozbakhtImpliesAndricaTheorem_proved : FiroozbakhtImpliesAndricaTheorem :=
  firoozbakht_implies_andrica

/-- **Firoozbakht Unconditionally Implies Cramér's `O((log p_n)^2)` Bound**:
`FiroozbakhtConjecture → CramerBoundConjecture`. -/
@[open_question, search_keys "Firoozbakht implies Cramer" "Cramer conjecture" "prime gap upper bound"]
def FiroozbakhtImpliesCramerBoundTheorem : Prop :=
  FiroozbakhtConjecture → CramerBoundConjecture

theorem firoozbakhtImpliesCramerBoundTheorem_proved : FiroozbakhtImpliesCramerBoundTheorem :=
  firoozbakht_implies_cramer

/-- **Mutual Incompatibility of Firoozbakht's and Granville's Conjectures**:
`¬(FiroozbakhtConjecture ∧ GranvilleCramerRefinementConjecture)`, proved unconditionally
without assuming the Prime Number Theorem. -/
@[open_question, search_keys "Firoozbakht conjecture" "Granville conjecture" "prime gap incompatibility"]
def FiroozbakhtGranvilleIncompatibilityTheorem : Prop :=
  ¬(FiroozbakhtConjecture ∧ GranvilleCramerRefinementConjecture)

theorem firoozbakhtGranvilleIncompatibilityTheorem_proved :
    FiroozbakhtGranvilleIncompatibilityTheorem :=
  not_firoozbakht_and_granville

/-- **Oppermann Implies Andrica and Brocard**: `OppermannConjecture` unconditionally implies
both `AndricaConjecture` and `BrocardPrimeSquareConjecture`. -/
@[open_question, search_keys "Oppermann implies Andrica" "Oppermann implies Brocard" "Oppermann conjecture"]
def OppermannImpliesAndricaAndBrocardTheorem : Prop :=
  OppermannConjecture → AndricaConjecture ∧ BrocardPrimeSquareConjecture

theorem oppermannImpliesAndricaAndBrocardTheorem_proved :
    OppermannImpliesAndricaAndBrocardTheorem :=
  fun hopp => ⟨oppermann_implies_andrica hopp, oppermann_implies_brocard hopp⟩

/-- **Chebyshev's `30`-Adic Exponential Nth-Prime Bound**: For all `n ≥ 1` with `p_n ≥ 30`,
`(2^{14} · 3^9 · 5^5)^{⌊p_n / 30⌋ - 1} ≤ p_n^{n + 8}`. -/
@[open_question, search_keys "Chebyshev prime counting bound" "30-adic factorial" "nth prime lower bound"]
def ChebyshevThirtyAdicPrimePowerBoundTheorem : Prop :=
  ∀ n : ℕ, 1 ≤ n → 30 ≤ nthPrime n →
    chebyshevBase ^ (nthPrime n / 30 - 1) ≤ nthPrime n ^ (n + 8)

theorem chebyshevThirtyAdicPrimePowerBoundTheorem_proved :
    ChebyshevThirtyAdicPrimePowerBoundTheorem :=
  fun _ hn hp => chebyshevBase_pow_le_nthPrime_pow hn hp

#frontier

end TruthMines.FiroozbakhtAndricaPrimeGaps
