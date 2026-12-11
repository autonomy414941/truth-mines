import TruthMines.Frontier
import TruthMines.PillaiPerfectPowerGaps.Defs
import TruthMines.PillaiPerfectPowerGaps.WaldschmidtAbcAndNairHallReductions
import TruthMines.PillaiPerfectPowerGaps.PolynomialPillaiTheorem
import TruthMines.PillaiPerfectPowerGaps.FixedBaseSieveAndLocalBarriers

set_option autoImplicit false

namespace TruthMines.PillaiPerfectPowerGaps

open Polynomial

/-!
# Named Frontier Questions and Settled Theorems on Pillai's Conjecture (`a^x - b^y = c`)

Registers the machine-checked reductions, function-field resolution, fixed-base classifications,
and local-obstruction barriers proved in `TruthMines.PillaiPerfectPowerGaps`, together with the
open frontier formulations of Pillai's conjecture.
-/

/-! ## Settled questions -/

/-- Exact three-way non-weakening equivalence between Pillai's 4-tuple formulation (1936),
perfect-power pair formulation (1945), and the divergence of consecutive perfect-power gaps
(OEIS A001597). -/
@[open_question, search_keys "Pillai's conjecture" "A001597" "differences of perfect powers"]
def PillaiThreeWayFormulationEquivalence : Prop :=
  (PillaiTupleConjecture ↔ PillaiPowerPairConjecture) ∧
    (PillaiPowerPairConjecture ↔ PerfectPowerGapsTendToInfinity)

theorem pillaiThreeWayFormulationEquivalence_proved : PillaiThreeWayFormulationEquivalence :=
  ⟨pillaiTupleConjecture_iff_powerPairConjecture,
   pillaiPowerPairConjecture_iff_gapsTendToInfinity⟩

/-- Conditional reductions of Pillai's conjecture: Waldschmidt's `abc` reduction at rational
exponent `ε = 1 / 10` (`arXiv:0908.4031v1`, Section 6.1) and Mohan Nair's Weak Hall reduction to
fixed-single-exponent superelliptic finiteness (*Quart. J. Math. Oxford* 29:483–487, 1978). -/
@[open_question, search_keys "Pillai's conjecture" "Waldschmidt" "Mohan Nair" "Hall's conjecture" "abc conjecture"]
def WaldschmidtAbcAndNairHallPillaiReductions : Prop :=
  (AbcAtOneTenth → PillaiTupleConjecture) ∧
    (WeakHallConjecture →
      (∀ c m : ℕ, 1 ≤ c → 2 ≤ m → { t ∈ pillaiTupleSet c | t.2.2.1 = m }.Finite) →
      (∀ c m : ℕ, 1 ≤ c → 2 ≤ m → { t ∈ pillaiTupleSet c | t.2.2.2 = m }.Finite) →
      PillaiTupleConjecture)

theorem waldschmidtAbcAndNairHallPillaiReductions_proved :
    WaldschmidtAbcAndNairHallPillaiReductions :=
  ⟨pillaiTupleConjecture_of_abcAtOneTenth,
   pillaiTupleConjecture_of_weakHall_and_fixedExponentFiniteness⟩

/-- Quantitative Polynomial Pillai Theorem over `ℚ[X]` (sharpening Heintze, *Glasnik Mat.*
58:67–74, 2023, `arXiv:2201.10964`): for every nonzero polynomial `F ∈ ℚ[X]`, only finitely many
4-tuples `(n, m, deg P, deg Q)` arise from non-constant solutions `P^n - Q^m = F` (`n, m ≥ 2`). -/
@[open_question, search_keys "Pillai's conjecture for polynomials" "Heintze" "P^n - Q^m = F"]
def QuantitativePolynomialPillaiOverRat : Prop :=
  ∀ F : ℚ[X], F ≠ 0 → (polyPillaiInvariantSet ℚ F).Finite

theorem quantitativePolynomialPillaiOverRat_proved : QuantitativePolynomialPillaiOverRat :=
  fun _ hF => polyPillaiInvariantSet_finite hF

/-- Complete positive-integer classifications of all three Stroeker–Tijdeman / Pillai (1936/1982)
double-collision `(2^x, 3^y)` equations (`c ∈ {-1, 5, 13}`). -/
@[open_question, search_keys "2^x - 3^y" "Stroeker Tijdeman" "Pillai 1936" "256 - 243 = 13"]
def StroekerTijdemanPillaiDoubleCollisionClassifications : Prop :=
  (∀ x y : ℕ, (1 ≤ x ∧ 1 ≤ y ∧ 2 ^ x + 1 = 3 ^ y) ↔ (x, y) = (1, 1) ∨ (x, y) = (3, 2)) ∧
    (∀ x y : ℕ, (1 ≤ x ∧ 1 ≤ y ∧ 3 ^ y + 5 = 2 ^ x) ↔ (x, y) = (3, 1) ∨ (x, y) = (5, 3)) ∧
    (∀ x y : ℕ, (1 ≤ x ∧ 1 ≤ y ∧ 3 ^ y + 13 = 2 ^ x) ↔ (x, y) = (4, 1) ∨ (x, y) = (8, 5))

theorem stroekerTijdemanPillaiDoubleCollisionClassifications_proved :
    StroekerTijdemanPillaiDoubleCollisionClassifications :=
  ⟨three_pow_sub_two_pow_eq_one_iff,
   two_pow_sub_three_pow_eq_five_iff,
   two_pow_sub_three_pow_eq_thirteen_iff⟩

/-- Universal failure of local-to-global modular congruence obstructions for Pillai equations:
for every gap `c ≥ 1`, modulus `M ≥ 1`, and threshold `B ≥ 2`, arbitrarily large four-variable
tuples `(a, b, x, y)` satisfy `b^y + c ≡ a^x [MOD M]` with `a ≠ b`. -/
@[open_question, search_keys "Pillai's conjecture" "local obstruction" "a^x - b^y = c mod M"]
def PillaiUniversalLocalObstructionFailure : Prop :=
  ∀ c M B : ℕ, 1 ≤ c → 1 ≤ M → 2 ≤ B →
    ∃ a b x y : ℕ,
      B ≤ a ∧ B ≤ b ∧ B ≤ x ∧ B ≤ y ∧ a ≠ b ∧ b ^ y + c ≡ a ^ x [MOD M]

theorem pillaiUniversalLocalObstructionFailure_proved : PillaiUniversalLocalObstructionFailure :=
  exists_arbitrarily_large_pillai_local_solutions

/-! ## Open questions -/

/-- **Pillai's Conjecture (1936 / 1945)**:
For every fixed integer `c ≥ 1`, the Diophantine equation `b^y + c = a^x` admits only finitely
many integer solutions with `a ≥ 2, b ≥ 2, x ≥ 2, y ≥ 2` (equivalently, consecutive gaps in the
sequence of perfect powers `A001597` tend to infinity). -/
@[open_question, search_keys "Pillai's conjecture" "A001597" "a^x - b^y = c" "perfect powers"]
def PillaiConjecture : Prop :=
  PillaiTupleConjecture

/-- **Unique Solution Conjecture for Gap `c = 2` (`a^x - b^y = 2`, OEIS A076427)**:
The smallest open single-gap instance of Pillai's conjecture asserts that `3^3 - 5^2 = 27 - 25 = 2`
is the unique integer solution to `b^y + 2 = a^x` with `a, b, x, y ≥ 2`. -/
@[open_question, search_keys "a^x - b^y = 2" "3^3 - 5^2 = 2" "A076427" "Pillai's conjecture"]
def PillaiGapTwoUniqueSolutionConjecture : Prop :=
  ∀ t : ℕ × ℕ × ℕ × ℕ, IsPillaiTuple 2 t ↔ t = (3, 5, 3, 2)

/-- **Uniform Multiplicity Conjecture Outside `(x, y) = (2, 2)`**:
Whereas `exists_finset_subset_pillaiPowerPairSet_card_eq` proves that including `(x, y) = (2, 2)`
produces arbitrarily large solution counts as `c = 2^(2m + 3)` varies, restricting to exponents
`(x, y) ≠ (2, 2)` is conjectured to admit a uniform cardinality bound across all gaps `c ≥ 1`. -/
@[open_question, search_keys "Pillai's conjecture" "number of solutions to a^x - b^y = c" "Waldschmidt"]
def PillaiNonQuadraticUniformMultiplicityConjecture : Prop :=
  ∃ M : ℕ, ∀ c : ℕ, 1 ≤ c →
    ∃ F : Finset (ℕ × ℕ × ℕ × ℕ),
      F.card ≤ M ∧
      { t ∈ pillaiTupleSet c | ¬ (t.2.2.1 = 2 ∧ t.2.2.2 = 2) } ⊆
        (↑F : Set (ℕ × ℕ × ℕ × ℕ))

end TruthMines.PillaiPerfectPowerGaps
