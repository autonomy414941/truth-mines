import TruthMines.Frontier
import TruthMines.SchinzelHypothesisH.MainTheorems

/-!
# Named Questions and Frontier for Schinzel's Hypothesis H

Registers both the settled structural, decidability, reduction, and barrier theorems proved in
`TruthMines.SchinzelHypothesisH` and the landmark open conjectures (`HypothesisH`,
`BunyakovskyConjecture`, `DicksonConjecture`) in `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.SchinzelHypothesisH

open Polynomial

/-! ## Settled questions (reductions, decidability, unconditional slice, and barriers) -/

/-- **Non-Weakening Equivalence of Single-Witness, Standard, `ℚ`-Irreducible, and Coprime-Progression
Schinzel Hypothesis H**:
All four formulations of Schinzel's Hypothesis H (`HypothesisH`, `HypothesisHQ`,
`HypothesisHAtLeastOneNat`, `HypothesisHCoprimeProgressionsDistinct`) are strictly equivalent. -/
@[open_question, search_keys "Schinzel hypothesis H equivalences" "Schinzel Sierpinski 1958 reductions" "coprime arithmetic progressions Schinzel hypothesis H"]
def SchinzelFourWayEquivalence : Prop :=
  (HypothesisH ↔ HypothesisHQ) ∧
  (HypothesisH ↔ HypothesisHAtLeastOneNat) ∧
  (HypothesisH ↔ HypothesisHCoprimeProgressionsDistinct)

theorem schinzelFourWayEquivalence_proved :
    SchinzelFourWayEquivalence :=
  schinzel_four_way_equivalence

/-- **Exact `(D + 1)`-Point Consecutive-Evaluation GCD Decidability of Condition `(S)`**:
For every finite family `F ⊆ ℤ[X]` with positive leading coefficients and every starting integer
`a ∈ ℤ`, `F` has no fixed prime divisor if and only if the `(D + 1)`-point consecutive evaluation
GCD `windowGcd F a` (`D = deg(∏_{f ∈ F} f)`) equals `1`. -/
@[open_question, search_keys "Schinzel fixed prime divisor finite GCD criterion" "Bateman Horn local root count positivity" "Polya Ostrowski fixed divisor polynomial"]
def SchinzelConditionSFiniteWindowGcdCriterion : Prop :=
  ∀ (F : Finset ℤ[X]), (∀ f ∈ F, 0 < f.leadingCoeff) → ∀ (a : ℤ),
    HasNoFixedPrimeDivisor F ↔ windowGcd F a = 1

theorem schinzelConditionSFiniteWindowGcdCriterion_proved :
    SchinzelConditionSFiniteWindowGcdCriterion :=
  fun _ hlc a => (schinzel_fixed_divisor_gcd_and_degree_criterion hlc a).1

/-- **Unconditional Single-Linear-Polynomial Case of Schinzel's Hypothesis H**:
Every singleton Schinzel tuple `{f}` of degree `1` takes positive prime values at infinitely many
`n : ℕ`. -/
@[open_question, search_keys "Dirichlet theorem primes in arithmetic progression Schinzel H" "linear Bunyakovsky conjecture"]
def SchinzelLinearSingletonSlice : Prop :=
  ∀ f : ℤ[X], IsSchinzelTupleZ {f} → f.natDegree = 1 →
    Set.Infinite {n : ℕ | IsPositivePrimeInt (f.eval (n : ℤ))}

theorem schinzelLinearSingletonSlice_proved :
    SchinzelLinearSingletonSlice :=
  schinzel_linear_singleton_holds_unconditionally

/-- **Selberg–Bombieri Sub-Exhaustive Sieve Parity Blindness Barrier for `k`-Tuples**:
For every arity `k ≥ 1` and every finite set `S` of at least two primes, every sieve linear
functional of level `< |S|` takes identical values on the prime-bearing ensemble
`targetParityEnsemble k S` and on the zero-prime opposite-parity ensemble
`oppositeParityEnsemble k S` (which contains `(k + 1)`-almost-prime witnesses). -/
@[open_question, search_keys "Selberg parity barrier Schinzel hypothesis H" "Bombieri asymptotic sieve parity problem prime tuples" "Halberstam Richert weighted sieve parity barrier"]
def SchinzelSubExhaustiveSieveParityBarrier : Prop :=
  ∀ {k : ℕ}, 1 ≤ k → ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → 2 ≤ S.card →
    (targetParityEnsemble k S).card = (oppositeParityEnsemble k S).card ∧
    (∃ e ∈ targetParityEnsemble k S, ∀ i : Fin k, Nat.Prime (tupleCoord S e i)) ∧
    (∃ e ∈ oppositeParityEnsemble k S, totalMultiplicity e = k + 1) ∧
    (∀ e ∈ oppositeParityEnsemble k S, ¬ (∀ i : Fin k, Nat.Prime (tupleCoord S e i))) ∧
    (∀ {R : Type} [AddCommMonoid R] (w : Finset S → R), w Finset.univ = 0 →
      (∑ e ∈ targetParityEnsemble k S,
        ∑ T : Finset S, if sieveModulus T ∣ tupleProd S e then w T else 0) =
      (∑ e ∈ oppositeParityEnsemble k S,
        ∑ T : Finset S, if sieveModulus T ∣ tupleProd S e then w T else 0))

theorem schinzelSubExhaustiveSieveParityBarrier_proved :
    SchinzelSubExhaustiveSieveParityBarrier :=
  fun {_} hk {_} hS hcard => selberg_bombieri_sieve_parity_barrier hk hS hcard

/-- **Naive Function-Field Hypothesis H over `𝔽₃[t]` (Refuted via Swan–Stickelberger Parity)**:
Does every monic irreducible non-constant polynomial `F ∈ (𝔽₃[t])[X]` with no fixed non-unit
divisor in `𝔽₃[t]` take at least one irreducible value `F(u)` on `𝔽₃[t]`? Settled negatively (`false`)
by `swanPoly = X¹² + (t⁴ + t³)`. -/
@[open_question, search_keys "Swan counterexample Bunyakovsky F_q[t]" "Conrad Conrad Gross Schinzel hypothesis H function fields" "naive Bunyakovsky conjecture over F_p[t]"]
def NaiveFunctionFieldSchinzelHypothesisHF3 : Prop :=
  NaiveFunctionFieldHypothesisHF3

theorem naiveFunctionFieldSchinzelHypothesisHF3_refuted :
    ¬ NaiveFunctionFieldSchinzelHypothesisHF3 :=
  naiveFunctionFieldHypothesisHF3_false

/-! ## Open landmark conjectures -/

/-- **Schinzel's Hypothesis H (Schinzel–Sierpiński 1958)**:
Every finite family `F ⊆ ℤ[X]` of non-constant `ℤ`-irreducible polynomials with positive leading
coefficients and no fixed prime divisor takes simultaneously positive prime values at infinitely
many natural numbers `n : ℕ`. -/
@[open_question, search_keys "Schinzel's hypothesis H" "Schinzel.schinzel_conjecture" "Schinzel Sierpinski 1958 Hypothesis H"]
def SchinzelHypothesisHConjecture : Prop :=
  HypothesisH

/-- **Bunyakovsky's Conjecture (1857)**:
Every non-constant `ℤ`-irreducible polynomial `f ∈ ℤ[X]` with positive leading coefficient and no
fixed prime divisor takes positive prime values at infinitely many natural numbers `n : ℕ`. -/
@[open_question, search_keys "Bunyakovsky conjecture" "Bouniakowsky conjecture" "Bunyakovsky.bunyakovsky_conjecture"]
def BunyakovskySinglePolynomialConjecture : Prop :=
  BunyakovskyConjecture

/-- **Dickson's Conjecture (1904)**:
Every finite family `F ⊆ ℤ[X]` of primitive positive-slope linear polynomials with no fixed prime
divisor takes simultaneously positive prime values at infinitely many natural numbers `n : ℕ`. -/
@[open_question, search_keys "Dickson's conjecture" "Dickson prime k-tuples conjecture" "Dickson 1904 linear prime patterns"]
def DicksonLinearPrimeTuplesConjecture : Prop :=
  DicksonConjecture

end TruthMines.SchinzelHypothesisH
