/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.SkolemPositivityClassFormCollapse.SkolemCyclotomicPeriodAndThreeCoreCollapse

/-!
# Named Questions and Frontier for `SkolemPositivity` Class-Form Uniqueness, Cyclotomic Non-Degeneracy, 10-to-3 Equivalence Collapse, and Order-6 Critical Boundary

This module registers the pure-kernel settled theorems and remaining three-clause open frontier
for `SkolemPositivity.lean` in Levent Alpöge's December 2026 41-statement release:
- exponential-polynomial linear independence over characteristic-zero fields, canonical permutation
  uniqueness of `IsClassForm`, and unconditional proofs of `ClassFormExists`, `ClassFormCount`, and
  `simpleListDominant`;
- the elementary totient bound `m ≤ 2 * (Nat.totient m)^2`, cyclotomic root-of-unity ratio collapse
  at `skolemPeriod k`, and root-of-unity non-degeneracy of every `IsClassForm` at `skolemPeriod k`;
- the unconditional bounded-window computability elimination and non-weakening 10-to-3 equivalence
  `SkolemPositivityStatement ↔ SignThresholdEffective ∧ ClassDichotomyEffective IsTameClass ∧ PositivitySimpleDominant`;
- the explicit 3-base order-6 rational-Gaussian critical class `criticalSixBeta` / `criticalSixPoly`
  escaping `IsTameClass`; and
- the open three-clause Diophantine-approximation frontier `AlpogeSkolemPositivityThreeCoreConjecture`.
-/

set_option autoImplicit false

namespace TruthMines.SkolemPositivityClassFormCollapse

open scoped Polynomial

/-! ## Settled questions -/

/-- **Exponential-Polynomial Linear Independence, Canonical `IsClassForm` Uniqueness, and
Unconditional Settlement of `ClassFormExists`, `ClassFormCount`, and `simpleListDominant`
(`SkolemPositivity.lean` lines 70–72, 115–122, 182–184)**:
(1) over `ℂ`, if `β : Fin s → ℂ` is injective with `∀ i, β i ≠ 0` and `∀ m : ℕ, expPolySum β Q m = 0`,
then `∀ i, Q i = 0`;
(2) any two representations `IsClassForm u L r β₁ Q₁` (`Fin s₁`) and `IsClassForm u L r β₂ Q₂`
(`Fin s₂`) agree up to a bijection `σ : Fin s₁ ≃ Fin s₂` (`β₂ ∘ σ = β₁` and `Q₂ ∘ σ = Q₁`); and
(3) `ClassFormExists`, `ClassFormCount`, and `simpleListDominant` hold unconditionally. -/
@[open_question, search_keys "SkolemPositivity" "ClassFormExists" "ClassFormCount" "simpleListDominant" "exponential polynomial linear independence" "Alpoge"]
def SkolemClassFormUniquenessAndExistenceCountSimple : Prop :=
  (∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    Function.Injective β → (∀ i : Fin s, β i ≠ 0) → (∀ m : ℕ, expPolySum β Q m = 0) →
      ∀ i : Fin s, Q i = 0) ∧
  (∀ (u : ℕ → ℤ) (L r s₁ s₂ : ℕ) (β₁ : Fin s₁ → ℂ) (Q₁ : Fin s₁ → ℂ[X])
    (β₂ : Fin s₂ → ℂ) (Q₂ : Fin s₂ → ℂ[X]),
    IsClassForm u L r β₁ Q₁ → IsClassForm u L r β₂ Q₂ →
      ∃ σ : Fin s₁ ≃ Fin s₂,
        (∀ i : Fin s₁, β₂ (σ i) = β₁ i) ∧ (∀ i : Fin s₁, Q₂ (σ i) = Q₁ i)) ∧
  ClassFormExists ∧
  ClassFormCount ∧
  simpleListDominant

/-- Unconditional proof of `SkolemClassFormUniquenessAndExistenceCountSimple`. -/
theorem skolemClassFormUniquenessAndExistenceCountSimple_proved :
    SkolemClassFormUniquenessAndExistenceCountSimple :=
  ⟨fun _ _ _ hinj hne hz => expPolySum_eq_zero_imp_all_zero hinj hne hz,
   fun _ _ _ _ _ _ _ _ _ h1 h2 => isClassForm_unique_up_to_equiv h1 h2,
   classFormExists_holds,
   classFormCount_holds,
   simpleListDominant_holds⟩

/-- **Totient Bound `m ≤ 2 φ(m)^2` and Cyclotomic Root-of-Unity Non-Degeneracy of `IsClassForm` at
`skolemPeriod k` (`SkolemPositivity.lean` lines 22, 37, 70)**:
(1) every `m : ℕ` satisfies `m ≤ 2 * (Nat.totient m) ^ 2` (and every odd `u` satisfies
`u ≤ (Nat.totient u) ^ 2`);
(2) for every nonzero `f : ℚ[X]` of degree `≤ k` (`k ≥ 1`), nonzero complex roots `α₁, α₂` of `f`,
and `n ≥ 1`, `(α₁ / α₂) ^ n = 1` implies `α₁ ^ (skolemPeriod k) = α₂ ^ (skolemPeriod k)`; and
(3) in every `IsClassForm u (skolemPeriod k) r β Q` of an order-`k` recurrence `IsRecurrence k H a u`
(`r < skolemPeriod k`), no two distinct bases `i ≠ j` have a root-of-unity ratio:
`∀ i j : Fin s, i ≠ j → ∀ n : ℕ, 1 ≤ n → (β i / β j) ^ n ≠ 1`. -/
@[open_question, search_keys "skolemPeriod" "torsionBound" "cyclotomic root of unity ratio" "Skolem-Mahler-Lech non-degeneracy" "SkolemPositivity" "Alpoge"]
def SkolemPeriodCyclotomicRootRatioNonDegeneracy : Prop :=
  (∀ m : ℕ, m ≤ 2 * (Nat.totient m) ^ 2) ∧
  (∀ (k : ℕ), 1 ≤ k → ∀ (f : ℚ[X]), f ≠ 0 → f.natDegree ≤ k →
    ∀ (α₁ α₂ : ℂ), α₁ ≠ 0 → α₂ ≠ 0 →
      Polynomial.aeval α₁ f = 0 → Polynomial.aeval α₂ f = 0 →
        ∀ (n : ℕ), 1 ≤ n → (α₁ / α₂) ^ n = 1 →
          α₁ ^ (skolemPeriod k) = α₂ ^ (skolemPeriod k)) ∧
  (∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u →
    ∀ r < skolemPeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
      IsClassForm u (skolemPeriod k) r β Q →
        ∀ (i j : Fin s), i ≠ j → ∀ (n : ℕ), 1 ≤ n → (β i / β j) ^ n ≠ 1)

/-- Unconditional proof of `SkolemPeriodCyclotomicRootRatioNonDegeneracy`. -/
theorem skolemPeriodCyclotomicRootRatioNonDegeneracy_proved :
    SkolemPeriodCyclotomicRootRatioNonDegeneracy :=
  ⟨nat_le_two_mul_totient_sq,
   fun _ hk _ hf_ne hf_deg _ _ hα₁ hα₂ hr₁ hr₂ _ hn hpow =>
    (skolemPeriod_kills_charPoly_root_ratios hk hf_ne hf_deg hα₁ hα₂ hr₁ hr₂ hn hpow).2,
   fun _ _ _ _ hrec _ hr _ _ _ hcf =>
    isClassForm_skolemPeriod_no_root_of_unity_ratio hrec hr hcf⟩

/-- **Non-Weakening 10-to-3 Equivalence Collapse of Alpöge's `SkolemPositivity.Statement`
(`SkolemPositivity.lean` lines 197–208)**:
`ClassDichotomyEffective P` unconditionally implies `PositivityDecisionOn P` and
`UltimatePositivityDecisionOn P` for every class predicate `P`, `PositivityTame` unconditionally
implies `PositivityOrderFive`, `PositivitySimpleDominant` unconditionally implies
`positivitySimple ∧ ultimatePositivitySimple`, and the full 10-conjunct `SkolemPositivityStatement`
is logically equivalent without weakening to
`SignThresholdEffective ∧ ClassDichotomyEffective (fun _ β Q => IsTameClass β Q) ∧ PositivitySimpleDominant`. -/
@[open_question, search_keys "SkolemPositivity 10-to-3 collapse" "PositivityOrderFive" "PositivityTame" "ClassDichotomyEffective" "Ouaknine-Worrell" "Alpoge"]
def SkolemPositivityTenToThreeNonWeakeningCollapse : Prop :=
  (∀ P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop,
    ClassDichotomyEffective P → PositivityDecisionOn P ∧ UltimatePositivityDecisionOn P) ∧
  (PositivityTame → PositivityOrderFive) ∧
  (PositivitySimpleDominant → positivitySimple ∧ ultimatePositivitySimple) ∧
  (SkolemPositivityStatement ↔
    SignThresholdEffective ∧
    ClassDichotomyEffective (fun _ β Q => IsTameClass β Q) ∧
    PositivitySimpleDominant)

/-- Unconditional proof of `SkolemPositivityTenToThreeNonWeakeningCollapse`. -/
theorem skolemPositivityTenToThreeNonWeakeningCollapse_proved :
    SkolemPositivityTenToThreeNonWeakeningCollapse :=
  ⟨fun _ hdich => classDichotomyEffective_implies_decisions_unconditional hdich,
   positivityTame_implies_positivityOrderFive_unconditional,
   positivitySimpleDominant_implies_simple_decisions_unconditional,
   skolemPositivityStatement_iff_three_core_clauses⟩

/-- **Explicit Order-6 Critical-Class Boundary Escape from `IsTameClass`
(`SkolemPositivity.lean` lines 95–108)**:
there exists an explicit injective nonzero 3-base complex tuple `β : Fin 3 → ℂ` and nonzero
polynomials `Q : Fin 3 → ℂ[X]` with `dominantCount β Q = 6` and `IsCriticalClass 7 β Q` that is
neither `IsStableClass β Q` nor `IsOscillatingClass β Q`, and hence satisfies `¬ IsTameClass β Q`. -/
@[open_question, search_keys "order 6 Skolem positivity" "IsCriticalClass" "IsTameClass boundary" "Pythagorean unit circle Kronecker" "Ouaknine-Worrell" "Alpoge"]
def OrderSixCriticalClassTameBoundaryEscape : Prop :=
  ∃ (β : Fin 3 → ℂ) (Q : Fin 3 → ℂ[X]),
    Function.Injective β ∧
    (∀ i : Fin 3, β i ≠ 0) ∧
    (∀ i : Fin 3, Q i ≠ 0) ∧
    dominantCount β Q = 6 ∧
    IsCriticalClass 7 β Q ∧
    ¬ IsStableClass β Q ∧
    ¬ IsOscillatingClass β Q ∧
    ¬ IsTameClass β Q

/-- Unconditional proof of `OrderSixCriticalClassTameBoundaryEscape`. -/
theorem orderSixCriticalClassTameBoundaryEscape_proved :
    OrderSixCriticalClassTameBoundaryEscape :=
  ⟨criticalSixBeta, criticalSixPoly, criticalSix_escapes_tame_stratification⟩

/-! ## Open frontier questions -/

/-- **Open Frontier Question — Three-Clause Reduced Core of `SkolemPositivity.Statement`
(`SkolemPositivity.lean` lines 130, 141, 159, 197)**:
by `skolemPositivityStatement_iff_three_core_clauses`, Alpöge's 10-conjunct
`SkolemPositivity.Statement` holds if and only if the three effective Diophantine-approximation
clauses `SignThresholdEffective`, `ClassDichotomyEffective (fun _ β Q => IsTameClass β Q)`, and
`PositivitySimpleDominant` hold unconditionally. -/
@[open_question, search_keys "SkolemPositivity reduced core" "SignThresholdEffective" "ClassDichotomyEffective IsTameClass" "PositivitySimpleDominant" "effective Baker-Subspace positivity" "Alpoge"]
def AlpogeSkolemPositivityThreeCoreConjecture : Prop :=
  SignThresholdEffective ∧
  ClassDichotomyEffective (fun _ β Q => IsTameClass β Q) ∧
  PositivitySimpleDominant

end TruthMines.SkolemPositivityClassFormCollapse
