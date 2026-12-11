import TruthMines.Frontier
import TruthMines.SkolemBinaryRecurrencePositivityAndZeroBounds.BinaryPositivityAndSkolemBounds

/-!
# Named Questions and Frontier for Binary Linear Recurrence Positivity and Skolem Zero Bounds

This module registers settled low-order polynomial-horizon resolutions and remaining open
higher-order / non-cyclotomic imaginary quadratic frontiers for Levent Alpöge's
`SkolemProblem.lean` (December 7, 2026 release):

## Settled in this package
* `SkolemPositivityPolynomialHorizonOrderLeTwo` (**proved**): unconditional degree-6 polynomial
  horizon (`binaryPolyHorizon H = 8 * (H + 1) ^ 6 + 5`) settling both eventual-positivity
  stabilization and finite-prefix positivity testing for **all** integer linear recurrences of order
  `k ≤ 2` (even without requiring characteristic-polynomial separability or `a_0 ≠ 0`).
* `AlpogePositivityExplicitOrderLeTwo` (**proved**): unconditional resolution of Alpöge's
  `positivity_explicit` (`PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit`)
  for all simple recurrences of order `k ≤ 2`, collapsing full `positivity_explicit` equivalently to
  order `3 ≤ k` (`positivity_explicit_iff_order_ge_three`).
* `SkolemZeroBoundAndPeriodicityRealOrCyclotomicBinary` (**proved**): unconditional resolution of
  Alpöge's `SkolemBound` (with polynomial bound `binaryPolyHorizon M ≤ skolemExplicit 2 M`) and
  `SkolemZerosPeriodic` (with period `12 ∣ skolemPeriod 2` as well as `skolemPeriod N`) for all
  orders `N ≤ 1` and for all binary recurrences `N = 2` with non-negative discriminant
  `(c 0)^2 + 4 * (c 1) ≥ 0` or cyclotomic imaginary quadratic discriminant
  `(c 0)^2 ∈ {0, -(c 1), -2 * (c 1), -3 * (c 1)}`.

## Open frontier propositions
* `SkolemBinaryNonCyclotomicImaginaryZeroBound`: explicit polynomial or Baker-type zero-search bound
  `∃ k ≤ skolemExplicit 2 M` for non-cyclotomic imaginary quadratic binary recurrences
  (`(c 0)^2 + 4 * (c 1) < 0` and `(c 0)^2 ∉ {0, -(c 1), -2 * (c 1), -3 * (c 1)}`).
* `AlpogePositivityExplicitOrderGeThree`: Alpöge's `positivity_explicit` conjecture in its exact
  remaining regime `3 ≤ k`.
* `AlpogeSkolemZeroAndPeriodicityFull`: Alpöge's full `skolemBound_explicit ∧
  skolemZerosPeriodic_explicit` across arbitrary recurrence order `N`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.SkolemBinaryRecurrencePositivityAndZeroBounds

/-! ## Settled questions -/

/-- **Unconditional Polynomial-Horizon Positivity Stabilization and Finite-Prefix Testing at Order `k ≤ 2`**:
For every order `k ≤ 2`, height `H : ℕ`, coefficient tuple `a : Fin k → ℤ` (`|a i| ≤ H`), and
integer sequence `u : ℕ → ℤ` (`|u i| ≤ H` for `i < k`) satisfying `IsLinearRecurrence a u`:
1. `(∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m ≥ binaryPolyHorizon H, 0 ≤ u m`, and
2. `(∀ m ≤ binaryPolyHorizon H, 0 ≤ u m) → ∀ m : ℕ, 0 ≤ u m`,
where `binaryPolyHorizon H = 8 * (H + 1) ^ 6 + 5`. -/
@[open_question, search_keys "Positivity problem linear recurrence" "order 2 linear recurrence positivity" "Ouaknine Worrell positivity" "Halava Harju Hirvensalo positivity"]
def SkolemPositivityPolynomialHorizonOrderLeTwo : Prop :=
  ∀ (k H : ℕ), k ≤ 2 → ∀ (a : Fin k → ℤ) (u : ℕ → ℤ),
    IsLinearRecurrence a u →
    (∀ i : Fin k, |a i| ≤ (H : ℤ)) →
    (∀ i : ℕ, i < k → |u i| ≤ (H : ℤ)) →
    ((∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m : ℕ, binaryPolyHorizon H ≤ m → 0 ≤ u m) ∧
    ((∀ m ≤ binaryPolyHorizon H, 0 ≤ u m) → ∀ m : ℕ, 0 ≤ u m)

/-- Proof of `SkolemPositivityPolynomialHorizonOrderLeTwo`. -/
theorem skolemPositivityPolynomialHorizonOrderLeTwo_proved :
    SkolemPositivityPolynomialHorizonOrderLeTwo :=
  fun _ _ hk a u hrec ha hu =>
    ⟨positivityThreshold_linear_order_le_two hk a u hrec ha hu,
     positivityFinite_linear_order_le_two hk a u hrec ha hu⟩

/-- **Unconditional Settlement of Alpöge's `positivity_explicit` at Order `k ≤ 2` and List Decision Equivalence**:
Alpöge's `PositivityThresholdWith signsExplicit` and `PositivityFiniteWith signsExplicit` hold
unconditionally for all `k ≤ 2`, and for every `a init : List ℤ` with `init.length = a.length` and
`a.length ≤ 2`, `(∀ m, 0 ≤ listRecurrence a init m)` is equivalent to checking
`m ≤ binaryPolyHorizon (listRecHeight a init)`. -/
@[open_question, search_keys "SkolemProblem positivity_explicit" "linear recurrence positivity decidability" "simple linear recurrence sign stabilization" "signsExplicit"]
def AlpogePositivityExplicitOrderLeTwo : Prop :=
  (∀ (k H : ℕ), k ≤ 2 → ∀ (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    ((∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m : ℕ, signsExplicit k H ≤ m → 0 ≤ u m) ∧
    ((∀ m ≤ signsExplicit k H, 0 ≤ u m) → ∀ m : ℕ, 0 ≤ u m)) ∧
  (∀ a init : List ℤ, init.length = a.length → a.length ≤ 2 →
    ((∀ m : ℕ, 0 ≤ listRecurrence a init m) ↔
      (∀ m ≤ binaryPolyHorizon (listRecHeight a init), 0 ≤ listRecurrence a init m)))

/-- Proof of `AlpogePositivityExplicitOrderLeTwo`. -/
theorem alpogePositivityExplicitOrderLeTwo_proved :
    AlpogePositivityExplicitOrderLeTwo :=
  ⟨fun _ _ hk a u hs =>
    ⟨positivityThreshold_signsExplicit_order_le_two hk a u hs,
     positivityFinite_signsExplicit_order_le_two hk a u hs⟩,
   listRecurrence_nonneg_iff_bounded_order_le_two⟩

/-- **Unconditional Low-Order (`N ≤ 1`) and Real-Discriminant / Cyclotomic Binary (`N = 2`) Skolem Zero Bound and Periodicity**:
Alpöge's explicit `SkolemBound` and `SkolemZerosPeriodic` hold unconditionally for all `N ≤ 1`, and
hold with polynomial threshold `binaryPolyHorizon M ≤ skolemExplicit 2 M` and period
`12 ∣ skolemPeriod 2` for all binary recurrences `N = 2` with non-negative discriminant
`(c 0)^2 + 4 * (c 1) ≥ 0` or cyclotomic imaginary quadratic discriminant
`(c 0)^2 ∈ {0, -(c 1), -2 * (c 1), -3 * (c 1)}`. -/
@[open_question, search_keys "Skolem-Mahler-Lech theorem" "binary linear recurrence zeros" "effective Skolem problem order 2" "skolemExplicit"]
def SkolemZeroBoundAndPeriodicityRealOrCyclotomicBinary : Prop :=
  (∀ (N : ℕ), N ≤ 1 → ∀ (M : ℕ) (c u0 : Fin N → ℤ),
    ((∃ k : ℕ, recSeq N c u0 k = 0) → ∃ k ≤ skolemExplicit N M, recSeq N c u0 k = 0) ∧
    (0 < skolemPeriod N ∧
      ZerosPeriodicFrom (recSeq N c u0) (skolemPeriod N) (skolemExplicit N M))) ∧
  (∀ (M : ℕ) (c u0 : Fin 2 → ℤ),
    (∀ i : Fin 2, |c i| ≤ (M : ℤ)) →
    (∀ i : Fin 2, |u0 i| ≤ (M : ℤ)) →
    (0 ≤ (c 0) ^ 2 + 4 * (c 1) ∨
      c 0 = 0 ∨ (c 0) ^ 2 + c 1 = 0 ∨ (c 0) ^ 2 + 2 * (c 1) = 0 ∨ (c 0) ^ 2 + 3 * (c 1) = 0) →
    ((∃ k : ℕ, recSeq 2 c u0 k = 0) → ∃ k ≤ binaryPolyHorizon M, recSeq 2 c u0 k = 0) ∧
    ((∃ k : ℕ, recSeq 2 c u0 k = 0) → ∃ k ≤ skolemExplicit 2 M, recSeq 2 c u0 k = 0) ∧
    ZerosPeriodicFrom (recSeq 2 c u0) 12 (binaryPolyHorizon M) ∧
    (0 < skolemPeriod 2 ∧
      ZerosPeriodicFrom (recSeq 2 c u0) (skolemPeriod 2) (skolemExplicit 2 M)))

/-- Proof of `SkolemZeroBoundAndPeriodicityRealOrCyclotomicBinary`. -/
theorem skolemZeroBoundAndPeriodicityRealOrCyclotomicBinary_proved :
    SkolemZeroBoundAndPeriodicityRealOrCyclotomicBinary :=
  ⟨fun _ hN M c u0 => skolemBound_and_periodic_order_le_one hN M c u0,
   skolemBound_and_periodic_order_two_real_or_cyclotomic⟩

/-! ## Open next questions in the vein -/

/-- **Non-Cyclotomic Imaginary Quadratic Binary Skolem Zero Bound (`N = 2`, `Δ < 0`)**:
For binary integer linear recurrences `recSeq 2 c u0` with `|c i| ≤ M`, `|u0 i| ≤ M`, negative
discriminant `(c 0)^2 + 4 * (c 1) < 0`, and non-cyclotomic characteristic ratio
`(c 0)^2 ∉ {0, -(c 1), -2 * (c 1), -3 * (c 1)}`, does every zero occur at `k ≤ skolemExplicit 2 M`
with zero-free tail beyond `skolemExplicit 2 M`? (Known classically via Baker's theorem on linear
forms in complex/p-adic logarithms; open here as the exact remaining `N = 2` zero-bound case.) -/
@[open_question, search_keys "binary linear recurrence Skolem bound" "Beukers Lucas-Lehmer zeros" "Baker linear forms in logarithms binary recurrence" "non-degenerate binary recurrence zeros"]
def SkolemBinaryNonCyclotomicImaginaryZeroBound : Prop :=
  ∀ (M : ℕ) (c u0 : Fin 2 → ℤ),
    (∀ i : Fin 2, |c i| ≤ (M : ℤ)) →
    (∀ i : Fin 2, |u0 i| ≤ (M : ℤ)) →
    (c 0) ^ 2 + 4 * (c 1) < 0 →
    ((∃ k : ℕ, recSeq 2 c u0 k = 0) → ∃ k ≤ skolemExplicit 2 M, recSeq 2 c u0 k = 0) ∧
    ZerosPeriodicFrom (recSeq 2 c u0) (skolemPeriod 2) (skolemExplicit 2 M)

/-- **Explicit Positivity Stabilization and Finite Horizon for Order `k ≥ 3` Simple Recurrences**:
Does Alpöge's `positivity_explicit` hold for all simple linear recurrences of order `3 ≤ k`?
By `positivity_explicit_iff_order_ge_three`, this is equivalent to full `positivity_explicit`. -/
@[open_question, search_keys "Ouaknine Worrell positivity order 3" "Positivity problem linear recurrence decidability" "simple linear recurrence positivity bound" "positivity_explicit"]
def AlpogePositivityExplicitOrderGeThree : Prop :=
  (∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), 3 ≤ k → IsSimpleRecurrence k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, signsExplicit k H ≤ m → 0 ≤ u m) ∧
  (∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), 3 ≤ k → IsSimpleRecurrence k H a u →
    (∀ m ≤ signsExplicit k H, 0 ≤ u m) → ∀ m, 0 ≤ u m)

/-- **Full Explicit Skolem Zero Bound and Periodicity Conjecture across All Orders `N`**:
Do `skolemBound_explicit` and `skolemZerosPeriodic_explicit` hold for arbitrary recurrence order
`N : ℕ`? -/
@[open_question, search_keys "Skolem problem decidability" "effective Skolem-Mahler-Lech theorem" "Ouaknine Worrell Skolem problem" "skolemBound_explicit"]
def AlpogeSkolemZeroAndPeriodicityFull : Prop :=
  skolemBound_explicit ∧ skolemZerosPeriodic_explicit

end TruthMines.SkolemBinaryRecurrencePositivityAndZeroBounds
