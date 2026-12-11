import Mathlib.Data.Nat.Prime.Basic
import TruthMines.Frontier
import TruthMines.CostasArrays.Defs
import TruthMines.CostasArrays.WelchAndGolombConstructions
import TruthMines.CostasArrays.BelowOneHundredReduction
import TruthMines.CostasArrays.PeriodicityInterlacingAndAlgebraicBarriers

/-!
# Frontier Registry for Costas Arrays and Orders `32` and `33`

This module registers both the settled threshold/barrier propositions established in
`TruthMines.CostasArrays` and the central open existence and periodicity questions of Golomb and
Taylor (1984) and Drakakis (2011) using `@[open_question]`.
-/

namespace TruthMines.CostasArrays

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## Open Frontier Questions -/

/-- **Order-`32` Costas Array Existence Question** (Golomb and Taylor 1984; Drakakis 2011):
does there exist a `32 × 32` Costas permutation? `32` is the smallest positive integer for which
the existence of a Costas array is unknown. -/
@[open_question, search_keys "Costas array" "order 32" "Golomb" "A008404"]
def CostasArrayOrderThirtyTwoExists : Prop :=
  ∃ f : Fin 32 → Fin 32, IsCostasPermutation f

/-- **Order-`33` Costas Array Existence Question** (Golomb and Taylor 1984; Drakakis 2011):
does there exist a `33 × 33` Costas permutation? -/
@[open_question, search_keys "Costas array" "order 33" "Golomb" "A008404"]
def CostasArrayOrderThirtyThreeExists : Prop :=
  ∃ f : Fin 33 → Fin 33, IsCostasPermutation f

/-- **Golomb's Universal Costas Existence Question** (Golomb and Taylor 1984):
does a Costas array of order `n` exist for every positive integer `n ≥ 1`? -/
@[open_question, search_keys "Golomb" "Costas array" "all orders" "A008404"]
def GolombUniversalCostasQuestion : Prop :=
  GolombAllOrdersCostasConjecture

/-- **Golomb-Taylor Singly-Periodic Prime-Successor Conjecture** (Golomb and Taylor 1984,
Problem 8): if every cyclic column shift `i ↦ f ((i + c) mod n)` of `f : Fin n → Fin n` (`n ≥ 3`)
is a Costas permutation, must `n + 1` be prime? -/
@[open_question, search_keys "singly periodic" "Costas array" "Golomb" "Taylor" "Welch"]
def GolombTaylorSinglyPeriodicPrimeConjecture : Prop :=
  ∀ (n : ℕ) (f : Fin n → Fin n),
    3 ≤ n →
    (∀ c : ℕ, IsCostasPermutation (toroidalWindow f c 0)) →
    Nat.Prime (n + 1)

/-! ## Settled Frontier Propositions (Positive Thresholds and Refuted Construction Families) -/

/-- Unconditional existence of Costas arrays for every order `1 ≤ n < 32` below the first open
order. -/
@[open_question, search_keys "Costas array" "below 32" "A008404"]
def CostasArraysExistBelowThirtyTwo : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 32 → ∃ f : Fin n → Fin n, IsCostasPermutation f

theorem costasArraysExistBelowThirtyTwo_proved : CostasArraysExistBelowThirtyTwo :=
  fun _ hn1 hn32 => exists_costasPermutation_below_firstOpenThreshold hn1 hn32

/-- Exact equivalence on `1 ≤ n ≤ 100` between universal Costas existence and the `18` open orders
`OpenOrdersBelowOneHundred`. -/
@[open_question, search_keys "Costas array" "orders below 100" "open orders"]
def CostasBelowOneHundredReducesToOpenEighteen : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ f : Fin n → Fin n, IsCostasPermutation f) ↔
    (∀ n ∈ OpenOrdersBelowOneHundred, ∃ f : Fin n → Fin n, IsCostasPermutation f)

theorem costasBelowOneHundredReducesToOpenEighteen_proved :
    CostasBelowOneHundredReducesToOpenEighteen :=
  costas_below_oneHundred_iff_openEighteen

/-- Existence of a Costas permutation of order `n ≥ 3` whose adjacent vertical steps are all odd
(encompassing all even-order and odd-order parity-interlaced candidates). -/
@[open_question, search_keys "interlacing" "Costas array" "Freedman" "Levenshtein" "Drakakis"]
def AdjacentOddStepCostasAboveTwoExists : Prop :=
  ∃ (n : ℕ) (f : Fin n → Fin n),
    3 ≤ n ∧
    (∀ (i : ℕ) (hi : i + 1 < n),
      ((f ⟨i + 1, hi⟩ : ℤ) - (f ⟨i, Nat.lt_of_succ_lt hi⟩ : ℤ)) % 2 ≠ 0) ∧
    IsCostasPermutation f

theorem adjacentOddStepCostasAboveTwoExists_refuted :
    ¬ AdjacentOddStepCostasAboveTwoExists := by
  rintro ⟨n, f, hn, hodd, hcostas⟩
  exact not_isCostasPermutation_of_adjacent_odd_diff hn f hodd hcostas

/-- Existence of a doubly periodic Costas array of order `n ≥ 3` (Herbert Taylor 1984). -/
@[open_question, search_keys "doubly periodic" "Costas array" "Herbert Taylor" "Golomb"]
def DoublyPeriodicCostasAboveTwoExists : Prop :=
  ∃ (n : ℕ) (f : Fin n → Fin n), 3 ≤ n ∧ IsDoublyPeriodicCostas f

theorem doublyPeriodicCostasAboveTwoExists_refuted :
    ¬ DoublyPeriodicCostasAboveTwoExists := by
  rintro ⟨n, f, hn, hdp⟩
  exact not_isDoublyPeriodicCostas_of_ge_three hn f hdp

/-- Existence of a Costas double-corner extension (`G_0(2^m)`, order `2^m`, such as `n = 32` for
`m = 5`) of any characteristic-`2` Golomb `G_2` Costas array of order `2 * H` with `H ≥ 2`. -/
@[open_question, search_keys "Golomb construction" "characteristic two" "corner addition" "order 32"]
def CharTwoGolombDoubleCornerCostasExists : Prop :=
  ∃ (H : ℕ) (g : Fin (2 * H) → Fin (2 * H)) (a b : GaloisField 2 5)
    (F : Fin (2 * H + 2) → Fin (2 * H + 2)),
    2 ≤ H ∧
    a ≠ 0 ∧ b ≠ 0 ∧
    a ^ (2 * H + 1) = 1 ∧ b ^ (2 * H + 1) = 1 ∧
    (∀ d : ℕ, 0 < d → d ≤ 2 * H → a ^ d ≠ 1) ∧
    (∀ d : ℕ, 0 < d → d ≤ 2 * H → b ^ d ≠ 1) ∧
    (∀ i : Fin (2 * H), a ^ ((g i).val + 1) + b ^ (i.val + 1) = 1) ∧
    IsDoubleCornerExtension g F ∧
    IsCostasPermutation F

theorem charTwoGolombDoubleCornerCostasExists_refuted :
    ¬ CharTwoGolombDoubleCornerCostasExists := by
  rintro ⟨H, g, a, b, F, hH, ha0, hb0, ha_cyc, hb_cyc, ha_ord, hb_ord, hrel, hext, hF⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hchar : (2 : GaloisField 2 5) = 0 := charTwo_galoisFieldTwo 5
  exact no_charTwo_golomb_doubleCorner_costas hchar hH ha0 hb0 ha_cyc hb_cyc
    ha_ord hb_ord hrel hext hF

end TruthMines.CostasArrays
