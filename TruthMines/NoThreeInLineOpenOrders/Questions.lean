import TruthMines.Frontier
import TruthMines.NoThreeInLineOpenOrders.Defs
import TruthMines.NoThreeInLineOpenOrders.OpenOrderBrackets
import TruthMines.NoThreeInLineOpenOrders.NearQuarterTurnStructure
import TruthMines.NoThreeInLineOpenOrders.HeuleRct4Barrier75
import TruthMines.NoThreeInLineOpenOrders.HeuleRct4Barrier77

set_option autoImplicit false

/-!
# Named Questions and Frontier for Smallest Unresolved Orders of Dudeney's No-Three-In-Line Problem

Registers for `#frontier`:
- **Open benchmark questions** at the two smallest unresolved grid orders (`n = 75` and `n = 77`):
  - `DudeneyOrder75TwoMulAttained` (`D(75) = 150`) and
    `DudeneyOrder75_149Attained` (`D(75) ≥ 149`),
  - `DudeneyOrder77TwoMulAttained` (`D(77) = 154`) and
    `DudeneyOrder77_153Attained` (`D(77) ≥ 153`).
- **Settled unconditional brackets and symmetry / LRAT neighborhood obstructions**:
  - `DudeneySmallestOpenOrdersBracketsTheorem`: `148 ≤ D(75) ≤ 150` and `152 ≤ D(77) ≤ 154`.
  - `Rct4GlobalSubfamilyBarriersTheorem`: universal impossibility of `rct4 ∩ dia1` for all
    `n = 4k + 1 ≥ 5` (including `n = 77`) and quadrant-centrosymmetric canonical `rct4` for all
    odd `n = 2m + 1 ≥ 5` (including `n = 75` and `n = 77`).
  - `HeuleConcentricRct4FourDeletionBarriersTheorem`: pure-kernel LRAT impossibility of
    extending any up-to-4-orbit-deletion sub-configuration (`≥ 33` of `37` canonical orbits, or
    `≥ 129` of `146` points) of Heule's optimal `n = 73` `rct4` seed to a `2n`-point canonical
    `rct4` configuration at either `n = 75` (`150` points) or `n = 77` (`154` points).
-/

namespace TruthMines.NoThreeInLineOpenOrders

/-! ## Open Frontier Questions (`n = 75` and `n = 77`) -/

/-- **Smallest Open `2n` Attainment Question (`n = 75`, `D(75) = 150`):**
Does there exist a `150`-point no-three-in-line subset of `Fin 75 × Fin 75`? -/
@[open_question, search_keys "no-three-in-line" "Dudeney" "n = 75" "150 points" "Marijn Heule" "OEIS A000755"]
def DudeneyOrder75TwoMulAttained : Prop :=
  DudeneyLowerBound 75 150

/-- **Intermediate `2n - 1` Attainment Question at `n = 75` (`D(75) ≥ 149`):**
Does there exist a `149`-point no-three-in-line subset of `Fin 75 × Fin 75`? -/
@[open_question, search_keys "no-three-in-line" "Dudeney" "75 x 75" "149 points" "OEIS A000755"]
def DudeneyOrder75_149Attained : Prop :=
  DudeneyLowerBound 75 149

/-- **Second-Smallest Open `2n` Attainment Question (`n = 77`, `D(77) = 154`):**
Does there exist a `154`-point no-three-in-line subset of `Fin 77 × Fin 77`? -/
@[open_question, search_keys "no-three-in-line" "Dudeney" "n = 77" "154 points" "Marijn Heule" "OEIS A000755"]
def DudeneyOrder77TwoMulAttained : Prop :=
  DudeneyLowerBound 77 154

/-- **Intermediate `2n - 1` Attainment Question at `n = 77` (`D(77) ≥ 153`):**
Does there exist a `153`-point no-three-in-line subset of `Fin 77 × Fin 77`? -/
@[open_question, search_keys "no-three-in-line" "Dudeney" "77 x 77" "153 points" "OEIS A000755"]
def DudeneyOrder77_153Attained : Prop :=
  DudeneyLowerBound 77 153

/-! ## Settled Frontier Theorems -/

/-- **Unconditional Certified Brackets at `n = 75` and `n = 77`:**
`148 ≤ D(75) ≤ 150` and `152 ≤ D(77) ≤ 154`. -/
@[open_question, search_keys "no-three-in-line" "148 <= D(75) <= 150" "152 <= D(77) <= 154" "Flammenkamp" "Heule 76"]
def DudeneySmallestOpenOrdersBracketsTheorem : Prop :=
  (DudeneyLowerBound 75 148 ∧ DudeneyUpperBound 75 150) ∧
  (DudeneyLowerBound 77 152 ∧ DudeneyUpperBound 77 154)

/-- Pure-kernel proof of `DudeneySmallestOpenOrdersBracketsTheorem`. -/
theorem dudeneySmallestOpenOrdersBracketsTheorem_proved :
    DudeneySmallestOpenOrdersBracketsTheorem :=
  ⟨dudeney_bracket_75, dudeney_bracket_77⟩

/-- **Universal Odd-Order Subfamily Obstructions Inside `rct4`:**
1. For every `k ≥ 1`, no `2(4k + 1)`-point no-three-in-line set on `Fin (4k + 1) × Fin (4k + 1)`
   is simultaneously `rct4`-symmetric and main-diagonal symmetric (`dia1`).
2. For every `m ≥ 2`, no `2(2m + 1)`-point canonical `rct4` no-three-in-line set on
   `Fin (2m + 1) × Fin (2m + 1)` is quadrant-centrosymmetric on `{0, ..., m - 1}²`. -/
@[open_question, search_keys "no-three-in-line" "rct4" "quarter-turn symmetry" "diagonal reflection" "quadrant centrosymmetry"]
def Rct4GlobalSubfamilyBarriersTheorem : Prop :=
  (∀ k : ℕ, 1 ≤ k →
    ¬∃ S : Finset (GridPoint (4 * k + 1)),
      IsNoThreeInLineSet S ∧ S.card = 2 * (4 * k + 1) ∧
      IsRct4Sym (4 * k + 1) S ∧ IsDia1Sym (4 * k + 1) S) ∧
  (∀ m : ℕ, 2 ≤ m →
    ¬∃ S : Finset (GridPoint (2 * m + 1)),
      IsNoThreeInLineSet S ∧ S.card = 2 * (2 * m + 1) ∧
      IsCanonicalRct4 (2 * m + 1) S ∧ IsQuadCentroSym m S)

/-- Pure-kernel proof of `Rct4GlobalSubfamilyBarriersTheorem`. -/
theorem rct4GlobalSubfamilyBarriersTheorem_proved :
    Rct4GlobalSubfamilyBarriersTheorem :=
  ⟨fun _ hk => rct4_dia1_impossible_four_mul_add_one hk,
   fun _ hm => rct4_quad_centro_impossible_odd hm⟩

/-- **Heule Concentric `n = 73` Four-Deletion `rct4` Neighborhood Barriers at `n = 75` and `n = 77`:**
No `150`-point canonical `rct4` no-three-in-line set on `Fin 75 × Fin 75` and no `154`-point
canonical `rct4` no-three-in-line set on `Fin 77 × Fin 77` can retain at least `33` of the `37`
concentric `n = 73` optimal seed orbits (equivalently, every such `2n`-point canonical `rct4`
configuration overlaps the `146`-point concentric `n = 73` seed in at most `128` points, deleting
at least `18` seed points). -/
@[open_question, search_keys "no-three-in-line" "rct4" "n = 73" "n = 75" "n = 77" "LRAT" "local neighborhood search"]
def HeuleConcentricRct4FourDeletionBarriersTheorem : Prop :=
  (¬∃ S : Finset (GridPoint 75),
      IsNoThreeInLineSet S ∧ S.card = 150 ∧ IsCanonicalRct4 75 S ∧
      33 ≤ (heuleSeedOrbs75.filter (inSetCoord 75 S)).length) ∧
  (∀ S : Finset (GridPoint 75),
      IsNoThreeInLineSet S → S.card = 150 → IsCanonicalRct4 75 S →
      (S ∩ heuleSeed73In75).card ≤ 128) ∧
  (¬∃ S : Finset (GridPoint 77),
      IsNoThreeInLineSet S ∧ S.card = 154 ∧ IsCanonicalRct4 77 S ∧
      33 ≤ (heuleSeedOrbs77.filter (inSetCoord 77 S)).length) ∧
  (∀ S : Finset (GridPoint 77),
      IsNoThreeInLineSet S → S.card = 154 → IsCanonicalRct4 77 S →
      (S ∩ heuleSeed73In77).card ≤ 128)

/-- Pure-kernel LRAT proof of `HeuleConcentricRct4FourDeletionBarriersTheorem`. -/
theorem heuleConcentricRct4FourDeletionBarriersTheorem_proved :
    HeuleConcentricRct4FourDeletionBarriersTheorem :=
  ⟨heule_rct4_orbit_barrier_75,
   heule_rct4_point_overlap_barrier_75,
   heule_rct4_orbit_barrier_77,
   heule_rct4_point_overlap_barrier_77⟩

end TruthMines.NoThreeInLineOpenOrders
