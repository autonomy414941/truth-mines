import TruthMines.Frontier
import TruthMines.SteinerTwoDesignFrontiers.SteinerDesignFoundations
import TruthMines.SteinerTwoDesignFrontiers.TransitiveAndRotationalObstructions
import TruthMines.SteinerTwoDesignFrontiers.NewHandbookSteinerSystems

/-!
# Settled Results and Open Frontier Questions on Small and Handbook Steiner Two-Designs

Registers the newly settled constructive and obstruction theorems alongside the unsettled classical
existence problems for small Steiner two-designs `S(2, k, v)` (`2-(v, k, 1)` balanced incomplete
block designs) from C. J. Colbourn and J. H. Dinitz (eds.), *Handbook of Combinatorial Designs*,
2nd ed., Section II.3:

* **Constructive Existence (`SteinerTwoDesignFifteenHundredSeventySixEightExists`)**:
  Settles the undecided Table II.3.9 (`k = 8`, `t = 28`, `v = 56 * 28 + 8 = 1576`) Handbook case by
  exhibiting an explicit `44,325`-block point-regular `S(2, 8, 1576)` over
  `(ℤ / 2ℤ)³ × (ℤ / 197ℤ)`.
* **All-Group Transitive and One-Rotational Obstructions**:
  * `NoPointRegularOrOneRotationalSteinerFiftyOneSix`: rules out all point-regular (`|G| = 51`)
    and all one-rotational (`|G| = 50`) constructions of `S(2, 6, 51)`.
  * `NoAbelianOneRotationalSteinerSixtyOneSix`: rules out all abelian one-rotational (`|G| = 60`)
    constructions of `S(2, 6, 61)`.
  * `NoPointRegularOrOneRotationalSteinerSmallEvenHandbookOrders`: rules out both point-regular
    (`|G| = v`) and one-rotational (`|G| = v - 1`) constructions over *every* finite group for the
    undecided Handbook cases `S(2, 6, 166)`, `S(2, 6, 256)` (all `56,092` groups of order `256`),
    and `S(2, 6, 346)`.
  * `NoOneRotationalSteinerSevenSmallHandbookOrders`: rules out one-rotational (`|G| = v - 1`)
    constructions over *every* finite group for the undecided Table II.3.5 cases `S(2, 7, 85)`,
    `S(2, 7, 127)`, and `S(2, 7, 715)`.
* **Remaining Open Existence Frontiers**:
  `SteinerTwoDesignFiftyOneSixExists` (`S(2, 6, 51)`), `SteinerTwoDesignSixtyOneSixExists`
  (`S(2, 6, 61)`), and `SteinerTwoDesignEightyOneSixExists` (`S(2, 6, 81)`).
-/

set_option autoImplicit false

namespace TruthMines.SteinerTwoDesignFrontiers

/-- Resolution of the undecided *Handbook of Combinatorial Designs* (2nd ed., Table II.3.9,
`t = 28`) case `S(2, 8, 1576)`: there exists a Steiner system `2-(1576, 8, 1)` on `Fin 1576` with
`44,325` blocks of size `8`. -/
@[open_question, search_keys "S(2, 8, 1576)" "2-(1576, 8, 1)" "Steiner system"
  "Handbook of Combinatorial Designs"]
def SteinerTwoDesignFifteenHundredSeventySixEightExists : Prop :=
  ∃ blocks : Finset (Finset (Fin 1576)),
    blocks.card = 44325 ∧ IsSteinerTwoDesign (Fin 1576) 8 blocks

theorem steinerTwoDesignFifteenHundredSeventySixEightExists_proved :
    SteinerTwoDesignFifteenHundredSeventySixEightExists :=
  exists_steiner_two_design_fifteen_hundred_seventy_six_eight

/-- All-group point-regular and one-rotational impossibility for `S(2, 6, 51)` (`2-(51, 6, 1)`):
no finite group of order `51` admits a point-regular `S(2, 6, 51)`, and no finite group of order
`50` admits a one-rotational `S(2, 6, 51)`. -/
@[open_question, search_keys "S(2, 6, 51)" "2-(51, 6, 1)" "1-rotational Steiner system"
  "point-regular Steiner system"]
def NoPointRegularOrOneRotationalSteinerFiftyOneSix : Prop :=
  (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
    Fintype.card G = 51 →
    ¬ ∃ blocks : Finset (Finset G), IsPointRegularSteinerTwoDesign G 6 blocks) ∧
  (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
    Fintype.card G = 50 →
    ¬ ∃ blocks : Finset (Finset (Option G)), IsOneRotationalSteinerTwoDesign G 6 blocks)

theorem noPointRegularOrOneRotationalSteinerFiftyOneSix_proved :
    NoPointRegularOrOneRotationalSteinerFiftyOneSix :=
  no_point_regular_or_one_rotational_steiner_fifty_one_six

/-- Abelian one-rotational impossibility for `S(2, 6, 61)` (`2-(61, 6, 1)`): no finite commutative
group of order `60` admits a one-rotational `S(2, 6, 61)` design. -/
@[open_question, search_keys "S(2, 6, 61)" "2-(61, 6, 1)" "1-rotational Steiner system"
  "abelian group order 60"]
def NoAbelianOneRotationalSteinerSixtyOneSix : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G],
    Fintype.card G = 60 →
    ¬ ∃ blocks : Finset (Finset (Option G)), IsOneRotationalSteinerTwoDesign G 6 blocks

theorem noAbelianOneRotationalSteinerSixtyOneSix_proved :
    NoAbelianOneRotationalSteinerSixtyOneSix :=
  fun _ _ _ _ hcard => no_abelian_one_rotational_steiner_sixty_one_six hcard

/-- Complete all-group point-regular (`|G| = v`) and one-rotational (`|G| = v - 1`) impossibility
for the undecided Table II.3.4 Handbook cases `S(2, 6, 166)`, `S(2, 6, 256)`, and `S(2, 6, 346)`. -/
@[open_question, search_keys "S(2, 6, 166)" "S(2, 6, 256)" "S(2, 6, 346)"
  "1-rotational Steiner system" "point-regular Steiner system"]
def NoPointRegularOrOneRotationalSteinerSmallEvenHandbookOrders : Prop :=
  ((∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = 166 → ¬ ∃ blocks, IsPointRegularSteinerTwoDesign G 6 blocks) ∧
   (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = 165 → ¬ ∃ blocks, IsOneRotationalSteinerTwoDesign G 6 blocks)) ∧
  ((∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = 256 → ¬ ∃ blocks, IsPointRegularSteinerTwoDesign G 6 blocks) ∧
   (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = 255 → ¬ ∃ blocks, IsOneRotationalSteinerTwoDesign G 6 blocks)) ∧
  ((∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = 346 → ¬ ∃ blocks, IsPointRegularSteinerTwoDesign G 6 blocks) ∧
   (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = 345 → ¬ ∃ blocks, IsOneRotationalSteinerTwoDesign G 6 blocks))

theorem noPointRegularOrOneRotationalSteinerSmallEvenHandbookOrders_proved :
    NoPointRegularOrOneRotationalSteinerSmallEvenHandbookOrders :=
  no_point_regular_or_one_rotational_steiner_six_small_even_handbook

/-- Sylow-`7` orbit-budget impossibility of one-rotational constructions over *every* finite group
of order `v - 1` for the undecided Table II.3.5 Handbook cases `S(2, 7, 85)`, `S(2, 7, 127)`, and
`S(2, 7, 715)`. -/
@[open_question, search_keys "S(2, 7, 85)" "S(2, 7, 127)" "S(2, 7, 715)"
  "1-rotational Steiner system" "Sylow subgroup obstruction"]
def NoOneRotationalSteinerSevenSmallHandbookOrders : Prop :=
  (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
    Fintype.card G = 84 → ¬ ∃ blocks, IsOneRotationalSteinerTwoDesign G 7 blocks) ∧
  (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
    Fintype.card G = 126 → ¬ ∃ blocks, IsOneRotationalSteinerTwoDesign G 7 blocks) ∧
  (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
    Fintype.card G = 714 → ¬ ∃ blocks, IsOneRotationalSteinerTwoDesign G 7 blocks)

theorem noOneRotationalSteinerSevenSmallHandbookOrders_proved :
    NoOneRotationalSteinerSevenSmallHandbookOrders :=
  no_one_rotational_steiner_seven_handbook_orders

/-- Landmark open existence problem: does there exist a Steiner two-design `S(2, 6, 51)`
(`2-(51, 6, 1)` design with `85` blocks of size `6`)? Since Bruck–Ryser rules out `S(2, 6, 31)`,
Doyen / Denniston construct `S(2, 6, 36)` and `S(2, 6, 46)` is ruled out (Houghten–Lam–Thiel–Parker;
Koval 2026), `v = 51` is the smallest undecided order for any Steiner two-design with `k = 6`. -/
@[open_question, search_keys "2-(51, 6, 1)" "S(2, 6, 51)" "Steiner 2-design 51"
  "Handbook of Combinatorial Designs"]
def SteinerTwoDesignFiftyOneSixExists : Prop :=
  ∃ blocks : Finset (Finset (Fin 51)), IsSteinerTwoDesign (Fin 51) 6 blocks

/-- Landmark open existence problem: does there exist a Steiner two-design `S(2, 6, 61)`
(`2-(61, 6, 1)` design with `122` blocks of size `6`)? -/
@[open_question, search_keys "2-(61, 6, 1)" "S(2, 6, 61)" "Steiner 2-design 61"
  "Handbook of Combinatorial Designs"]
def SteinerTwoDesignSixtyOneSixExists : Prop :=
  ∃ blocks : Finset (Finset (Fin 61)), IsSteinerTwoDesign (Fin 61) 6 blocks

/-- Landmark open existence problem: does there exist a Steiner two-design `S(2, 6, 81)`
(`2-(81, 6, 1)` design with `216` blocks of size `6`)? -/
@[open_question, search_keys "2-(81, 6, 1)" "S(2, 6, 81)" "Steiner 2-design 81"
  "Handbook of Combinatorial Designs"]
def SteinerTwoDesignEightyOneSixExists : Prop :=
  ∃ blocks : Finset (Finset (Fin 81)), IsSteinerTwoDesign (Fin 81) 6 blocks

end TruthMines.SteinerTwoDesignFrontiers
