import TruthMines.Frontier
import TruthMines.LatinTableauConjecture.Basic

/-! # Latin tableaux of shapes with at most two part sizes -/

namespace TruthMines.LatinTableauConjecture

/-- The Latin Tableau Conjecture of Chow, Fan, Goemans and Vondrák: for every Young
diagram, a Latin tableau of type `μ` exists exactly when the chromatic difference
sequence dominates `μ`. -/
@[open_question, search_keys "Latin tableau conjecture" "chromatic difference sequence"
  "Chow Tiefenbruck"]
def LatinTableauConjectureAll : Prop :=
  ∀ yd : YoungDiagram, LatinTableauConjectureFor yd

/-- Theorem A. The Latin Tableau Conjecture holds for every Young diagram whose rows
take at most two distinct lengths. -/
@[open_question, search_keys "Latin tableau conjecture" "two part sizes"
  "chromatic difference sequence"]
def LatinTableauConjectureTwoPartSizes : Prop :=
  ∀ yd : YoungDiagram, yd.rowLens.toFinset.card ≤ 2 → LatinTableauConjectureFor yd

theorem latinTableauConjectureTwoPartSizes_proved : LatinTableauConjectureTwoPartSizes :=
  theoremA_at_most_two_part_sizes

/-- Theorem B. For `λ = (a^p, b^q)` the conditions (C0)–(C5) characterize the types of
Latin tableaux of shape `λ`. -/
@[open_question, search_keys "Latin tableau" "two-part shape" "type characterization"]
def LatinTableauTwoPartTypes : Prop :=
  ∀ (a b p q : ℕ) (hab : b ≤ a) (μ : Nat.Partition (twoPartDiagram a b p q hab).card),
    HasLatinTableau (twoPartDiagram a b p q hab) μ ↔ TwoPartConditions a b p q μ

theorem latinTableauTwoPartTypes_proved : LatinTableauTwoPartTypes :=
  theoremB_twoPart_iff

end TruthMines.LatinTableauConjecture
