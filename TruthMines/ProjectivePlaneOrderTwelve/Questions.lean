import TruthMines.Frontier
import TruthMines.ProjectivePlaneOrderTwelve.Main

/-!
# Settled Theorems and Open Frontier Questions on Projective Planes of Order `12`

Registers the settled theorems — the conditional maximal-arc order-`3` subplane cap `|ℱ| ≤ 10`
(taking the two-boundedness hypothesis `htwo` explicitly), the unconditional abstract Barlotti
`9 → 10` extension, and the unconditional Witt–Möbius `PG(3, 3)` rigidity / sharp non-`PG(3, 3)`
threshold `8` — alongside the unsettled existence questions for projective planes of order `12` and
order-`3` subplanes therein.
-/

set_option autoImplicit false

namespace TruthMines.ProjectivePlaneOrderTwelve

open Configuration

/-- Conditional bound `|ℱ| ≤ 10` for point-distinct families `ℱ` of embedded order-`3` subplanes
inside the `40`-point maximal `(40, 4)`-arc `K = π₀ ∪ F` of a projective plane of order `12`,
taking as an explicit formal hypothesis (`htwo`) that no `4`-secant line of `K` lies in three
members of `ℱ`. Externally, Tomar (`https://hexagonmath.org/2611.00389`, Theorem A /
Corollary 7.7) proves `htwo` for all order-`3` subplanes in `K` and deduces `|ℱ| ≤ 14`; this
theorem sharpens that step from `14` to `10`. -/
@[open_question, search_keys "projective plane of order 12" "subplanes of order 3"
  "maximal arc" "Tomar Corollary 7.7"]
def OrderTwelveMaximalArcSubplaneCapTen : Prop :=
  ∀ (P L : Type) [Membership P L] [ProjectivePlane P L]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)]
    (π₀ : EmbeddedOrderThreeSubplane P L),
    ProjectivePlane.order P L = 12 →
    ∀ (ℱ : Finset (EmbeddedOrderThreeSubplane P L)),
      (∀ π' ∈ ℱ, π'.points ⊆ π₀.maximalArcFour) →
      Set.InjOn EmbeddedOrderThreeSubplane.points
        (ℱ : Set (EmbeddedOrderThreeSubplane P L)) →
      (∀ l : L, (π₀.maximalArcFour.filter (· ∈ l)).card = 4 →
        (ℱ.filter (fun π' => l ∈ π'.lines)).card ≤ 2) →
      ℱ.card ≤ 10

theorem orderTwelveMaximalArcSubplaneCapTen_proved : OrderTwelveMaximalArcSubplaneCapTen :=
  fun _ _ _ _ _ _ _ _ _ π₀ hord ℱ hsub hinj htwo =>
    π₀.orderTwelve_maximalArc_subplane_card_le_ten hord ℱ hsub hinj htwo

/-- Abstract Barlotti `9 → 10` extension theorem: in every Steiner system `S(2, 4, 40)` (without
assuming Veblen–Young), every two-bounded family of `9` order-`3` subplanes extends to a
two-bounded family of `10` order-`3` subplanes. -/
@[open_question, search_keys "Steiner system S(2, 4, 40)" "Barlotti extension"
  "subplanes of order 3" "maximal arc order 12"]
def SteinerFourFortyBarlottiNineToTenExtension : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : SteinerFourForty V)
    (S : Finset (Finset V)),
    D.IsTwoBoundedSubplaneFamily S → S.card = 9 →
    ∃ U₁₀ : Finset V, U₁₀ ∉ S ∧
      D.IsTwoBoundedSubplaneFamily (insert U₁₀ S) ∧ (insert U₁₀ S).card = 10

theorem steinerFourFortyBarlottiNineToTenExtension_proved :
    SteinerFourFortyBarlottiNineToTenExtension :=
  fun _ _ _ D _ hS h9 => D.nine_subplanes_extend_to_ten hS h9

/-- Witt–Möbius `S(3, 4, 10)` rigidity and sharp non-`PG(3, 3)` threshold `8`: a Steiner system
`D : S(2, 4, 40)` admits a two-bounded family of `≥ 9` order-`3` subplanes if and only if
`D ≅ PG(3, 3)`, and `8` is achieved by an explicit non-`PG(3, 3)` design. -/
@[open_question, search_keys "S(2, 4, 40)" "PG(3, 3) characterization"
  "Möbius plane S(3, 4, 10)" "Tomar Theorem A" "projective plane of order 12"]
def SteinerFourFortyNineSubplanesCharacterizesPGThreeThree : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (D : SteinerFourForty V),
    (∃ S : Finset (Finset V), D.IsTwoBoundedSubplaneFamily S ∧ 9 ≤ S.card) ↔
      Nonempty (SteinerIso D pgThreeThree)) ∧
  (IsEmpty (SteinerIso nonProjectiveEightWitness pgThreeThree) ∧
    nonProjectiveEightWitness.IsTwoBoundedSubplaneFamily nonProjectiveEightSubplanes ∧
    nonProjectiveEightSubplanes.card = 8)

theorem steinerFourFortyNineSubplanesCharacterizesPGThreeThree_proved :
    SteinerFourFortyNineSubplanesCharacterizesPGThreeThree :=
  ⟨fun _ _ _ D => steinerFourForty_twoBounded_classification.2.2.2.1 D,
    steinerFourForty_twoBounded_classification.2.2.2.2⟩

/-- Classical open existence problem: does there exist a finite projective plane of order `12`
(`157` points and `157` lines)? -/
@[open_question, search_keys "projective plane of order 12" "finite projective plane existence"
  "157 points"]
def ProjectivePlaneOrderTwelveExistence : Prop :=
  ∃ (P L : Type) (_ : Membership P L) (_ : ProjectivePlane P L) (_ : Fintype P) (_ : Fintype L),
    ProjectivePlane.order P L = 12

/-- Open structural subproblem (Bruck 1955; Hall–Roth 1984; Prince 1999; Tomar,
`https://hexagonmath.org/2611.00389`): does there exist a finite projective plane of order `12`
containing an embedded subplane of order `3`? -/
@[open_question, search_keys "projective plane of order 12" "subplane of order 3"
  "Hall Roth 1984" "hexagon:2611.00389"]
def OrderTwelveSubplaneOrderThreeExistence : Prop :=
  ∃ (P L : Type) (_ : Membership P L) (_ : ProjectivePlane P L)
    (_ : Fintype P) (_ : Fintype L) (_ : DecidableEq P) (_ : DecidableEq L)
    (_ : ∀ (p : P) (l : L), Decidable (p ∈ l)),
    ProjectivePlane.order P L = 12 ∧ Nonempty (EmbeddedOrderThreeSubplane P L)

end TruthMines.ProjectivePlaneOrderTwelve
