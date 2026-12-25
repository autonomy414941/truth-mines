module

public import TruthMines.Results.ProjectivePlaneOrder12.Statement.Defs

/-!
# Statements for Order-`3` Subplanes and Maximal Arcs in Projective Planes of Order `12`

Headline claims for the conditional maximal-arc order-`3` subplane cap `|ℱ| ≤ 10`, the
unconditional abstract Barlotti `9 → 10` extension, the unconditional Witt–Möbius `PG(3, 3)`
rigidity / sharp non-`PG(3, 3)` threshold `8`, and the complete two-bounded `S(2, 4, 40)`
classification.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProjectivePlaneOrder12

open Configuration

/-- Conditional bound `|ℱ| ≤ 10` for point-distinct families `ℱ` of embedded order-`3` subplanes
inside the `40`-point maximal `(40, 4)`-arc `K = π₀ ∪ F` of a projective plane of order `12`,
taking as an explicit formal hypothesis (`htwo`) that no `4`-secant line of `K` lies in three
members of `ℱ`. -/
def Claim.order12MaximalArcSubplaneCap10_proved : Prop :=
  ∀ (P L : Type) [Membership P L] [ProjectivePlane P L]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)]
    (π₀ : EmbeddedOrder3Subplane P L),
    ProjectivePlane.order P L = 12 →
    ∀ (ℱ : Finset (EmbeddedOrder3Subplane P L)),
      (∀ π' ∈ ℱ, π'.points ⊆ π₀.maximalArc4) →
      Set.InjOn EmbeddedOrder3Subplane.points
        (ℱ : Set (EmbeddedOrder3Subplane P L)) →
      (∀ l : L, (π₀.maximalArc4.filter (· ∈ l)).card = 4 →
        (ℱ.filter (fun π' => l ∈ π'.lines)).card ≤ 2) →
      ℱ.card ≤ 10

/-- Abstract Barlotti `9 → 10` extension theorem: in every Steiner system `S(2, 4, 40)` (without
assuming Veblen–Young), every two-bounded family of `9` order-`3` subplanes extends to a
two-bounded family of `10` order-`3` subplanes. -/
def Claim.steiner4_40Barlotti9To10Extension_proved : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Steiner4_40 V)
    (S : Finset (Finset V)),
    D.IsTwoBoundedSubplaneFamily S → S.card = 9 →
    ∃ U₁₀ : Finset V, U₁₀ ∉ S ∧
      D.IsTwoBoundedSubplaneFamily (insert U₁₀ S) ∧ (insert U₁₀ S).card = 10

/-- Witt–Möbius `S(3, 4, 10)` rigidity and sharp non-`PG(3, 3)` threshold `8`: a Steiner system
`D : S(2, 4, 40)` admits a two-bounded family of `≥ 9` order-`3` subplanes if and only if
`D ≅ PG(3, 3)`, and `8` is achieved by an explicit non-`PG(3, 3)` design. -/
def Claim.steiner4_40_9SubplanesCharacterizesPG3_3_proved : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (D : Steiner4_40 V),
    (∃ S : Finset (Finset V), D.IsTwoBoundedSubplaneFamily S ∧ 9 ≤ S.card) ↔
      Nonempty (SteinerIso D pg3_3)) ∧
  (IsEmpty (SteinerIso nonProjective8Witness pg3_3) ∧
    nonProjective8Witness.IsTwoBoundedSubplaneFamily nonProjective8Subplanes ∧
    nonProjective8Subplanes.card = 8)

/-- Complete classification of two-bounded order-`3` subplane caps in `S(2, 4, 40)` designs. -/
def Claim.steiner4_40_twoBounded_classification : Prop :=
  (∀ {V : Type} [Fintype V] [DecidableEq V] (D : Steiner4_40 V)
    {S : Finset (Finset V)}, D.IsTwoBoundedSubplaneFamily S → S.card ≤ 10) ∧
  (pg3_3.IsTwoBoundedSubplaneFamily ellipticOvoidSubplanes ∧
    ellipticOvoidSubplanes.card = 10) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] (D : Steiner4_40 V)
    {S : Finset (Finset V)}, D.IsTwoBoundedSubplaneFamily S → S.card = 9 →
      ∃ U₁₀ : Finset V, U₁₀ ∉ S ∧
        D.IsTwoBoundedSubplaneFamily (insert U₁₀ S) ∧ (insert U₁₀ S).card = 10) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] (D : Steiner4_40 V),
    (∃ S : Finset (Finset V), D.IsTwoBoundedSubplaneFamily S ∧ 9 ≤ S.card) ↔
      Nonempty (SteinerIso D pg3_3)) ∧
  (IsEmpty (SteinerIso nonProjective8Witness pg3_3) ∧
    nonProjective8Witness.IsTwoBoundedSubplaneFamily nonProjective8Subplanes ∧
    nonProjective8Subplanes.card = 8)

end TruthMines.Results.ProjectivePlaneOrder12
