import TruthMines.ProjectivePlaneOrder12.Main

/-!
# Settled Theorems and Open Frontier Questions on Projective Planes of Order `12`

Registers the settled theorems — the conditional maximal-arc order-`3` subplane cap `|ℱ| ≤ 10`
(taking the two-boundedness hypothesis `htwo` explicitly), the unconditional abstract Barlotti
`9 → 10` extension, and the unconditional Witt–Möbius `PG(3, 3)` rigidity / sharp non-`PG(3, 3)`
threshold `8` — alongside the unsettled existence questions for projective planes of order `12` and
order-`3` subplanes therein.
-/

set_option autoImplicit false

namespace TruthMines.ProjectivePlaneOrder12

open Configuration

/-- Conditional bound `|ℱ| ≤ 10` for point-distinct families `ℱ` of embedded order-`3` subplanes
inside the `40`-point maximal `(40, 4)`-arc `K = π₀ ∪ F` of a projective plane of order `12`,
taking as an explicit formal hypothesis (`htwo`) that no `4`-secant line of `K` lies in three
members of `ℱ`. Externally, Tomar (`https://hexagonmath.org/2611.00389`, Theorem A /
Corollary 7.7) proves `htwo` for all order-`3` subplanes in `K` and deduces `|ℱ| ≤ 14`; this
theorem sharpens that step from `14` to `10`. -/
def Order12MaximalArcSubplaneCap10 : Prop :=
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

theorem order12MaximalArcSubplaneCap10_proved : Order12MaximalArcSubplaneCap10 :=
  fun _ _ _ _ _ _ _ _ _ π₀ hord ℱ hsub hinj htwo =>
    π₀.order12_maximalArc_subplane_card_le_10 hord ℱ hsub hinj htwo

/-- Abstract Barlotti `9 → 10` extension theorem: in every Steiner system `S(2, 4, 40)` (without
assuming Veblen–Young), every two-bounded family of `9` order-`3` subplanes extends to a
two-bounded family of `10` order-`3` subplanes. -/
def Steiner4_40Barlotti9To10Extension : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Steiner4_40 V)
    (S : Finset (Finset V)),
    D.IsTwoBoundedSubplaneFamily S → S.card = 9 →
    ∃ U₁₀ : Finset V, U₁₀ ∉ S ∧
      D.IsTwoBoundedSubplaneFamily (insert U₁₀ S) ∧ (insert U₁₀ S).card = 10

theorem steiner4_40Barlotti9To10Extension_proved :
    Steiner4_40Barlotti9To10Extension :=
  fun _ _ _ D _ hS h9 => D.subplanes_9_extend_to_10 hS h9

/-- Witt–Möbius `S(3, 4, 10)` rigidity and sharp non-`PG(3, 3)` threshold `8`: a Steiner system
`D : S(2, 4, 40)` admits a two-bounded family of `≥ 9` order-`3` subplanes if and only if
`D ≅ PG(3, 3)`, and `8` is achieved by an explicit non-`PG(3, 3)` design. -/
def Steiner4_40_9SubplanesCharacterizesPG3_3 : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (D : Steiner4_40 V),
    (∃ S : Finset (Finset V), D.IsTwoBoundedSubplaneFamily S ∧ 9 ≤ S.card) ↔
      Nonempty (SteinerIso D pg3_3)) ∧
  (IsEmpty (SteinerIso nonProjective8Witness pg3_3) ∧
    nonProjective8Witness.IsTwoBoundedSubplaneFamily nonProjective8Subplanes ∧
    nonProjective8Subplanes.card = 8)

theorem steiner4_40_9SubplanesCharacterizesPG3_3_proved :
    Steiner4_40_9SubplanesCharacterizesPG3_3 :=
  ⟨fun _ _ _ D => steiner4_40_twoBounded_classification.2.2.2.1 D,
    steiner4_40_twoBounded_classification.2.2.2.2⟩

/-- Classical open existence problem: does there exist a finite projective plane of order `12`
(`157` points and `157` lines)? -/
def ProjectivePlaneOrder12Existence : Prop :=
  ∃ (P L : Type) (_ : Membership P L) (_ : ProjectivePlane P L) (_ : Fintype P) (_ : Fintype L),
    ProjectivePlane.order P L = 12

/-- Open structural subproblem (Bruck 1955; Hall–Roth 1984; Prince 1999; Tomar,
`https://hexagonmath.org/2611.00389`): does there exist a finite projective plane of order `12`
containing an embedded subplane of order `3`? -/
def Order12SubplaneOrder3Existence : Prop :=
  ∃ (P L : Type) (_ : Membership P L) (_ : ProjectivePlane P L)
    (_ : Fintype P) (_ : Fintype L) (_ : DecidableEq P) (_ : DecidableEq L)
    (_ : ∀ (p : P) (l : L), Decidable (p ∈ l)),
    ProjectivePlane.order P L = 12 ∧ Nonempty (EmbeddedOrder3Subplane P L)

end TruthMines.ProjectivePlaneOrder12
