import TruthMines.ProjectivePlaneOrderTwelve.WittMoebiusRigidity

/-!
# Main Theorems on Order-`3` Subplanes and Maximal Arcs in Projective Planes of Order `12`

This module lifts our unconditional abstract `S(2, 4, 40)` theorems (`DualArcCapBound`,
`BarlottiExtension`, `ExplicitSteinerDesigns`, and `WittMoebiusRigidity`) to Mathlib's
`Configuration.ProjectivePlane P L` of order `12` (`ProjectivePlane.order P L = 12`) relative to
an embedded order-`3` subplane `π₀ : EmbeddedOrderThreeSubplane P L`, keeping the two external
geometric inputs (`htwo` and `hnotPG`) as explicit formal hypotheses:

* **`orderTwelve_maximalArc_subplane_card_le_ten`**: given the explicit formal hypothesis `htwo`
  that no `4`-secant line of `K = π₀.maximalArcFour` belongs to three subplanes of `ℱ`, proves
  `ℱ.card ≤ 10`. Externally, Tomar (`https://hexagonmath.org/2611.00389`, Theorem A /
  Corollary 7.7, combining Theorem 7.6 and Lemma 7.4) proves `htwo` for all order-`3` subplanes
  contained in `K` and deduces `|ℱ| ≤ 14`; feeding that external derivation into this theorem
  lowers the bound from `14` to the sharp universal `S(2, 4, 40)` cap `10`.
* **`orderTwelve_maximalArc_subplane_dichotomy_eight_or_pgThreeThree`** and
  **`orderTwelve_maximalArc_subplane_card_le_eight_of_not_pgThreeThree`**: given `htwo`, establishes
  the dichotomy `ℱ.card ≤ 8 ∨ Nonempty (SteinerIso (π₀.secantSteinerSystem hord) pgThreeThree)`;
  given in addition the explicit formal hypothesis `hnotPG` that `π₀.secantSteinerSystem hord` is
  not isomorphic to `PG(3, 3)`, lowers the bound to `ℱ.card ≤ 8`. Externally, `hnotPG` holds in
  every projective plane of order `12` because `PG(3, 3)` has no covering set of spreads
  (Prince 1999, completing Hall–Roth 1984; independently re-verified and strengthened in Tomar,
  `https://hexagonmath.org/2611.00389`, Theorems 4.4, 4.5, and Theorem B). The threshold `8` is
  proved strictly sharp among non-`PG(3, 3)` Steiner systems `S(2, 4, 40)`.
* **`steinerFourForty_twoBounded_classification`**: packages the unconditional sharp `8`/`10`
  classification of two-bounded order-`3` subplane families across all abstract `S(2, 4, 40)`
  designs.
-/

set_option autoImplicit false

namespace TruthMines.ProjectivePlaneOrderTwelve

open Configuration

section OrderTwelveResults

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]
  [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
  [∀ (p : P) (l : L), Decidable (p ∈ l)]

namespace EmbeddedOrderThreeSubplane

/-- Embed an order-`3` subplane `π'` into the `40`-point subtype `{ x : P // x ∈ π₀.maximalArcFour }`. -/
def toArcSubplane (π₀ π' : EmbeddedOrderThreeSubplane P L) :
    Finset { x : P // x ∈ π₀.maximalArcFour } :=
  Finset.univ.filter (fun x => x.1 ∈ π'.points)

/-- Any family `ℱ` of embedded order-`3` subplanes inside `π₀.maximalArcFour` with distinct point
sets and at most two subplanes sharing any `4`-secant line defines a two-bounded subplane family of
the same cardinality inside `π₀.secantSteinerSystem hord`. -/
theorem embeddedFamily_to_twoBounded (π₀ : EmbeddedOrderThreeSubplane P L)
    (hord : ProjectivePlane.order P L = 12)
    (ℱ : Finset (EmbeddedOrderThreeSubplane P L))
    (hsub : ∀ π' ∈ ℱ, π'.points ⊆ π₀.maximalArcFour)
    (hinj : Set.InjOn EmbeddedOrderThreeSubplane.points
      (ℱ : Set (EmbeddedOrderThreeSubplane P L)))
    (htwo : ∀ l : L, (π₀.maximalArcFour.filter (· ∈ l)).card = 4 →
      (ℱ.filter (fun π' => l ∈ π'.lines)).card ≤ 2) :
    (π₀.secantSteinerSystem hord).IsTwoBoundedSubplaneFamily (ℱ.image π₀.toArcSubplane) ∧
      (ℱ.image π₀.toArcSubplane).card = ℱ.card := by
  have hinj_arc : Set.InjOn π₀.toArcSubplane (ℱ : Set (EmbeddedOrderThreeSubplane P L)) := by
    intro π₁ h₁ π₂ h₂ hEq
    rw [Finset.mem_coe] at h₁ h₂
    apply hinj h₁ h₂
    ext y
    constructor
    · intro hy
      have hyK : y ∈ π₀.maximalArcFour := hsub π₁ h₁ hy
      have hmem : (⟨y, hyK⟩ : { x : P // x ∈ π₀.maximalArcFour }) ∈ π₀.toArcSubplane π₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
      rw [hEq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · intro hy
      have hyK : y ∈ π₀.maximalArcFour := hsub π₂ h₂ hy
      have hmem : (⟨y, hyK⟩ : { x : P // x ∈ π₀.maximalArcFour }) ∈ π₀.toArcSubplane π₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
      rw [← hEq] at hmem
      exact (Finset.mem_filter.mp hmem).2
  refine ⟨⟨?_, ?_⟩, Finset.card_image_of_injOn hinj_arc⟩
  · intro U hU
    rcases Finset.mem_image.mp hU with ⟨π', hπ', rfl⟩
    exact π₀.embeddedSubplane_to_steinerSubplane hord π' (hsub π' hπ')
  · intro B hB
    have hB4 : B.card = 4 := (π₀.secantSteinerSystem hord).block_card hB
    simp only [secantSteinerSystem, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hB
    rcases hB with ⟨l, hl4, rfl⟩
    have hsub_lines : (ℱ.image π₀.toArcSubplane).filter
        ((Finset.univ.filter (fun x : { x : P // x ∈ π₀.maximalArcFour } => x.1 ∈ l)) ⊆ ·) ⊆
        (ℱ.filter (fun π' => l ∈ π'.lines)).image π₀.toArcSubplane := by
      intro U hU
      rw [Finset.mem_filter] at hU
      rcases Finset.mem_image.mp hU.1 with ⟨π', hπ', rfl⟩
      refine Finset.mem_image.mpr ⟨π', Finset.mem_filter.mpr ⟨hπ', ?_⟩, rfl⟩
      have hgt1 : 1 < (Finset.univ.filter
          (fun x : { x : P // x ∈ π₀.maximalArcFour } => x.1 ∈ l)).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt1
      have hx' : x.1 ∈ π'.points := (Finset.mem_filter.mp (hU.2 hx)).2
      have hy' : y.1 ∈ π'.points := (Finset.mem_filter.mp (hU.2 hy)).2
      have hxl : x.1 ∈ l := (Finset.mem_filter.mp hx).2
      have hyl : y.1 ∈ l := (Finset.mem_filter.mp hy).2
      have hval_ne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      obtain ⟨l', hl', hxl', hyl'⟩ := π'.mkLine_mem hx' hy' hval_ne
      rcases Nondegenerate.eq_or_eq hxl hyl hxl' hyl' with hEq_pt | hEq_ln
      · exact False.elim (hval_ne hEq_pt)
      · exact hEq_ln ▸ hl'
    calc ((ℱ.image π₀.toArcSubplane).filter
          ((Finset.univ.filter (fun x : { x : P // x ∈ π₀.maximalArcFour } => x.1 ∈ l)) ⊆ ·)).card
        ≤ ((ℱ.filter (fun π' => l ∈ π'.lines)).image π₀.toArcSubplane).card :=
            Finset.card_le_card hsub_lines
      _ ≤ (ℱ.filter (fun π' => l ∈ π'.lines)).card := Finset.card_image_le
      _ ≤ 2 := htwo l hl4

/-- **Conditional Order-`12` Maximal-Arc Subplane Bound (`|ℱ| ≤ 10`):**
In any projective plane `(P, L)` of order `12` with an embedded order-`3` subplane `π₀`, every
point-distinct family `ℱ` of embedded order-`3` subplanes contained in the `40`-point maximal
`(40, 4)`-arc `K = π₀.maximalArcFour` satisfies `ℱ.card ≤ 10`, assuming the formal hypothesis
`htwo` that no `4`-secant line of `K` belongs to three members of `ℱ`.

Externally, Tomar (`https://hexagonmath.org/2611.00389`, Theorem A / Corollary 7.7, combining
Theorem 7.6 and Lemma 7.4) proves `htwo` for all order-`3` subplanes inside `K` and deduces
`|ℱ| ≤ 14`; this theorem sharpens that bound from `14` to `10`. -/
theorem orderTwelve_maximalArc_subplane_card_le_ten (π₀ : EmbeddedOrderThreeSubplane P L)
    (hord : ProjectivePlane.order P L = 12)
    (ℱ : Finset (EmbeddedOrderThreeSubplane P L))
    (hsub : ∀ π' ∈ ℱ, π'.points ⊆ π₀.maximalArcFour)
    (hinj : Set.InjOn EmbeddedOrderThreeSubplane.points
      (ℱ : Set (EmbeddedOrderThreeSubplane P L)))
    (htwo : ∀ l : L, (π₀.maximalArcFour.filter (· ∈ l)).card = 4 →
      (ℱ.filter (fun π' => l ∈ π'.lines)).card ≤ 2) :
    ℱ.card ≤ 10 := by
  obtain ⟨hS, hcard⟩ := π₀.embeddedFamily_to_twoBounded hord ℱ hsub hinj htwo
  rw [← hcard]
  exact (π₀.secantSteinerSystem hord).card_le_ten_of_twoBounded hS

/-- **Conditional Order-`12` Maximal-Arc Subplane Dichotomy (`|ℱ| ≤ 8` or `D(K) ≅ PG(3, 3)`):**
Under the same formal hypotheses (including `htwo`), either `ℱ.card ≤ 8` or the induced `40`-point
Steiner system `π₀.secantSteinerSystem hord` is isomorphic to `pgThreeThree` (`PG(3, 3)`). -/
theorem orderTwelve_maximalArc_subplane_dichotomy_eight_or_pgThreeThree
    (π₀ : EmbeddedOrderThreeSubplane P L)
    (hord : ProjectivePlane.order P L = 12)
    (ℱ : Finset (EmbeddedOrderThreeSubplane P L))
    (hsub : ∀ π' ∈ ℱ, π'.points ⊆ π₀.maximalArcFour)
    (hinj : Set.InjOn EmbeddedOrderThreeSubplane.points
      (ℱ : Set (EmbeddedOrderThreeSubplane P L)))
    (htwo : ∀ l : L, (π₀.maximalArcFour.filter (· ∈ l)).card = 4 →
      (ℱ.filter (fun π' => l ∈ π'.lines)).card ≤ 2) :
    ℱ.card ≤ 8 ∨ Nonempty (SteinerIso (π₀.secantSteinerSystem hord) pgThreeThree) := by
  by_cases hle8 : ℱ.card ≤ 8
  · exact Or.inl hle8
  · right
    obtain ⟨hS, hcard⟩ := π₀.embeddedFamily_to_twoBounded hord ℱ hsub hinj htwo
    exact (π₀.secantSteinerSystem hord).nine_or_more_subplanes_iso_pgThreeThree hS (by omega)

/-- **Conditional `|ℱ| ≤ 8` Bound under Formal `PG(3, 3)` Exclusion (`hnotPG`) and `htwo`:**
Given the explicit formal hypotheses `hnotPG` (`π₀.secantSteinerSystem hord` is not isomorphic to
`pgThreeThree`) and `htwo` (no `4`-secant line of `K` lies in three members of `ℱ`), every
point-distinct family `ℱ` of embedded order-`3` subplanes inside `K = π₀.maximalArcFour` has
cardinality at most `8`.

Externally, `hnotPG` follows from the nonexistence of a covering set of spreads of `PG(3, 3)`
(Prince 1999, completing Hall–Roth 1984; independently re-verified and strengthened in Tomar,
`https://hexagonmath.org/2611.00389`, Theorems 4.4, 4.5, and Theorem B), and `htwo` is proved in
Tomar (`https://hexagonmath.org/2611.00389`, Theorem A / Corollary 7.7). -/
theorem orderTwelve_maximalArc_subplane_card_le_eight_of_not_pgThreeThree
    (π₀ : EmbeddedOrderThreeSubplane P L)
    (hord : ProjectivePlane.order P L = 12)
    (hnotPG : IsEmpty (SteinerIso (π₀.secantSteinerSystem hord) pgThreeThree))
    (ℱ : Finset (EmbeddedOrderThreeSubplane P L))
    (hsub : ∀ π' ∈ ℱ, π'.points ⊆ π₀.maximalArcFour)
    (hinj : Set.InjOn EmbeddedOrderThreeSubplane.points
      (ℱ : Set (EmbeddedOrderThreeSubplane P L)))
    (htwo : ∀ l : L, (π₀.maximalArcFour.filter (· ∈ l)).card = 4 →
      (ℱ.filter (fun π' => l ∈ π'.lines)).card ≤ 2) :
    ℱ.card ≤ 8 := by
  rcases π₀.orderTwelve_maximalArc_subplane_dichotomy_eight_or_pgThreeThree hord ℱ hsub hinj htwo with
    hle8 | hnon
  · exact hle8
  · obtain ⟨iso⟩ := hnon
    exact False.elim (hnotPG.false iso)

end EmbeddedOrderThreeSubplane

end OrderTwelveResults

/-- **Complete Classification of Two-Bounded Order-`3` Subplane Caps in `S(2, 4, 40)` Designs:**
1. Every two-bounded family `S` in any `D : SteinerFourForty V` satisfies `S.card ≤ 10`, attained
   on `pgThreeThree` (`ellipticOvoidSubplanes.card = 10`).
2. Every `9`-element two-bounded family in any `D : SteinerFourForty V` extends inside `D` to a
   `10`-element two-bounded family (no maximal size `9` exists).
3. A design `D : SteinerFourForty V` admits a two-bounded family of size `≥ 9` if and only if `D`
   is isomorphic (`SteinerIso`) to `pgThreeThree`.
4. Every non-`PG(3, 3)` design satisfies `S.card ≤ 8`, and `8` is strictly sharp (attained on
   `nonProjectiveEightWitness`, which satisfies `IsEmpty (SteinerIso nonProjectiveEightWitness pgThreeThree)`). -/
theorem steinerFourForty_twoBounded_classification :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : SteinerFourForty V)
      {S : Finset (Finset V)}, D.IsTwoBoundedSubplaneFamily S → S.card ≤ 10) ∧
    (pgThreeThree.IsTwoBoundedSubplaneFamily ellipticOvoidSubplanes ∧
      ellipticOvoidSubplanes.card = 10) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : SteinerFourForty V)
      {S : Finset (Finset V)}, D.IsTwoBoundedSubplaneFamily S → S.card = 9 →
        ∃ U₁₀ : Finset V, U₁₀ ∉ S ∧
          D.IsTwoBoundedSubplaneFamily (insert U₁₀ S) ∧ (insert U₁₀ S).card = 10) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : SteinerFourForty V),
      (∃ S : Finset (Finset V), D.IsTwoBoundedSubplaneFamily S ∧ 9 ≤ S.card) ↔
        Nonempty (SteinerIso D pgThreeThree)) ∧
    (IsEmpty (SteinerIso nonProjectiveEightWitness pgThreeThree) ∧
      nonProjectiveEightWitness.IsTwoBoundedSubplaneFamily nonProjectiveEightSubplanes ∧
      nonProjectiveEightSubplanes.card = 8) := by
  refine ⟨fun D _ hS => D.card_le_ten_of_twoBounded hS,
    ellipticOvoidSubplanes_twoBounded_and_card,
    fun D _ hS h9 => D.nine_subplanes_extend_to_ten hS h9,
    ?_,
    isEmpty_steinerIso_nonProjectiveEightWitness_pgThreeThree,
    nonProjectiveEightSubplanes_twoBounded_and_card⟩
  intro V _ _ D
  constructor
  · rintro ⟨S, hS, h9⟩
    exact D.nine_or_more_subplanes_iso_pgThreeThree hS h9
  · rintro ⟨iso⟩
    let S' : Finset (Finset V) :=
      ellipticOvoidSubplanes.image (fun U => U.image iso.symm.toEquiv)
    have hinj : Function.Injective (fun U : Finset (Fin 40) => U.image iso.symm.toEquiv) := by
      intro U₁ U₂ hEq
      have hEq' : U₁.image iso.symm.toEquiv = U₂.image iso.symm.toEquiv := hEq
      ext p
      have : iso.symm.toEquiv p ∈ U₁.image iso.symm.toEquiv ↔
          iso.symm.toEquiv p ∈ U₂.image iso.symm.toEquiv := by rw [hEq']
      simpa [iso.symm.toEquiv.injective.eq_iff] using this
    obtain ⟨hO_tb, hO_card⟩ := ellipticOvoidSubplanes_twoBounded_and_card
    refine ⟨S', ⟨?_, ?_⟩, ?_⟩
    · intro U hU
      rcases Finset.mem_image.mp hU with ⟨U₀, hU₀, rfl⟩
      exact iso.symm.map_isOrderThreeSubplane (hO_tb.1 hU₀)
    · intro B hB
      have hB' : B.image iso.toEquiv ∈ pgThreeThree.blocks := iso.map_mem_blocks.mpr hB
      have hsub_f : S'.filter (B ⊆ ·) ⊆
          (ellipticOvoidSubplanes.filter (B.image iso.toEquiv ⊆ ·)).image
            (fun U => U.image iso.symm.toEquiv) := by
        intro U hU
        rw [Finset.mem_filter] at hU
        rcases Finset.mem_image.mp hU.1 with ⟨U₀, hU₀, rfl⟩
        refine Finset.mem_image.mpr ⟨U₀, Finset.mem_filter.mpr ⟨hU₀, ?_⟩, rfl⟩
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hxB, rfl⟩
        rcases Finset.mem_image.mp (hU.2 hxB) with ⟨q, hqU₀, hqx⟩
        have hqp : q = iso.toEquiv x := by
          apply iso.symm.toEquiv.injective
          simpa [SteinerIso.symm] using hqx
        exact hqp ▸ hqU₀
      calc (S'.filter (B ⊆ ·)).card
          ≤ ((ellipticOvoidSubplanes.filter (B.image iso.toEquiv ⊆ ·)).image
              (fun U => U.image iso.symm.toEquiv)).card := Finset.card_le_card hsub_f
        _ ≤ (ellipticOvoidSubplanes.filter (B.image iso.toEquiv ⊆ ·)).card := Finset.card_image_le
        _ ≤ 2 := hO_tb.2 hB'
    · rw [Finset.card_image_of_injective _ hinj, hO_card]; omega

end TruthMines.ProjectivePlaneOrderTwelve
