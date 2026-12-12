import TruthMines.Frontier
import TruthMines.BinaryQFanoAlphaBounds.NonSpanningAndMainBounds

/-!
# Named Questions and Frontier for Hyperplane Sections and `α`-Points of Binary `q`-Fano Designs

This module registers our machine-checked advances on **Problems 8.1 and 8.2** of Sascha Kurz,
*"Alpha-points of a putative binary `q`-analog of the Fano plane"* (`arXiv:2611.30333v1`,
November 23, 2026), together with the remaining open existence and extremal-section problems for
binary `q`-analogues of the Fano plane (`2-(7, 3, 1)_2` subspace designs):

* **Settled non-focal and `β`-flat bounds for hyperplane sections in `PG(5, 2)`**
  (`HyperplaneSectionNonFocalFortyFourAndBetaFlatNineteenBound`):
  proves that every hyperplane section `𝒦 : HyperplaneSection (Fin 6 → ZMod 2)` (`45` planes in
  `𝔽_2^6` covering every nonzero point `5` times with no line in two planes) has at least `44`
  non-focal points (`44 ≤ (nonFocalPoints 𝒦).card`, improving Kurz Theorem 6.10 from `41` to `44`
  on **Problem 8.1**) and at most `19` `β`-flats (`(betaFlats 𝒦).card ≤ 19`, narrowing
  **Problem 8.2** from `[15, 22]` to `[15, 19]`, with `15` attained explicitly by
  `fortyEightHyperplaneSection`), plus the stronger non-spanning bound `45 ≤ |𝒳_H|` and
  `|β_H| ≤ 18` whenever `⟨𝒜'_H⟩ ≠ ⊤`.
* **Settled global non-`α`-point, `α`-point, and `β`-flat bounds for `2-(7, 3, 1)_2` designs**
  (`BinaryQFanoAlphaThirtyFiveAndNonAlphaNinetyTwoBound`):
  transfers `44 ≤ |𝒳_H|` via the binary Griesmer bound (`griesmerThreshold7 44 = 92`) and
  five-subspace/hyperplane double counting (`⌈127 · 44 / 3⌉ = 1863` of `2667` five-subspaces) to
  prove that every putative binary `q`-analogue of the Fano plane `𝒟 : BinaryQFanoDesign (Fin 7 → ZMod 2)`
  satisfies `92 ≤ (nonAlphaPoints 𝒟).card`, `(alphaPoints 𝒟).card ≤ 35`, and at least `1863`
  non-`β`-flats (at most `804` design `β`-flats), improving Kurz Corollary 6.12 (`|𝒩| ≥ 85`,
  `|𝒜| ≤ 42`, `≥ 1736` non-`β`-flats).
* **Open frontier**:
  1. `BinaryQFanoPlaneExistenceQuestion`: existence of a `2-(7, 3, 1)_2` subspace design over
     `𝔽_2`, the smallest open `q`-analogue of a Steiner system (Thomas 1987; Kiermaier–Kurz–Wassermann
     2018; Kiermaier 2022; Kurz 2026).
  2. `HyperplaneSectionSixteenBetaFlatsExistenceQuestion` (**Kurz 2026 Problem 8.2**): does there
     exist a hyperplane section in `PG(5, 2)` with strictly more than `15` `β`-flats (equivalently,
     between `16` and `19` `β`-flats, or fewer than `48` non-focal points)?
  3. `BinaryQFanoZeroAlphaPointsConjecture`: does every `2-(7, 3, 1)_2` subspace design have zero
     `α`-points (as already known when `|Aut(𝒟)| ≥ 2` by Kiermaier–Kurz–Wassermann 2018)?
-/

set_option autoImplicit false

namespace TruthMines.BinaryQFanoAlphaBounds

open scoped Classical

/-! ## Settled questions -/

/-- **Advances on Kurz (2026) Problems 8.1 and 8.2 for Hyperplane Sections in `PG(5, 2)`**:
every hyperplane section `𝒦` on `𝔽_2^6` has at least `44` non-focal points and at most `19`
`β`-flats (improving Kurz Theorem 6.10 from `41` / `22` to `44` / `19`), has at least `45`
non-focal points and at most `18` `β`-flats whenever its focal points do not span `𝔽_2^6`, and
there exists an explicit hyperplane section attaining `15` `β`-flats and `48` non-focal points. -/
@[open_question, search_keys "q-analog of the Fano plane" "hyperplane section" "beta-flats" "focal points" "Sascha Kurz" "2611.30333"]
def HyperplaneSectionNonFocalFortyFourAndBetaFlatNineteenBound : Prop :=
  (∀ 𝒦 : HyperplaneSection (Fin 6 → ZMod 2),
    44 ≤ (nonFocalPoints 𝒦).card ∧
    (betaFlats 𝒦).card ≤ 19 ∧
    44 ≤ (nonBetaFlats 𝒦).card) ∧
  (∀ 𝒦 : HyperplaneSection (Fin 6 → ZMod 2),
    Submodule.span (ZMod 2) (focalPoints 𝒦 : Set (Fin 6 → ZMod 2)) ≠ ⊤ →
    45 ≤ (nonFocalPoints 𝒦).card ∧ (betaFlats 𝒦).card ≤ 18) ∧
  (∃ 𝒦 : HyperplaneSection (Fin 6 → ZMod 2),
    (betaFlats 𝒦).card = 15 ∧ (nonFocalPoints 𝒦).card = 48)

/-- Unconditional formal proof of `HyperplaneSectionNonFocalFortyFourAndBetaFlatNineteenBound`. -/
theorem hyperplaneSectionNonFocalFortyFourAndBetaFlatNineteenBound_proved :
    HyperplaneSectionNonFocalFortyFourAndBetaFlatNineteenBound :=
  ⟨fun 𝒦 =>
    ⟨card_nonFocalPoints_ge_forty_four 𝒦,
     card_betaFlats_le_nineteen 𝒦,
     card_nonBetaFlats_ge_forty_four 𝒦⟩,
   fun 𝒦 hns =>
    ⟨card_nonFocalPoints_ge_forty_five_of_span_ne_top 𝒦 hns,
     card_betaFlats_le_eighteen_of_span_ne_top 𝒦 hns⟩,
   ⟨fortyEightHyperplaneSection,
    fortyEightHyperplaneSection_betaFlats_and_nonFocalPoints.1,
    fortyEightHyperplaneSection_betaFlats_and_nonFocalPoints.2⟩⟩

/-- **Improved Global `α`-Point, Non-`α`-Point, and `β`-Flat Bounds for Binary `q`-Fano Designs
(`2-(7, 3, 1)_2`)**:
every binary `q`-analogue of the Fano plane `𝒟 : BinaryQFanoDesign (Fin 7 → ZMod 2)` has at least
`44` non-`α`-points and at most `19` `α`-points in every hyperplane `H` (`dim H = 6`), at least
`92` non-`α`-points and at most `35` `α`-points globally, and at least `1863` five-subspaces that
are not design `β`-flats (at most `804` design `β`-flats), improving Kurz (2026, Corollary 6.12)
from `85`, `42`, and `1736` (`931`). -/
@[open_question, search_keys "binary q-analog of the Fano plane" "alpha-points" "2-(7,3,1)_2" "Michael Kiermaier" "Sascha Kurz" "2611.30333"]
def BinaryQFanoAlphaThirtyFiveAndNonAlphaNinetyTwoBound : Prop :=
  ∀ 𝒟 : BinaryQFanoDesign (Fin 7 → ZMod 2),
    (∀ H : Submodule (ZMod 2) (Fin 7 → ZMod 2),
      Module.finrank (ZMod 2) H = 6 →
      44 ≤ ((nonAlphaPoints 𝒟).filter (· ∈ H)).card ∧
      ((alphaPoints 𝒟).filter (· ∈ H)).card ≤ 19) ∧
    92 ≤ (nonAlphaPoints 𝒟).card ∧
    (alphaPoints 𝒟).card ≤ 35 ∧
    1863 ≤ (Finset.univ.filter (fun F : Submodule (ZMod 2) (Fin 7 → ZMod 2) =>
      Module.finrank (ZMod 2) F = 5 ∧ ¬ IsDesignBetaFlat 𝒟 F)).card ∧
    (Finset.univ.filter (fun F : Submodule (ZMod 2) (Fin 7 → ZMod 2) =>
      IsDesignBetaFlat 𝒟 F)).card ≤ 804

/-- Unconditional formal proof of `BinaryQFanoAlphaThirtyFiveAndNonAlphaNinetyTwoBound`. -/
theorem binaryQFanoAlphaThirtyFiveAndNonAlphaNinetyTwoBound_proved :
    BinaryQFanoAlphaThirtyFiveAndNonAlphaNinetyTwoBound :=
  fun 𝒟 =>
    ⟨fun _ hH =>
      ⟨card_nonAlphaPoints_inter_hyperplane_ge_forty_four 𝒟 hH,
       card_alphaPoints_inter_hyperplane_le_nineteen 𝒟 hH⟩,
     card_nonAlphaPoints_ge_ninety_two 𝒟,
     card_alphaPoints_le_thirty_five 𝒟,
     card_nonDesignBetaFlats_ge_1863 𝒟,
     card_designBetaFlats_le_804 𝒟⟩

/-! ## Open questions -/

/-- **Existence of a Binary `q`-Analogue of the Fano Plane (`2-(7, 3, 1)_2` Subspace Design)**:
does there exist a collection of `3`-dimensional subspaces of `𝔽_2^7` such that every
`2`-dimensional subspace of `𝔽_2^7` is contained in a unique `3`-dimensional block? -/
@[open_question, search_keys "q-analog of the Fano plane" "2-(7,3,1)_2" "subspace design" "Simon Thomas" "Kiermaier Kurz Wassermann"]
def BinaryQFanoPlaneExistenceQuestion : Prop :=
  Nonempty (BinaryQFanoDesign (Fin 7 → ZMod 2))

/-- **Kurz (2026) Problem 8.2 (`16` to `19` `β`-Flats in a Hyperplane Section of `PG(5, 2)`)**:
does there exist a hyperplane section `𝒦 : HyperplaneSection (Fin 6 → ZMod 2)` with at least `16`
`β`-flats (equivalently, fewer than `48` non-focal points; at most `19` `β`-flats by
`card_betaFlats_le_nineteen`)? -/
@[open_question, search_keys "Problem 8.2" "beta-flats" "hyperplane section" "PG(5,2)" "Sascha Kurz" "2611.30333"]
def HyperplaneSectionSixteenBetaFlatsExistenceQuestion : Prop :=
  ∃ 𝒦 : HyperplaneSection (Fin 6 → ZMod 2), 16 ≤ (betaFlats 𝒦).card

/-- **No-`α`-Point Conjecture for Binary `q`-Fano Designs**:
does every `2-(7, 3, 1)_2` subspace design have zero `α`-points (`alphaPoints 𝒟 = ∅`), matching
the automorphism-nontrivial case proved by Kiermaier, Kurz, and Wassermann (2018)? -/
@[open_question, search_keys "alpha-points" "q-analogs of the Fano plane" "geometric line spread" "Michael Kiermaier" "2611.30333"]
def BinaryQFanoZeroAlphaPointsConjecture : Prop :=
  ∀ 𝒟 : BinaryQFanoDesign (Fin 7 → ZMod 2), (alphaPoints 𝒟).card = 0

end TruthMines.BinaryQFanoAlphaBounds
