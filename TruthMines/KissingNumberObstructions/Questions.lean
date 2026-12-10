import TruthMines.Frontier
import TruthMines.KissingNumberObstructions.TypedPairCaps

/-!
# Named Questions and Frontier for Low-Dimensional Kissing Number Obstructions (`5 ≤ d ≤ 8`)

Registers the genuinely new machine-verified obstructions from this package — quantitative
near-antipodal stability pair caps across `5 ≤ d ≤ 8` (addressing Section 7.2 of Nyam-Osor,
`doi:10.5281/zenodo.24383942`) and unconditional closed-form degree-5 Schur-complement antipodal
pair caps for above-record kissing configurations in `ℝ⁶` (`73 ≤ |X| ≤ 76`) and `ℝ⁷`
(`127 ≤ |X| ≤ 132`) — together with open frontier questions on `D₅` uniqueness (`K5-ANTI40-ROOT`),
`τ_5`, `τ_6`, and `τ_7`.

Classical exact antipodal kissing numbers (`exact_antipodal_kissing_dim5..8`; Levenshtein 1979,
Boyvalenkov 1993, Anstreicher 2002; Lean 4 `d = 5` in Nishiwaki `doi:10.5281/zenodo.24638988` and
`d = 8` in Hashimoto `doi:10.5281/zenodo.24815979`) and elementary `d = 5` Ramsey / 2-point
baselines (`TypedPairCaps.lean`) remain exported library theorems without `@[open_question]` tags.
-/

set_option autoImplicit false

namespace TruthMines.KissingNumberObstructions

open TruthMines.Core

/-! ## Settled questions -/

/-- **Quantitative near-antipodal pair cap in dimension five (`p ≤ 20` for `ε ≤ 1 / 8000`)**:
No kissing configuration in `ℝ⁵` can contain more than `20` distinct unordered pairs `{x, y}` with
`⟨x, y⟩ ≤ -1 + ε` (`0 ≤ ε ≤ 1 / 8000`), establishing quantitative near-antipodal stability beyond
exact `⟨x, y⟩ = -1` pairs (addressing Nyam-Osor `doi:10.5281/zenodo.24383942`, Section 7.2). -/
@[open_question, search_keys "near-antipodal" "kissing configuration" "dimension five" "24383942"]
def DimensionFiveNearAntipodalPairCapTwenty : Prop :=
  ∀ (p : ℕ) (X : Finset (Fin 5 → ℝ)), IsKissingConfiguration 5 X →
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 / 8000 →
      ∀ (x y : Fin p → Fin 5 → ℝ),
        (∀ i, x i ∈ X) → (∀ i, y i ∈ X) →
        (∀ i, euclidDot (x i) (y i) ≤ -1 + ε) →
        Function.Injective (fun i : Fin p => ({x i, y i} : Finset (Fin 5 → ℝ))) →
        p ≤ 20

theorem dimensionFiveNearAntipodalPairCapTwenty_proved :
    DimensionFiveNearAntipodalPairCapTwenty :=
  fun _ _ hX _ hε0 hε1 x y hx hy hnear hdist =>
    near_antipodal_pairs_dim5_le_20 hX hε0 hε1 x y hx hy hnear hdist

/-- **Quantitative near-antipodal pair caps in dimensions six, seven, and eight**:
Explicit rational stability neighborhoods `(ε₆, ε₇, ε₈) = (1 / 190, 1 / 525, 1 / 1940)` within
which the maximum number of near-antipodal pairs `{x, y}` (`⟨x, y⟩ ≤ -1 + ε`) cannot exceed the
exact antipodal half-kissing numbers `36`, `63`, and `120`. -/
@[open_question, search_keys "near-antipodal" "kissing number" "projective spherical code" "24383942"]
def NearAntipodalPairCapsDimensionsSixThroughEight : Prop :=
  (∀ (p : ℕ) (X : Finset (Fin 6 → ℝ)), IsKissingConfiguration 6 X →
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 / 190 →
      ∀ (x y : Fin p → Fin 6 → ℝ),
        (∀ i, x i ∈ X) → (∀ i, y i ∈ X) →
        (∀ i, euclidDot (x i) (y i) ≤ -1 + ε) →
        Function.Injective (fun i : Fin p => ({x i, y i} : Finset (Fin 6 → ℝ))) →
        p ≤ 36) ∧
  (∀ (p : ℕ) (X : Finset (Fin 7 → ℝ)), IsKissingConfiguration 7 X →
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 / 525 →
      ∀ (x y : Fin p → Fin 7 → ℝ),
        (∀ i, x i ∈ X) → (∀ i, y i ∈ X) →
        (∀ i, euclidDot (x i) (y i) ≤ -1 + ε) →
        Function.Injective (fun i : Fin p => ({x i, y i} : Finset (Fin 7 → ℝ))) →
        p ≤ 63) ∧
  (∀ (p : ℕ) (X : Finset (Fin 8 → ℝ)), IsKissingConfiguration 8 X →
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 / 1940 →
      ∀ (x y : Fin p → Fin 8 → ℝ),
        (∀ i, x i ∈ X) → (∀ i, y i ∈ X) →
        (∀ i, euclidDot (x i) (y i) ≤ -1 + ε) →
        Function.Injective (fun i : Fin p => ({x i, y i} : Finset (Fin 8 → ℝ))) →
        p ≤ 120)

theorem nearAntipodalPairCapsDimensionsSixThroughEight_proved :
    NearAntipodalPairCapsDimensionsSixThroughEight :=
  ⟨fun _ _ hX _ hε0 hε1 x y hx hy hnear hdist =>
    near_antipodal_pairs_dim6_le_36 hX hε0 hε1 x y hx hy hnear hdist,
   fun _ _ hX _ hε0 hε1 x y hx hy hnear hdist =>
    near_antipodal_pairs_dim7_le_63 hX hε0 hε1 x y hx hy hnear hdist,
   fun _ _ hX _ hε0 hε1 x y hx hy hnear hdist =>
    near_antipodal_pairs_dim8_le_120 hX hε0 hε1 x y hx hy hnear hdist⟩

/-- **Above-`E₆` antipodal pair caps in dimension six (`73 ≤ |X| ≤ 76`)**:
Every kissing configuration `X ⊂ S⁵ ⊂ ℝ⁶` above the `72`-point `E₆` record satisfies
`|antipodalPart X| ≤ 56, 48, 42, 38` (`≤ 28, 24, 21, 19` antipodal pairs) for
`|X| ≥ 73, 74, 75, 76`, respectively. -/
@[open_question, search_keys "kissing number" "dimension six" "antipodal pairs" "24093811"]
def DimensionSixAboveRecordAntipodalPairCaps : Prop :=
  (∀ X : Finset (Fin 6 → ℝ), IsKissingConfiguration 6 X →
    73 ≤ X.card → (antipodalPart X).card ≤ 56) ∧
  (∀ X : Finset (Fin 6 → ℝ), IsKissingConfiguration 6 X →
    74 ≤ X.card → (antipodalPart X).card ≤ 48) ∧
  (∀ X : Finset (Fin 6 → ℝ), IsKissingConfiguration 6 X →
    75 ≤ X.card → (antipodalPart X).card ≤ 42) ∧
  (∀ X : Finset (Fin 6 → ℝ), IsKissingConfiguration 6 X →
    76 ≤ X.card → (antipodalPart X).card ≤ 38)

theorem dimensionSixAboveRecordAntipodalPairCaps_proved :
    DimensionSixAboveRecordAntipodalPairCaps :=
  ⟨fun _ hX hc => kissing_dim6_card_73_antipodalPart_le_56 hX hc,
   fun _ hX hc => kissing_dim6_card_74_antipodalPart_le_48 hX hc,
   fun _ hX hc => kissing_dim6_card_75_antipodalPart_le_42 hX hc,
   fun _ hX hc => kissing_dim6_card_76_antipodalPart_le_38 hX hc⟩

/-- **Above-`E₇` antipodal pair caps in dimension seven (`127 ≤ |X| ≤ 132`)**:
Every kissing configuration `X ⊂ S⁶ ⊂ ℝ⁷` above the `126`-point `E₇` record satisfies
`|antipodalPart X| ≤ 110, 102, 96, 92, 88, 84` (`≤ 55, 51, 48, 46, 44, 42` antipodal pairs) for
`|X| ≥ 127, 128, 129, 130, 131, 132`, respectively. -/
@[open_question, search_keys "kissing number" "dimension seven" "antipodal pairs" "24093811"]
def DimensionSevenAboveRecordAntipodalPairCaps : Prop :=
  (∀ X : Finset (Fin 7 → ℝ), IsKissingConfiguration 7 X →
    127 ≤ X.card → (antipodalPart X).card ≤ 110) ∧
  (∀ X : Finset (Fin 7 → ℝ), IsKissingConfiguration 7 X →
    128 ≤ X.card → (antipodalPart X).card ≤ 102) ∧
  (∀ X : Finset (Fin 7 → ℝ), IsKissingConfiguration 7 X →
    129 ≤ X.card → (antipodalPart X).card ≤ 96) ∧
  (∀ X : Finset (Fin 7 → ℝ), IsKissingConfiguration 7 X →
    130 ≤ X.card → (antipodalPart X).card ≤ 92) ∧
  (∀ X : Finset (Fin 7 → ℝ), IsKissingConfiguration 7 X →
    131 ≤ X.card → (antipodalPart X).card ≤ 88) ∧
  (∀ X : Finset (Fin 7 → ℝ), IsKissingConfiguration 7 X →
    132 ≤ X.card → (antipodalPart X).card ≤ 84)

theorem dimensionSevenAboveRecordAntipodalPairCaps_proved :
    DimensionSevenAboveRecordAntipodalPairCaps :=
  ⟨fun _ hX hc => kissing_dim7_card_127_antipodalPart_le_110 hX hc,
   fun _ hX hc => kissing_dim7_card_128_antipodalPart_le_102 hX hc,
   fun _ hX hc => kissing_dim7_card_129_antipodalPart_le_96 hX hc,
   fun _ hX hc => kissing_dim7_card_130_antipodalPart_le_92 hX hc,
   fun _ hX hc => kissing_dim7_card_131_antipodalPart_le_88 hX hc,
   fun _ hX hc => kissing_dim7_card_132_antipodalPart_le_84 hX hc⟩

/-! ## Open next questions in the vein -/

/-- **Orthogonal uniqueness of `D₅` among `40`-point antipodal kissing configurations in `ℝ⁵`
(`K5-ANTI40-ROOT`)**:
Is every `40`-point centrally symmetric kissing configuration in `ℝ⁵` isometric to `d5KissingConfig`
via an inner-product-preserving transformation of `ℝ⁵` (the structural hypothesis `K5-ANTI40-ROOT`
underlying conditional pair-cap reductions in Nyam-Osor `doi:10.5281/zenodo.24668793` and
`doi:10.5281/zenodo.24814540`)? -/
@[open_question, search_keys "K5-ANTI40-ROOT" "uniqueness" "antipodal 40-point" "24668793" "24814540"]
def AntipodalFortyPointKissingDimensionFiveIsIsometricToD5 : Prop :=
  ∀ P : Finset (Fin 5 → ℝ), IsKissingConfiguration 5 P → IsAntipodal P → P.card = 40 →
    ∃ T : (Fin 5 → ℝ) → (Fin 5 → ℝ),
      (∀ u v : Fin 5 → ℝ, euclidDot (T u) (T v) = euclidDot u v) ∧
      (∀ x : Fin 5 → ℝ, x ∈ P ↔ ∃ y ∈ d5KissingConfig, T y = x)

/-- **Five-dimensional kissing number upper bound `τ_5 ≤ 42`**:
Does every kissing configuration in `ℝ⁵` have cardinality at most `42`, improving Tomar's
November 2026 level-2 Lasserre bound `τ_5 ≤ 43` (`doi:10.5281/zenodo.24093811`)? -/
@[open_question, search_keys "kissing number" "dimension five" "42" "24093811"]
def KissingNumberDimensionFiveAtMostFortyTwo : Prop :=
  ∀ X : Finset (Fin 5 → ℝ), IsKissingConfiguration 5 X → X.card ≤ 42

/-- **Exact five-dimensional kissing number conjecture `τ_5 = 40`**:
Does every kissing configuration in `ℝ⁵` have cardinality at most `40` (matching `D₅`)? -/
@[open_question, search_keys "kissing number" "dimension five" "40" "D5"]
def KissingNumberDimensionFiveIsForty : Prop :=
  ∀ X : Finset (Fin 5 → ℝ), IsKissingConfiguration 5 X → X.card ≤ 40

/-- **Antipodal-freeness of hypothetical `43`-point kissing configurations in `ℝ⁵`**:
Must every kissing configuration `X ⊂ S⁴ ⊂ ℝ⁵` with `|X| ≥ 43` be completely free of antipodal
pairs (`antipodalPart X = ∅`, sharpening Nyam-Osor's 3-point bound `k ≤ 5` to `k = 0`)? -/
@[open_question, search_keys "kissing configuration" "dimension five" "43 points" "antipodal pairs" "24383942"]
def DimensionFiveFortyThreePointAntipodalFree : Prop :=
  ∀ X : Finset (Fin 5 → ℝ), IsKissingConfiguration 5 X →
    43 ≤ X.card → antipodalPart X = ∅

/-- **Six-dimensional kissing number upper bound `τ_6 ≤ 75`**:
Does every kissing configuration in `ℝ⁶` have cardinality at most `75`, improving Tomar's
November 2026 bound `τ_6 ≤ 76` (`doi:10.5281/zenodo.24093811`)? -/
@[open_question, search_keys "kissing number" "dimension six" "75" "24093811"]
def KissingNumberDimensionSixAtMostSeventyFive : Prop :=
  ∀ X : Finset (Fin 6 → ℝ), IsKissingConfiguration 6 X → X.card ≤ 75

/-- **Seven-dimensional kissing number upper bound `τ_7 ≤ 131`**:
Does every kissing configuration in `ℝ⁷` have cardinality at most `131`, improving Tomar's
November 2026 bound `τ_7 ≤ 132` (`doi:10.5281/zenodo.24093811`)? -/
@[open_question, search_keys "kissing number" "dimension seven" "131" "24093811"]
def KissingNumberDimensionSevenAtMostOneThirtyOne : Prop :=
  ∀ X : Finset (Fin 7 → ℝ), IsKissingConfiguration 7 X → X.card ≤ 131

end TruthMines.KissingNumberObstructions
