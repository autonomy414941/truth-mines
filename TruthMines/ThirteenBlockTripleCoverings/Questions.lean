import TruthMines.Frontier
import TruthMines.ThirteenBlockTripleCoverings.Main
import TruthMines.ThirteenBlockTripleCoverings.DensityBound

/-! # Thirteen-block triple-covering density obstruction and `C(2k - c, k, 3) = 14` -/

set_option autoImplicit false

namespace TruthMines.ThirteenBlockTripleCoverings

open Finset

/-- Every three-wise intersecting support family on thirteen labels with per-label load at most
`K > 0` has total weight strictly below `(52 / 27) * K`. -/
@[open_question, search_keys "covering design" "C(v,k,3)" "thirteen blocks" "three-wise intersecting"]
def ThirteenBlockFractionalObstruction : Prop :=
  ∀ (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ) (K : ℝ),
    IsThreeWiseIntersecting S →
    IsFeasibleWeighting S w K →
    0 < K →
    ∑ s ∈ S, w s < (52 : ℝ) / 27 * K

theorem thirteenBlockFractionalObstruction_proved :
    ThirteenBlockFractionalObstruction :=
  fun _ _ _ h3 hfeas hK => fractional_thirteen_block_obstruction h3 hfeas hK

/-- For all integers `c ≥ 2` and `k` with `27 * c ≤ 2 * k`, the triple-covering number
`C(2k - c, k, 3)` (`coveringNumber3 (2 * k - c) k`) equals `14`. -/
@[open_question, search_keys "covering design" "C(2k-c,k,3)" "fourteen blocks" "Dan Gardiner"]
def CoveringNumber3TwoKMinusCFourteen : Prop :=
  ∀ c k : ℕ, 2 ≤ c → 27 * c ≤ 2 * k → coveringNumber3 (2 * k - c) k = 14

theorem coveringNumber3TwoKMinusCFourteen_proved :
    CoveringNumber3TwoKMinusCFourteen :=
  fun _ _ hc hck => coveringNumber3_two_mul_sub_eq_fourteen hc hck

/-- The triple-covering number `C(79, 41, 3)` (`coveringNumber3 79 41`) equals `14`. -/
@[open_question, search_keys "C(79,41,3)" "covering design" "La Jolla Covering Repository" "Dan Gordon"]
def CoveringNumber3SeventyNineFortyOne : Prop :=
  coveringNumber3 79 41 = 14

theorem coveringNumber3SeventyNineFortyOne_proved :
    CoveringNumber3SeventyNineFortyOne :=
  coveringNumber3_seventy_nine_forty_one

/-- The triple-covering number for 77 points and blocks of size 40. -/
@[open_question, search_keys "C(77,40,3)" "covering design" "Rob Gardiner" "C(2k-3,k,3)"]
def CoveringNumber3SeventySevenForty : Prop :=
  coveringNumber3 77 40 = 14

theorem coveringNumber3SeventySevenForty_proved :
    CoveringNumber3SeventySevenForty :=
  coveringNumber3_seventy_seven_forty

/-- Open sharp-endpoint question: does every three-wise intersecting support family on `Fin 13`
with per-label load at most `K > 0` have total weight at most `(17 / 9) * K` (matching the
17-point, 13-block covering of block size 9)? The upper bound from
`fractional_density_le` is `25/13`. -/
@[open_question, search_keys "three-wise intersecting" "thirteen blocks" "C(17,9,3)" "17/9"]
def ThirteenBlockFractionalSupremumSeventeenNinths : Prop :=
  ∀ (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ) (K : ℝ),
    IsThreeWiseIntersecting S →
    IsFeasibleWeighting S w K →
    0 < K →
    ∑ s ∈ S, w s ≤ (17 : ℝ) / 9 * K

end TruthMines.ThirteenBlockTripleCoverings
