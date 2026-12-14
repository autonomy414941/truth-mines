import TruthMines.TripleCoverings13Blocks.Main
import TruthMines.TripleCoverings13Blocks.DensityBound

/-! # Thirteen-block triple-covering density obstruction and `C(2k - c, k, 3) = 14` -/

set_option autoImplicit false

namespace TruthMines.TripleCoverings13Blocks

open Finset

/-- Every three-wise intersecting support family on thirteen labels with per-label load at most
`K > 0` has total weight strictly below `(52 / 27) * K`. -/
def Fractional13BlockObstruction : Prop :=
  ∀ (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ) (K : ℝ),
    IsThreeWiseIntersecting S →
    IsFeasibleWeighting S w K →
    0 < K →
    ∑ s ∈ S, w s < (52 : ℝ) / 27 * K

theorem fractional13BlockObstruction_proved :
    Fractional13BlockObstruction :=
  fun _ _ _ h3 hfeas hK => fractional_13_block_obstruction h3 hfeas hK

/-- For all integers `c ≥ 2` and `k` with `27 * c ≤ 2 * k`, the triple-covering number
`C(2k - c, k, 3)` (`coveringNumber3 (2 * k - c) k`) equals `14`. -/
def CoveringNumber3_2kMinusC_eq_14 : Prop :=
  ∀ c k : ℕ, 2 ≤ c → 27 * c ≤ 2 * k → coveringNumber3 (2 * k - c) k = 14

theorem coveringNumber3_2kMinusC_eq_14_proved :
    CoveringNumber3_2kMinusC_eq_14 :=
  fun _ _ hc hck => coveringNumber3_two_mul_sub_eq_14 hc hck

/-- The triple-covering number `C(79, 41, 3)` (`coveringNumber3 79 41`) equals `14`. -/
def CoveringNumber3_79_41 : Prop :=
  coveringNumber3 79 41 = 14

theorem coveringNumber3_79_41_proved :
    CoveringNumber3_79_41 :=
  coveringNumber3_79_41

/-- The triple-covering number for 77 points and blocks of size 40. -/
def CoveringNumber3_77_40 : Prop :=
  coveringNumber3 77 40 = 14

theorem coveringNumber3_77_40_proved :
    CoveringNumber3_77_40 :=
  coveringNumber3_77_40

/-- Open sharp-endpoint question: does every three-wise intersecting support family on `Fin 13`
with per-label load at most `K > 0` have total weight at most `(17 / 9) * K` (matching the
17-point, 13-block covering of block size 9)? The upper bound from
`fractional_density_le` is `25/13`. -/
def Fractional13BlockSupremum17Over9 : Prop :=
  ∀ (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ) (K : ℝ),
    IsThreeWiseIntersecting S →
    IsFeasibleWeighting S w K →
    0 < K →
    ∑ s ∈ S, w s ≤ (17 : ℝ) / 9 * K

end TruthMines.TripleCoverings13Blocks
