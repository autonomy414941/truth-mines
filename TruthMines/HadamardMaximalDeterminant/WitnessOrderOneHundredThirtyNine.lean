import TruthMines.HadamardMaximalDeterminant.CosineInterval

/-!
# Certified Hadamard Maximal Determinant Lower Bound at Order `139`

Constructs an explicit bordered bicirculant sign matrix `X(a, b)` of order `139 = 1 + 69 + 69`
(exact integer `|det X(a, b)| = 32901314063925193529139371203866617015748886190890266753275177539481954077132735120799519267814003952764271250611387354768276112542661162653292953600`) and certifies in the pure Lean 4 kernel via
fixed-point Wiener–Khinchin cosine-interval evaluation (`checkBicirculantLowerBound`) that
`|det X(a, b)| ≥ recordBoundOneHundredThirtyNine`, exceeding `0.556077 · Ehlich(139)` and strictly
surpassing both the `(140)`-Hadamard minor bound `140 ^ 69` and the
Brent–Osborn–Smith `(136)`-Hadamard augmentation envelope `(4 / √27) · 136 ^ (139 / 2)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.HadamardMaximalDeterminant

/-- First circulant generator `a` of length `69` (`+---++-+-+----+++--+-++-++----+-++---++--++++++--+++-+-+++-+---+-+--+`). -/
def aBoolsOneHundredThirtyNine : List Bool := [
  true, false, false, false, true, true, false, true, false, true,
  false, false, false, false, true, true, true, false, false, true,
  false, true, true, false, true, true, false, false, false, false,
  true, false, true, true, false, false, false, true, true, false,
  false, true, true, true, true, true, true, false, false, true,
  true, true, false, true, false, true, true, true, false, true,
  false, false, false, true, false, true, false, false, true
]

/-- Second circulant generator `b` of length `69` (`-+++++-----+----++++++++-+++-+-++-++-++--++--++-+++++---+-++-+-+----+`). -/
def bBoolsOneHundredThirtyNine : List Bool := [
  false, true, true, true, true, true, false, false, false, false,
  false, true, false, false, false, false, true, true, true, true,
  true, true, true, true, false, true, true, true, false, true,
  false, true, true, false, true, true, false, true, true, false,
  false, true, true, false, false, true, true, false, true, true,
  true, true, true, false, false, false, true, false, true, true,
  false, true, false, true, false, false, false, false, true
]

/-- Certified lower bound `D_cert` on `max |det M|` over `139 × 139` `{±1}` matrices. -/
def recordBoundOneHundredThirtyNine : ℕ :=
  32901308240239383575457683401924813501656089271391518818947298688096601343740221223240303231705463244281449638825631478734582924181190475560173314774

/-- **World-Record Lower Bound at Order `139`**: there exists a `139 × 139` sign matrix `M`
with `|det M| ≥ recordBoundOneHundredThirtyNine`. -/
theorem hadamardMaxDetLowerBound_oneHundredThirtyNine :
    HadamardMaxDetLowerBound 139 recordBoundOneHundredThirtyNine :=
  hadamardMaxDetLowerBound_of_check (h := 34)
    (aBools := aBoolsOneHundredThirtyNine) (bBools := bBoolsOneHundredThirtyNine) (targetD := recordBoundOneHundredThirtyNine) rfl

/-- Exact integer certification that `recordBoundOneHundredThirtyNine > (556077 / 1000000) · Ehlich(139)`. -/
theorem ehlichRatioLowerBound_oneHundredThirtyNine :
    556077 ^ 2 * ehlichSquaredNumerator 139 <
      1000000 ^ 2 * ehlichSquaredDenominator * recordBoundOneHundredThirtyNine ^ 2 :=
  ehlichRatio_of_check rfl rfl

/-- Exact integer certification that `recordBoundOneHundredThirtyNine` strictly exceeds both the `(140)`-Hadamard
minor bound `140 ^ 69` and the `(136)`-Hadamard three-row augmentation envelope
`(4 / √27) · 136 ^ (139 / 2)`. -/
theorem strictlyBeatsPriorGeneralBounds_oneHundredThirtyNine :
    140 ^ 69 < recordBoundOneHundredThirtyNine ∧
      16 * 136 ^ 139 < 27 * recordBoundOneHundredThirtyNine ^ 2 :=
  beatsPriorGeneralBounds_of_check rfl rfl

end TruthMines.HadamardMaximalDeterminant
