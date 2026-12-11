import TruthMines.HadamardMaximalDeterminant.CosineInterval

/-!
# Certified Hadamard Maximal Determinant Lower Bound at Order `143`

Constructs an explicit bordered bicirculant sign matrix `X(a, b)` of order `143 = 1 + 71 + 71`
(exact integer `|det X(a, b)| = 4495403573174295236907239002357492442163716653266374690827386560693012235731707347032266803291573070843771371671638457088108969035056390230403950621753344`) and certifies in the pure Lean 4 kernel via
fixed-point Wiener–Khinchin cosine-interval evaluation (`checkBicirculantLowerBound`) that
`|det X(a, b)| ≥ recordBoundOneHundredFortyThree`, exceeding `0.517802 · Ehlich(143)` and strictly
surpassing both the `(144)`-Hadamard minor bound `144 ^ 71` and the
Brent–Osborn–Smith `(140)`-Hadamard augmentation envelope `(4 / √27) · 140 ^ (143 / 2)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.HadamardMaximalDeterminant

/-- First circulant generator `a` of length `71` (`-++++---+---++--+-++-++++-+-+-+-+-----+--+++-++----+--++-++-+++---++++-`). -/
def aBoolsOneHundredFortyThree : List Bool := [
  false, true, true, true, true, false, false, false, true, false,
  false, false, true, true, false, false, true, false, true, true,
  false, true, true, true, true, false, true, false, true, false,
  true, false, true, false, false, false, false, false, true, false,
  false, true, true, true, false, true, true, false, false, false,
  false, true, false, false, true, true, false, true, true, false,
  true, true, true, false, false, false, true, true, true, true,
  false
]

/-- Second circulant generator `b` of length `71` (`-+-++-++++-----+-+--+-+--++-----++++------+---++-+---+--++--+-+--++++++`). -/
def bBoolsOneHundredFortyThree : List Bool := [
  false, true, false, true, true, false, true, true, true, true,
  false, false, false, false, false, true, false, true, false, false,
  true, false, true, false, false, true, true, false, false, false,
  false, false, true, true, true, true, false, false, false, false,
  false, false, true, false, false, false, true, true, false, true,
  false, false, false, true, false, false, true, true, false, false,
  true, false, true, false, false, true, true, true, true, true,
  true
]

/-- Certified lower bound `D_cert` on `max |det M|` over `143 × 143` `{±1}` matrices. -/
def recordBoundOneHundredFortyThree : ℕ :=
  4495402713619782291128006099088681187471977987059549478954030714753053807738187368893113677195865487185303520469634480846306960963735399951479873432208366

/-- **World-Record Lower Bound at Order `143`**: there exists a `143 × 143` sign matrix `M`
with `|det M| ≥ recordBoundOneHundredFortyThree`. -/
theorem hadamardMaxDetLowerBound_oneHundredFortyThree :
    HadamardMaxDetLowerBound 143 recordBoundOneHundredFortyThree :=
  hadamardMaxDetLowerBound_of_check (h := 35)
    (aBools := aBoolsOneHundredFortyThree) (bBools := bBoolsOneHundredFortyThree) (targetD := recordBoundOneHundredFortyThree) rfl

/-- Exact integer certification that `recordBoundOneHundredFortyThree > (517802 / 1000000) · Ehlich(143)`. -/
theorem ehlichRatioLowerBound_oneHundredFortyThree :
    517802 ^ 2 * ehlichSquaredNumerator 143 <
      1000000 ^ 2 * ehlichSquaredDenominator * recordBoundOneHundredFortyThree ^ 2 :=
  ehlichRatio_of_check rfl rfl

/-- Exact integer certification that `recordBoundOneHundredFortyThree` strictly exceeds both the `(144)`-Hadamard
minor bound `144 ^ 71` and the `(140)`-Hadamard three-row augmentation envelope
`(4 / √27) · 140 ^ (143 / 2)`. -/
theorem strictlyBeatsPriorGeneralBounds_oneHundredFortyThree :
    144 ^ 71 < recordBoundOneHundredFortyThree ∧
      16 * 140 ^ 143 < 27 * recordBoundOneHundredFortyThree ^ 2 :=
  beatsPriorGeneralBounds_of_check rfl rfl

end TruthMines.HadamardMaximalDeterminant
