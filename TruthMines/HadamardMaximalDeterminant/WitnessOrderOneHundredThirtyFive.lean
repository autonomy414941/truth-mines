import TruthMines.HadamardMaximalDeterminant.CosineInterval

/-!
# Certified Hadamard Maximal Determinant Lower Bound at Order `135`

Constructs an explicit bordered bicirculant sign matrix `X(a, b)` of order `135 = 1 + 67 + 67`
(exact integer `|det X(a, b)| = 224819567025358875135812882416801751371425343750791278718613053907888786564989540161253905934181159911588087752205811482758365356478402089975808`) and certifies in the pure Lean 4 kernel via
fixed-point Wiener–Khinchin cosine-interval evaluation (`checkBicirculantLowerBound`) that
`|det X(a, b)| ≥ recordBoundOneHundredThirtyFive`, exceeding `0.526327 · Ehlich(135)` and strictly
surpassing both the `(136)`-Hadamard minor bound `136 ^ 67` and the
Brent–Osborn–Smith `(132)`-Hadamard augmentation envelope `(4 / √27) · 132 ^ (135 / 2)`.
Also certifies the constant-`(-2)` length-`67` quadratic-character pair `a = b = χ_67` (with `+1`
at zero) witnessing `EhlichAdmissible` at length `67`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.HadamardMaximalDeterminant

/-- First circulant generator `a` of length `67` (`-++-++-+++++---++-+-+----++-+-+++-++++-----+++-++--+--+-+--+--++---`). -/
def aBoolsOneHundredThirtyFive : List Bool := [
  false, true, true, false, true, true, false, true, true, true,
  true, true, false, false, false, true, true, false, true, false,
  true, false, false, false, false, true, true, false, true, false,
  true, true, true, false, true, true, true, true, false, false,
  false, false, false, true, true, true, false, true, true, false,
  false, true, false, false, true, false, true, false, false, true,
  false, false, true, true, false, false, false
]

/-- Second circulant generator `b` of length `67` (`++++---+--+---+-+++-+-+++--+----++-+-+--++--++++-+-+++++++++--++-+-`). -/
def bBoolsOneHundredThirtyFive : List Bool := [
  true, true, true, true, false, false, false, true, false, false,
  true, false, false, false, true, false, true, true, true, false,
  true, false, true, true, true, false, false, true, false, false,
  false, false, true, true, false, true, false, true, false, false,
  true, true, false, false, true, true, true, true, false, true,
  false, true, true, true, true, true, true, true, true, true,
  false, false, true, true, false, true, false
]

/-- Quadratic-character sequence modulo `67` with `+1` (`true`) at `0`, satisfying
`paf a s = -1` and hence `pafSum a a s = -2` for every nonzero lag `s : Fin 67`. -/
def paleyBoolsSixtySeven : List Bool := [
  true, true, false, false, true, false, true, false, false, true,
  true, false, false, false, true, true, true, true, false, true,
  false, true, true, true, true, true, true, false, false, true,
  false, false, false, true, false, true, true, true, false, true,
  true, false, false, false, false, false, false, true, false, true,
  false, false, false, false, true, true, true, false, false, true,
  true, false, true, false, true, true, false
]

/-- The quadratic-character pair `(χ_67, χ_67)` of length `67` is `EhlichAdmissible`
(`pafSum a a s = -2` at all `66` nonzero lags). -/
theorem ehlichAdmissible_paleySixtySeven :
    EhlichAdmissible
      (signVecOfBools 67 paleyBoolsSixtySeven)
      (signVecOfBools 67 paleyBoolsSixtySeven) :=
  ehlichAdmissible_of_check (m := 67) rfl

/-- Certified lower bound `D_cert` on `max |det M|` over `135 × 135` `{±1}` matrices. -/
def recordBoundOneHundredThirtyFive : ℕ :=
  224819526022615464602029204651531747837205569136143937814290324760941999669368046985992564711316441733316982560946816918002620214642673302786342

/-- **World-Record Lower Bound at Order `135`**: there exists a `135 × 135` sign matrix `M`
with `|det M| ≥ recordBoundOneHundredThirtyFive`. -/
theorem hadamardMaxDetLowerBound_oneHundredThirtyFive :
    HadamardMaxDetLowerBound 135 recordBoundOneHundredThirtyFive :=
  hadamardMaxDetLowerBound_of_check (h := 33)
    (aBools := aBoolsOneHundredThirtyFive) (bBools := bBoolsOneHundredThirtyFive) (targetD := recordBoundOneHundredThirtyFive) rfl

/-- Exact integer certification that `recordBoundOneHundredThirtyFive > (526327 / 1000000) · Ehlich(135)`. -/
theorem ehlichRatioLowerBound_oneHundredThirtyFive :
    526327 ^ 2 * ehlichSquaredNumerator 135 <
      1000000 ^ 2 * ehlichSquaredDenominator * recordBoundOneHundredThirtyFive ^ 2 :=
  ehlichRatio_of_check rfl rfl

/-- Exact integer certification that `recordBoundOneHundredThirtyFive` strictly exceeds both the `(136)`-Hadamard
minor bound `136 ^ 67` and the `(132)`-Hadamard three-row augmentation envelope
`(4 / √27) · 132 ^ (135 / 2)`. -/
theorem strictlyBeatsPriorGeneralBounds_oneHundredThirtyFive :
    136 ^ 67 < recordBoundOneHundredThirtyFive ∧
      16 * 132 ^ 135 < 27 * recordBoundOneHundredThirtyFive ^ 2 :=
  beatsPriorGeneralBounds_of_check rfl rfl

end TruthMines.HadamardMaximalDeterminant
