import TruthMines.HadamardMaximalDeterminant.CosineInterval

/-!
# Certified Hadamard Maximal Determinant Lower Bound at Order `123`

Constructs an explicit bordered bicirculant sign matrix `X(a, b)` of order `123 = 1 + 61 + 61`
(exact integer `|det X(a, b)| = 159830290680742858249411492733700292696965189100012894821923987898152563447509514746899049124151205710075674341037629106322145280`) and certifies in the pure Lean 4 kernel via
fixed-point Wiener–Khinchin cosine-interval evaluation (`checkBicirculantLowerBound`) that
`|det X(a, b)| ≥ recordBoundOneHundredTwentyThree`, exceeding `0.691432 · Ehlich(123)` and strictly
surpassing both the `(124)`-Hadamard minor bound `124 ^ 61` and the
Brent–Osborn–Smith `(120)`-Hadamard augmentation envelope `(4 / √27) · 120 ^ (123 / 2)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.HadamardMaximalDeterminant

/-- First circulant generator `a` of length `61` (`++--+-+--+-+-+--++-----+--++-+++---+-+--+++---+-+++++-+-+-++-`). -/
def aBoolsOneHundredTwentyThree : List Bool := [
  true, true, false, false, true, false, true, false, false, true,
  false, true, false, true, false, false, true, true, false, false,
  false, false, false, true, false, false, true, true, false, true,
  true, true, false, false, false, true, false, true, false, false,
  true, true, true, false, false, false, true, false, true, true,
  true, true, true, false, true, false, true, false, true, true,
  false
]

/-- Second circulant generator `b` of length `61` (`++--++---+++++-++++-+++-+++--+-++-----++++-++-++++------+-++-`). -/
def bBoolsOneHundredTwentyThree : List Bool := [
  true, true, false, false, true, true, false, false, false, true,
  true, true, true, true, false, true, true, true, true, false,
  true, true, true, false, true, true, true, false, false, true,
  false, true, true, false, false, false, false, false, true, true,
  true, true, false, true, true, false, true, true, true, true,
  false, false, false, false, false, false, true, false, true, true,
  false
]

/-- Certified lower bound `D_cert` on `max |det M|` over `123 × 123` `{±1}` matrices. -/
def recordBoundOneHundredTwentyThree : ℕ :=
  159830268681552785199187590526514891589555966845007076910935114517676409639271014040581042994272550086362485172860975891370929669

/-- **Certified Ehlich-Admissible Bicirculant Lower Bound at Order `123`**: there exists a `123 × 123` sign matrix `M`
with `|det M| ≥ recordBoundOneHundredTwentyThree`. -/
theorem hadamardMaxDetLowerBound_oneHundredTwentyThree :
    HadamardMaxDetLowerBound 123 recordBoundOneHundredTwentyThree :=
  hadamardMaxDetLowerBound_of_check (h := 30)
    (aBools := aBoolsOneHundredTwentyThree) (bBools := bBoolsOneHundredTwentyThree) (targetD := recordBoundOneHundredTwentyThree) rfl

/-- The length-`61` sign pair `(a, b)` for order `123` is strictly Ehlich-admissible
(`pafSum a b s ∈ {-2, 2}` for every nonzero lag `s : Fin 61`). -/
theorem ehlichAdmissible_oneHundredTwentyThree :
    EhlichAdmissible
      (signVecOfBools 61 aBoolsOneHundredTwentyThree)
      (signVecOfBools 61 bBoolsOneHundredTwentyThree) :=
  ehlichAdmissible_of_check (m := 61) rfl

/-- Exact integer certification that `recordBoundOneHundredTwentyThree > (691432 / 1000000) · Ehlich(123)`. -/
theorem ehlichRatioLowerBound_oneHundredTwentyThree :
    691432 ^ 2 * ehlichSquaredNumerator 123 <
      1000000 ^ 2 * ehlichSquaredDenominator * recordBoundOneHundredTwentyThree ^ 2 :=
  ehlichRatio_of_check rfl rfl

/-- Exact integer certification that `recordBoundOneHundredTwentyThree` strictly exceeds both the `(124)`-Hadamard
minor bound `124 ^ 61` and the `(120)`-Hadamard three-row augmentation envelope
`(4 / √27) · 120 ^ (123 / 2)`. -/
theorem strictlyBeatsPriorGeneralBounds_oneHundredTwentyThree :
    124 ^ 61 < recordBoundOneHundredTwentyThree ∧
      16 * 120 ^ 123 < 27 * recordBoundOneHundredTwentyThree ^ 2 :=
  beatsPriorGeneralBounds_of_check rfl rfl

end TruthMines.HadamardMaximalDeterminant
