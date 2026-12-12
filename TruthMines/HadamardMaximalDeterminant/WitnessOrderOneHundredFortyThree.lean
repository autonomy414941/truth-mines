import TruthMines.HadamardMaximalDeterminant.CosineInterval

/-!
# Certified Supporting Bordered-Bicirculant Lower Bound at Order `143`

Constructs an explicit bordered bicirculant sign matrix `X(a, b)` of order `143 = 1 + 71 + 71`
(exact integer `|det X(a, b)| = 4495403573174295236907239002357492442163716653266374690827386560693012235731707347032266803291573070843771371671638457088108969035056390230403950621753344`) and certifies in the pure Lean 4 kernel via
fixed-point Wiener–Khinchin cosine-interval evaluation (`checkBicirculantLowerBound`) that
`|det X(a, b)| ≥ certifiedBoundOneHundredFortyThree` (`> 0.517802 · Ehlich(143)`).

Note on prior art at order `143`: Browne, Egan, Hegarty, and Ó Catháin (`arXiv:2104.06756`,
immediately after Proposition 28) allow any skew-Hadamard matrix of order `q + 1`; for `q = 35`,
Goethals and Seidel (1970) constructed a skew-Hadamard matrix of order `36`, yielding
`|det| = 4 · 140 ^ 54 · 156 ^ 17 ≈ 0.687840 · Ehlich(143)`. Order `143` is therefore retained as
supporting bordered-bicirculant infrastructure rather than a world-record claim.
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

/-- Certified bordered-bicirculant lower bound `D_cert` on `max |det M|` over `143 × 143` `{±1}` matrices. -/
def certifiedBoundOneHundredFortyThree : ℕ :=
  4495402713619782291128006099088681187471977987059549478954030714753053807738187368893113677195865487185303520469634480846306960963735399951479873432208366

/-- Certified bordered-bicirculant lower bound at order `143`: there exists a `143 × 143` sign
matrix `M` with `|det M| ≥ certifiedBoundOneHundredFortyThree`. -/
theorem hadamardMaxDetLowerBound_oneHundredFortyThree :
    HadamardMaxDetLowerBound 143 certifiedBoundOneHundredFortyThree :=
  hadamardMaxDetLowerBound_of_check (h := 35)
    (aBools := aBoolsOneHundredFortyThree) (bBools := bBoolsOneHundredFortyThree) (targetD := certifiedBoundOneHundredFortyThree) rfl

/-- Exact integer certification that `certifiedBoundOneHundredFortyThree > (517802 / 1000000) · Ehlich(143)`. -/
theorem ehlichRatioLowerBound_oneHundredFortyThree :
    517802 ^ 2 * ehlichSquaredNumerator 143 <
      1000000 ^ 2 * ehlichSquaredDenominator * certifiedBoundOneHundredFortyThree ^ 2 :=
  ehlichRatio_of_check rfl rfl

/-- Exact integer certification that `certifiedBoundOneHundredFortyThree` strictly exceeds both the `(144)`-Hadamard
minor bound `144 ^ 71` and the `(140)`-Hadamard three-row augmentation envelope
`(4 / √27) · 140 ^ (143 / 2)`. -/
theorem strictlyBeatsPriorGeneralBounds_oneHundredFortyThree :
    144 ^ 71 < certifiedBoundOneHundredFortyThree ∧
      16 * 140 ^ 143 < 27 * certifiedBoundOneHundredFortyThree ^ 2 :=
  beatsPriorGeneralBounds_of_check rfl rfl

end TruthMines.HadamardMaximalDeterminant
