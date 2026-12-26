module

public import TruthMines.Results.HadamardMaximalDeterminant.CosineInterval

/-!
# Certified Hadamard Maximal Determinant Lower Bound at Order `139`

Constructs an explicit bordered bicirculant sign matrix `X(a, b)` of order `139 = 1 + 69 + 69`
(exact integer `|det X(a, b)| = 32901314063925193529139371203866617015748886190890266753275177539481954077132735120799519267814003952764271250611387354768276112542661162653292953600`) and certifies in the pure Lean 4 kernel via
fixed-point Wiener–Khinchin cosine-interval evaluation (`checkBicirculantLowerBound`) that
`|det X(a, b)| ≥ recordBound139`, exceeding `0.556077 · Ehlich(139)` and strictly
surpassing the prior best `2344 · 136 ^ 68 ≈ 0.477008 · Ehlich(139)` obtained from
Đoković and Kotsireas (`arXiv:1408.6116`) `(69, 31, 27, 24)` supplementary difference sets via
Browne–Egan–Hegarty–Ó Catháin (`arXiv:2104.06756`, Proposition 30, `M_2` with `r = -15`), as well
as the `(140)`-Hadamard minor bound `140 ^ 69` and the Brent–Osborn–Smith `(136)`-Hadamard
augmentation envelope `(4 / √27) · 136 ^ (139 / 2)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.HadamardMaximalDeterminant

/-- First circulant generator `a` of length `69` (`+---++-+-+----+++--+-++-++----+-++---++--++++++--+++-+-+++-+---+-+--+`). -/
def aBools139 : List Bool := [
  true, false, false, false, true, true, false, true, false, true,
  false, false, false, false, true, true, true, false, false, true,
  false, true, true, false, true, true, false, false, false, false,
  true, false, true, true, false, false, false, true, true, false,
  false, true, true, true, true, true, true, false, false, true,
  true, true, false, true, false, true, true, true, false, true,
  false, false, false, true, false, true, false, false, true
]

/-- Second circulant generator `b` of length `69` (`-+++++-----+----++++++++-+++-+-++-++-++--++--++-+++++---+-++-+-+----+`). -/
def bBools139 : List Bool := [
  false, true, true, true, true, true, false, false, false, false,
  false, true, false, false, false, false, true, true, true, true,
  true, true, true, true, false, true, true, true, false, true,
  false, true, true, false, true, true, false, true, true, false,
  false, true, true, false, false, true, true, false, true, true,
  true, true, true, false, false, false, true, false, true, true,
  false, true, false, true, false, false, false, false, true
]

/-- **World-Record Lower Bound at Order `139`**: there exists a `139 × 139` sign matrix `M`
with `|det M| ≥ recordBound139`. -/
theorem hadamardMaxDetLowerBound_139 :
    HadamardMaxDetLowerBound 139 recordBound139 :=
  hadamardMaxDetLowerBound_of_check (h := 34)
    (aBools := aBools139) (bBools := bBools139) (targetD := recordBound139) rfl

/-- Exact integer certification that `recordBound139 > (556077 / 1000000) · Ehlich(139)`. -/
theorem ehlichRatioLowerBound_139 :
    556077 ^ 2 * ehlichSquaredNumerator 139 <
      1000000 ^ 2 * ehlichSquaredDenominator * recordBound139 ^ 2 :=
  ehlichRatio_of_check rfl rfl

/-- Exact integer certification that `recordBound139` strictly exceeds the
Đoković–Kotsireas (`arXiv:1408.6116`) `(69, 31, 27, 24)` SDS + Browne–Egan–Hegarty–Ó Catháin
(`arXiv:2104.06756`, Proposition 30, `M_2`, `r = -15`) lower bound `2344 * 136 ^ 68`
(`≈ 0.477008 · Ehlich(139)`). -/
theorem strictlyBeatsDjokovicKotsireasBound_139 :
    2344 * 136 ^ 68 < recordBound139 := by
  have hok : Nat.ble (Nat.add (Nat.mul 2344 (fastPowNat 8 136 68)) 1)
      recordBound139 = true := rfl
  rw [Nat.ble_eq] at hok
  change 2344 * fastPowNat 8 136 68 + 1 ≤ recordBound139 at hok
  rw [fastPowNat_eq_pow 8 136 68 (by norm_num)] at hok
  exact hok

/-- Exact integer certification that `recordBound139` strictly exceeds both the `(140)`-Hadamard
minor bound `140 ^ 69` and the `(136)`-Hadamard three-row augmentation envelope
`(4 / √27) · 136 ^ (139 / 2)`. -/
theorem strictlyBeatsPriorGeneralBounds_139 :
    140 ^ 69 < recordBound139 ∧
      16 * 136 ^ 139 < 27 * recordBound139 ^ 2 :=
  beatsPriorGeneralBounds_of_check rfl rfl

end TruthMines.Results.HadamardMaximalDeterminant
