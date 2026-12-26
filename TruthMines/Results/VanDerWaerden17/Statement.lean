module

public import TruthMines.Core.Combinatorics.VanDerWaerden.Palette

/-!
# Four lower bounds for van der Waerden numbers of length 17

Here `W(r,k)` uses colours first. The strict lower bounds on `W(r,17)`
are lengths of explicit avoiding colourings.

| r | Kim, Tables 1–3 | This construction |
|---|------------------:|------------------:|
| 3 | 322418152373 | 773497340367 |
| 4 | 419466016237273 | 1006320039817467 |
| 5 | 25587426990473653 | 61385522428865487 |
| 6 | 2914869346832810077 | 16776361383796992357 |

The middle column expands the products in Seonbin Kim,
[arXiv:2610.32000v1](https://arxiv.org/abs/2610.32000v1), §5. We retain
the binary base length 46397777 and the factors 1301 and 61. The new
ingredient is a three-label block of length 16671 in place of 6949.
It enters twice for six colours.
-/

@[expose] public section

namespace TruthMines.Results.VanDerWaerden17

open TruthMines.Core.Combinatorics.VanDerWaerden

/-- The factor 16671 applies at any palette size, using groups of size ⌈r/3⌉. -/
def Claim.cubic_inflation : Prop :=
  ∀ {r n : Nat}, 0 < r → Avoids (2 * r / 3) n → Avoids r (16671 * n)

/-- The resulting recurrence for the least forcing length. -/
def Claim.cubic_recurrence : Prop :=
  ∀ (r : Nat), 2 ≤ r → 16671 * (W (2 * r / 3) - 1) < W r

def Claim.three_colours : Prop := 773497340367 < W 3

def Claim.four_colours : Prop := 1006320039817467 < W 4

def Claim.five_colours : Prop := 61385522428865487 < W 5

def Claim.six_colours : Prop := 16776361383796992357 < W 6

end TruthMines.Results.VanDerWaerden17
