module

public import TruthMines.VanDerWaerdenFiveColours.Blocks
public import TruthMines.VanDerWaerdenFiveColours.Bases
public import TruthMines.VanDerWaerdenSeventeen

/-!
# Five-colour van der Waerden lower bounds at lengths 14 through 17

`W r k` is the least positive interval length forcing a monochromatic
`k`-term arithmetic progression with positive step in every `r`-colouring.
The entries in the last three columns are **strict** lower bounds for `W 5 k`.

| k | Four-colour length | New period | Kim, §5 | Previous here | Here |
|---|-------------------:|-----------:|--------:|--------------:|-----:|
| 14 | 1821674584650 | 43 | 48771558421350 | — | 78332007139950 |
| 15 | 8199418382363 | 65 | 350569892496577 | — | 532962194853595 |
| 16 | 147996201625814 | 79 | 9027768299174654 | 10507730315432794 | 11691699928439306 |
| 17 | 1006320039817467 | 139 | 25587426990473653 | 121764724817913507 | 139878485534627913 |

The comparison numbers expand the products in Seonbin Kim,
[arXiv:2610.32000v1](https://arxiv.org/abs/2610.32000v1), §5, Tables 1–3.
For lengths 14 and 15 we go from three colours to five via two successive
blocks, of periods 229 and 43 or 65. Kim goes directly from three to five
with arc palettes of periods 6131 and 9791. For 16 and 17 we replace the
quintic character of period 61 and improve on the earlier periods 71 and 121
from this module (and on `VanDerWaerdenSeventeen.five_colours`, `61385522428865487`,
at length 17). At 17 the four-colour input is the stronger one from
`VanDerWaerdenSeventeen.four_colours`.

Each block labels the residues modulo its period so that every `k`-term
progression of nonzero step sees all five labels. For 43 we pack disjoint
hitting sets. For 65 we translate a transversal of the orbits of addition
by 13. For 79 we pack three affine images of sampled hitting sets and split
the remaining residues by backtracking. For 139 we pack hitting sets built
from orbits of the order-3 multiplicative subgroup on the nonzero residues.
`cyclicCheck_sound` verifies every class and every nonzero step from the
supplied bitmask data independently of the search.

The label gives the one colour to omit when embedding the four-colour
input. A monochromatic progression would have to have step divisible by
the period, so it would project to a monochromatic progression in the input.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenFiveColours

open VanDerWaerdenSeventeen

private theorem lift_four {q n k : ℕ} (block : Polychromatic q 5 k) (hq : 0 < q)
    (base : Avoids 4 n k) : q*n < W 5 k :=
  lt_W_iff.mpr (block.inflate base 1 hq (by decide) (by decide) (by decide))

theorem five_colours_fourteen : 78332007139950 < W 5 14 :=
  lift_four block_fourteen (by decide) four_colours_fourteen

theorem five_colours_fifteen : 532962194853595 < W 5 15 :=
  lift_four block_fifteen (by decide) four_colours_fifteen

theorem five_colours_sixteen : 11691699928439306 < W 5 16 :=
  lift_four block_sixteen (by decide) four_colours_sixteen

theorem five_colours_seventeen : 139878485534627913 < W 5 17 :=
  lift_four block_seventeen (by decide) (lt_W_iff.mp four_colours)

end TruthMines.VanDerWaerdenFiveColours
