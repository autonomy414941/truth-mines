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
| 16 | 147996201625814 | 71 | 9027768299174654 | — | 10507730315432794 |
| 17 | 1006320039817467 | 121 | 25587426990473653 | 61385522428865487 | 121764724817913507 |

The comparison numbers expand the products in Seonbin Kim,
[arXiv:2610.32000v1](https://arxiv.org/abs/2610.32000v1), §5, Tables 1–3.
For lengths 14 and 15 we go from three colours to five via two successive
blocks, of periods 229 and 43 or 65. Kim goes directly from three to five
with arc palettes of periods 6131 and 9791. For 16 and 17 we replace the
quintic character of period 61. At 17 the four-colour input is the stronger
one from `VanDerWaerdenSeventeen.four_colours`, and the previous bound here
is `VanDerWaerdenSeventeen.five_colours`.

Each block labels the residues modulo its period so that every `k`-term
progression of nonzero step sees all five labels. For 43 we pack disjoint
hitting sets. For 65, 71 and 121 we search for one hitting set by choosing
one representative per orbit and changing one at a time to cover missed
progressions. The actions are translation by 13, multiplication by 5,
and multiplication by 3 respectively, omitting zero for the multipliers.
`cyclicCheck_sound` verifies every class and every step from the supplied data.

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

theorem five_colours_sixteen : 10507730315432794 < W 5 16 :=
  lift_four block_sixteen (by decide) four_colours_sixteen

theorem five_colours_seventeen : 121764724817913507 < W 5 17 :=
  lift_four block_seventeen (by decide) (lt_W_iff.mp four_colours)

end TruthMines.VanDerWaerdenFiveColours
