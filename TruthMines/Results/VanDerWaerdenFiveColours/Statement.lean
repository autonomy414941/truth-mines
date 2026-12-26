module

public import TruthMines.Core.Combinatorics.VanDerWaerden.Palette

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
-/

@[expose] public section

namespace TruthMines.Results.VanDerWaerdenFiveColours

open TruthMines.Core.Combinatorics.VanDerWaerden

def Claim.five_colours_14 : Prop := 78332007139950 < W 5 14

def Claim.five_colours_15 : Prop := 532962194853595 < W 5 15

def Claim.five_colours_16 : Prop := 11691699928439306 < W 5 16

def Claim.five_colours_17 : Prop := 139878485534627913 < W 5 17

end TruthMines.Results.VanDerWaerdenFiveColours
