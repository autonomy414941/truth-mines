module

public import TruthMines.Core.Combinatorics.VanDerWaerden.Palette

/-!
# Seven lower bounds for multicolour van der Waerden numbers

`W r k` is the least interval length forcing a monochromatic arithmetic
progression of length `k` with positive step in every `r`-colouring.
The last two columns give **strict** lower bounds.

| r | k | Earlier | Here |
|---|---|--------:|-----:|
| 3 | 22 | 247366951450102 | 298011037603378 |
| 4 | 22 | 994662511780860142 | 1198302382203182938 |
| 5 | 22 | 627632044933722749602 | 756128803170208433878 |
| 6 | 22 | 95291652616141744184026 | 138304466046744765155146 |
| 5 | 25 | 200557174247798159351887 | 223445296843837892230847 |
| 5 | 28 | 39920519159706842219395600 | 94531283246329577883075920 |
| 6 | 28 | 57764991224095800691465433200 | 136786766857438899196810856240 |
-/

@[expose] public section

namespace TruthMines.Results.VanDerWaerdenGroupedCharacters

open TruthMines.Core.Combinatorics.VanDerWaerden

def Claim.three_colours_22 : Prop := 298011037603378 < W 3 22
def Claim.four_colours_22 : Prop := 1198302382203182938 < W 4 22
def Claim.five_colours_22 : Prop := 756128803170208433878 < W 5 22
def Claim.six_colours_22 : Prop := 138304466046744765155146 < W 6 22
def Claim.five_colours_25 : Prop := 223445296843837892230847 < W 5 25
def Claim.five_colours_28 : Prop := 94531283246329577883075920 < W 5 28
def Claim.six_colours_28 : Prop := 136786766857438899196810856240 < W 6 28

end TruthMines.Results.VanDerWaerdenGroupedCharacters
