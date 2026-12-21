module

public import TruthMines.VanDerWaerdenGroupedCharacters.Bases
public import TruthMines.VanDerWaerdenGroupedCharacters.Blocks
public import TruthMines.VanDerWaerdenJacobi.Main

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

For lengths 22 and 25 the comparison expands the products in
[Kim, §5, Tables 1–3](https://arxiv.org/abs/2610.32000v1).
At length 28 we compare with the stronger bounds in
`VanDerWaerdenJacobi.five_colours_28` and
`VanDerWaerdenJacobi.six_colours_28`.

## Construction

Replace a single character block in the palette construction by the
sum of two character indices. At a prime `p` with primitive root `u` use
index `i % h` at `u^i` and index zero at zero. Add the indices for the
two primes modulo `h`. The table specifies the complete new blocks.

| k | h | p | u | q | z | Earlier period | Product period |
|---|---|--:|--:|--:|--:|---------------:|---------------:|
| 22 | 3 | 547 | 2 | 211 | 29 | 95803 | 115417 |
| 25 | 5 | 71 | 7 | 11 | 8 | 701 | 781 |
| 28 | 5 | 241 | 7 | 31 | 17 | 3155 | 7471 |

For discovery, pair primes passing the single-character test and vary the
relative choice of character by multiplying one index by a unit modulo
`h`. Reject a pair if any sum is absent from a cyclic window of length
`k` after dropping positions divisible by either prime. In `Blocks` the
choice of primitive roots incorporates the relative multiplier.
`sum_block` proves that every progression with step nonzero modulo the
product sees every label. It covers nonunit steps using the single-prime
tests. The binary inputs at lengths 22 and 25 are certified in `Bases`.

At length 22 the new factor enters twice for six colours. After the
three-colour and four-colour steps, omit a pair of colours at each residue
according to the new cubic block. At length 28 retain the four-colour
input and the final factor 1447 from `VanDerWaerdenJacobi`.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenGroupedCharacters

open TruthMines.Core.Combinatorics.VanDerWaerden
open VanDerWaerdenJacobi (quintic_20 sextic_27 four_colours_28)

theorem three_colours_22 : 298011037603378 < W 3 22 :=
  cubic_22.mul_lt_W_of_avoids (by decide) binary_22

theorem four_colours_22 : 1198302382203182938 < W 4 22 :=
  quartic_22.mul_lt_W (by decide) three_colours_22

theorem five_colours_22 : 756128803170208433878 < W 5 22 :=
  (quintic_20.mono (by decide)).mul_lt_W (by decide) four_colours_22

theorem six_colours_22 : 138304466046744765155146 < W 6 22 :=
  cubic_22.cubic_pair_lt_W (by decide) four_colours_22

theorem five_colours_25 : 223445296843837892230847 < W 5 25 := by
  have three := cubic_25.mul_lt_W_of_avoids (by decide) binary_25
  have four := quartic_25.mul_lt_W (by decide) three
  exact quintic_25.mul_lt_W (by decide) four

theorem five_colours_28 : 94531283246329577883075920 < W 5 28 :=
  quintic_28.mul_lt_W (by decide) four_colours_28

theorem six_colours_28 : 136786766857438899196810856240 < W 6 28 :=
  (sextic_27.mono (by decide)).mul_lt_W (by decide) five_colours_28

end TruthMines.VanDerWaerdenGroupedCharacters
