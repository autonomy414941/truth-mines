module

public import TruthMines.VanDerWaerdenGroupedCharacters.Bases
public import TruthMines.VanDerWaerdenGroupedCharacters.Blocks
public import TruthMines.VanDerWaerdenJacobi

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
`VanDerWaerdenJacobi.five_colours_twenty_eight` and
`VanDerWaerdenJacobi.six_colours_twenty_eight`.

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

open VanDerWaerdenSeventeen
open VanDerWaerdenJacobi (quintic_twenty sextic_twenty_seven four_colours_twenty_eight)

private theorem add_colour {r n k q j : ℕ} (base : Avoids r n k)
    (block : Polychromatic q (r+1) j) (hq : 0 < q) (le : j ≤ k) :
    q*n < W (r+1) k := by
  obtain ⟨f, periodic, hit⟩ := block
  have longer : Polychromatic q (r+1) k := by
    refine ⟨f, periodic, ?_⟩
    intro a d hd c
    obtain ⟨i, hi, e⟩ := hit a d hd c
    exact ⟨i, lt_of_lt_of_le hi le, e⟩
  exact lt_W_iff.mpr (longer.inflate base 1 hq (by decide) (by omega) (by omega))

theorem three_colours_twenty_two : 298011037603378 < W 3 22 :=
  add_colour binary_twenty_two cubic_twenty_two (by decide) (by decide)

theorem four_colours_twenty_two : 1198302382203182938 < W 4 22 :=
  add_colour (lt_W_iff.mp three_colours_twenty_two) quartic_twenty_two (by decide) (by decide)

theorem five_colours_twenty_two : 756128803170208433878 < W 5 22 :=
  add_colour (lt_W_iff.mp four_colours_twenty_two) quintic_twenty (by decide) (by decide)

theorem six_colours_twenty_two : 138304466046744765155146 < W 6 22 :=
  lt_W_iff.mpr (cubic_twenty_two.inflate (lt_W_iff.mp four_colours_twenty_two) 2
    (by decide) (by decide) (by decide) (by decide))

theorem five_colours_twenty_five : 223445296843837892230847 < W 5 25 := by
  have three := add_colour binary_twenty_five cubic_twenty_five (by decide) (by decide)
  have four := add_colour (lt_W_iff.mp three) quartic_twenty_five (by decide) (by decide)
  exact add_colour (lt_W_iff.mp four) quintic_twenty_five (by decide) (by decide)

theorem five_colours_twenty_eight : 94531283246329577883075920 < W 5 28 :=
  add_colour (lt_W_iff.mp four_colours_twenty_eight) quintic_twenty_eight (by decide) (by decide)

theorem six_colours_twenty_eight : 136786766857438899196810856240 < W 6 28 :=
  add_colour (lt_W_iff.mp five_colours_twenty_eight) sextic_twenty_seven (by decide) (by decide)

end TruthMines.VanDerWaerdenGroupedCharacters
