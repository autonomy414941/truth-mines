module

public import TruthMines.VanDerWaerden17.Blocks
public import TruthMines.VanDerWaerdenFiveColours.Bases
public import TruthMines.VanDerWaerdenFiveColours.Blocks
public import TruthMines.VanDerWaerdenJacobi.Certificates
public import TruthMines.VanDerWaerdenJacobi.Palettes

/-!
# Two-prime lower bounds for van der Waerden numbers

`W r k` is the least interval length forcing a monochromatic arithmetic
progression of length `k` and positive step in every `r`-colouring.
All bounds below are **strict**. The first table gives the two-colour
bases proved in `Certificates` and compares them to the base lengths in
[Kim, §5, Table 1](https://arxiv.org/abs/2610.32000v1).
The first three earlier bounds also appear in
[Liang et al., Theorem 5.1](https://combinatorialpress.com/article/jcmcc/Volume%20083/vol-083-paper%203.pdf#page=7).

| k | p | q | b | Kim | Here |
|---|---:|---:|---:|---:|---:|
| 14 | 59 | 4967 | 1 | 3118350 | 3809690 |
| 17 | 1069 | 2791 | 1 | 46397777 | 47737265 |
| 20 | 1511 | 9631 | 2 | 526317462 | 552992759 |
| 24 | 17627 | 29531 | 1 | 10980093212 | 11972487552 |
| 28 | 94993 | 96749 | 1 | 115957444078 | 248142899440 |

For each prime use bit 0 for squares and zero, bit 1 for nonsquares.
Add the two bits and `x % b` modulo two, changing the colour at zero.
On units the sum of the two bits modulo two encodes the Jacobi symbol,
with 0 for +1 and 1 for −1. The alternating twist for `b = 2` also
appears in [go6602's length-11 construction on ProofXiv](https://proofxiv.org/papers/e035f0fd-de25-4a2d-a01c-c3d60902778b).
The resulting interval runs from 0 to `(k-1)*b*p*q` inclusive.

For discovery, store the cyclic length-`k` windows of each prime as
binary integers, allowing either bit at residue zero. Reject a pair if
the two lists intersect up to complementation or if either contains a
constant word. For `b = 2`, also test after toggling the odd positions
in one word. These comparisons use sets of individual windows. The Lean
proof packs all pairs of starts by CRT and verifies witnesses
away from the zero residues directly. See `paired_of_chunks` for the
packed test and `product_base` for the treatment of nonunit steps.

The second table gives the resulting strict lower bounds after palette
inflation. Each of the twenty products improves the corresponding value
in Kim, Tables 1–3. The new lengths also exceed the stronger local bounds
for `k = 14` and `k = 17` in `VanDerWaerdenFiveColours` and `VanDerWaerden17`.

| k | W 3 k | W 4 k | W 5 k | W 6 k |
|---|------:|------:|------:|------:|
| 14 | 9718519190 | 2225540894510 | 95698258463930 | 5677354821895010 |
| 17 | 795827944815 | 1035372156204315 | 143916729712399785 | 17260689216082135365 |
| 20 | 42818782322129 | 119421583896417781 | 75355019438639619811 | 9246932662683525200611 |
| 24 | 2947470792964224 | 32696293506352136832 | 22920101747952847919232 | 8049402409448313510259584 |
| 28 | 341523290928562480 | 12653096405612311321520 | 39920519159706842219395600 | 57764991224095800691465433200 |

The three successive factors for 3, 4 and 5 colours are (2551, 229, 43),
(16671, 1301, 139), (77431, 2789, 631), (246187, 11093, 701) and
(1376317, 37049, 3155), respectively. The last factor 3155 replaces
Kim’s 3121 by twisting the quintic character modulo 631. For six colours
reuse the cubic block on the four-colour bound, except at length 28
where we use the sextic block of period 1447 on the five-colour bound.

The last two blocks already work at length 27. For every `k ≥ 27`,
`five_colours_of_four` and `six_colours_of_four` multiply any strict
four-colour lower bound by 3155 and 1447 × 3155, respectively. This
improves the factors 3121 and 1447 × 3121 used for length 27 in Kim,
Table 3. The length-27 statement takes the four-colour bound as input.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenJacobi

open TruthMines.Core.Combinatorics.VanDerWaerden
open VanDerWaerden17 (cubic_block quartic_block)
open VanDerWaerdenFiveColours (cubic_block_14 quartic_block_14
  block_14 block_17)

theorem three_colours_14 : 9718519190 < W 3 14 :=
  cubic_block_14.mul_lt_W (by decide) two_colours_14

theorem four_colours_14 : 2225540894510 < W 4 14 :=
  quartic_block_14.mul_lt_W (by decide) three_colours_14

theorem five_colours_14 : 95698258463930 < W 5 14 :=
  block_14.mul_lt_W (by decide) four_colours_14

theorem six_colours_14 : 5677354821895010 < W 6 14 :=
  cubic_block_14.cubic_pair_lt_W (by decide) four_colours_14

theorem three_colours_17 : 795827944815 < W 3 17 :=
  cubic_block.mul_lt_W (by decide) two_colours_17

theorem four_colours_17 : 1035372156204315 < W 4 17 :=
  quartic_block.mul_lt_W (by decide) three_colours_17

theorem five_colours_17 : 143916729712399785 < W 5 17 :=
  block_17.mul_lt_W (by decide) four_colours_17

theorem six_colours_17 : 17260689216082135365 < W 6 17 :=
  cubic_block.cubic_pair_lt_W (by decide) four_colours_17

theorem three_colours_20 : 42818782322129 < W 3 20 :=
  cubic_20.mul_lt_W (by decide) two_colours_20

theorem four_colours_20 : 119421583896417781 < W 4 20 :=
  quartic_20.mul_lt_W (by decide) three_colours_20

theorem five_colours_20 : 75355019438639619811 < W 5 20 :=
  quintic_20.mul_lt_W (by decide) four_colours_20

theorem six_colours_20 : 9246932662683525200611 < W 6 20 :=
  cubic_20.cubic_pair_lt_W (by decide) four_colours_20

theorem three_colours_24 : 2947470792964224 < W 3 24 :=
  cubic_24.mul_lt_W (by decide) two_colours_24

theorem four_colours_24 : 32696293506352136832 < W 4 24 :=
  quartic_24.mul_lt_W (by decide) three_colours_24

theorem five_colours_24 : 22920101747952847919232 < W 5 24 :=
  quintic_24.mul_lt_W (by decide) four_colours_24

theorem six_colours_24 : 8049402409448313510259584 < W 6 24 :=
  cubic_24.cubic_pair_lt_W (by decide) four_colours_24

theorem three_colours_28 : 341523290928562480 < W 3 28 :=
  cubic_28.mul_lt_W (by decide) two_colours_28

theorem four_colours_28 : 12653096405612311321520 < W 4 28 :=
  quartic_28.mul_lt_W (by decide) three_colours_28

theorem five_colours_of_four {n k : ℕ} (hk : 27 ≤ k) (base : n < W 4 k) :
    3155*n < W 5 k :=
  (quintic_27.mono hk).mul_lt_W (by decide) base

theorem six_colours_of_four {n k : ℕ} (hk : 27 ≤ k) (base : n < W 4 k) :
    1447*(3155*n) < W 6 k :=
  (sextic_27.mono hk).mul_lt_W (by decide) (five_colours_of_four hk base)

theorem five_colours_28 : 39920519159706842219395600 < W 5 28 :=
  five_colours_of_four (by decide) four_colours_28

theorem six_colours_28 : 57764991224095800691465433200 < W 6 28 :=
  six_colours_of_four (by decide) four_colours_28

end TruthMines.VanDerWaerdenJacobi
