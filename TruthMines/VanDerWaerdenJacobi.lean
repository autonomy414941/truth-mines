module

public import TruthMines.VanDerWaerdenJacobi.Certificates
public import TruthMines.VanDerWaerdenJacobi.Palettes
public import TruthMines.VanDerWaerdenFiveColours.Blocks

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

open VanDerWaerden17
open VanDerWaerdenFiveColours (cubic_block_14 quartic_block_14
  block_14 block_17)

private theorem add_colour {r k n q : ℕ} (base : n < W r k)
    (block : Polychromatic q (r+1) k) (hq : 0 < q) : q*n < W (r+1) k :=
  lt_W_iff.mpr (block.inflate (lt_W_iff.mp base) 1 hq (by decide) (by omega) (by omega))

private theorem add_pair {k n q : ℕ} (base : n < W 4 k)
    (block : Polychromatic q 3 k) (hq : 0 < q) : q*n < W 6 k :=
  lt_W_iff.mpr (block.inflate (lt_W_iff.mp base) 2 hq (by decide) (by decide) (by decide))

theorem three_colours_14 : 9718519190 < W 3 14 :=
  add_colour two_colours_14 cubic_block_14 (by decide)

theorem four_colours_14 : 2225540894510 < W 4 14 :=
  add_colour three_colours_14 quartic_block_14 (by decide)

theorem five_colours_14 : 95698258463930 < W 5 14 :=
  add_colour four_colours_14 block_14 (by decide)

theorem six_colours_14 : 5677354821895010 < W 6 14 :=
  add_pair four_colours_14 cubic_block_14 (by decide)

theorem three_colours_17 : 795827944815 < W 3 17 :=
  add_colour two_colours_17 cubic_block (by decide)

theorem four_colours_17 : 1035372156204315 < W 4 17 :=
  add_colour three_colours_17 quartic_block (by decide)

theorem five_colours_17 : 143916729712399785 < W 5 17 :=
  add_colour four_colours_17 block_17 (by decide)

theorem six_colours_17 : 17260689216082135365 < W 6 17 :=
  add_pair four_colours_17 cubic_block (by decide)

theorem three_colours_20 : 42818782322129 < W 3 20 :=
  add_colour two_colours_20 cubic_20 (by decide)

theorem four_colours_20 : 119421583896417781 < W 4 20 :=
  add_colour three_colours_20 quartic_20 (by decide)

theorem five_colours_20 : 75355019438639619811 < W 5 20 :=
  add_colour four_colours_20 quintic_20 (by decide)

theorem six_colours_20 : 9246932662683525200611 < W 6 20 :=
  add_pair four_colours_20 cubic_20 (by decide)

theorem three_colours_24 : 2947470792964224 < W 3 24 :=
  add_colour two_colours_24 cubic_24 (by decide)

theorem four_colours_24 : 32696293506352136832 < W 4 24 :=
  add_colour three_colours_24 quartic_24 (by decide)

theorem five_colours_24 : 22920101747952847919232 < W 5 24 :=
  add_colour four_colours_24 quintic_24 (by decide)

theorem six_colours_24 : 8049402409448313510259584 < W 6 24 :=
  add_pair four_colours_24 cubic_24 (by decide)

theorem three_colours_28 : 341523290928562480 < W 3 28 :=
  add_colour two_colours_28 cubic_28 (by decide)

theorem four_colours_28 : 12653096405612311321520 < W 4 28 :=
  add_colour three_colours_28 quartic_28 (by decide)

private theorem extend_block {q h j k : ℕ} (hj : j ≤ k) (p : Polychromatic q h j) :
    Polychromatic q h k := by
  obtain ⟨f, periodic, hit⟩ := p
  refine ⟨f, periodic, ?_⟩
  intro a d hd c
  obtain ⟨i, hi, e⟩ := hit a d hd c
  exact ⟨i, lt_of_lt_of_le hi hj, e⟩

theorem five_colours_of_four {n k : ℕ} (hk : 27 ≤ k) (base : n < W 4 k) :
    3155*n < W 5 k :=
  add_colour base (extend_block hk quintic_27) (by decide)

theorem six_colours_of_four {n k : ℕ} (hk : 27 ≤ k) (base : n < W 4 k) :
    1447*(3155*n) < W 6 k :=
  add_colour (five_colours_of_four hk base) (extend_block hk sextic_27) (by decide)

theorem five_colours_28 : 39920519159706842219395600 < W 5 28 :=
  five_colours_of_four (by decide) four_colours_28

theorem six_colours_28 : 57764991224095800691465433200 < W 6 28 :=
  six_colours_of_four (by decide) four_colours_28

end TruthMines.VanDerWaerdenJacobi
