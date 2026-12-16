# Cubes of side two and triangular graphs

Status: open

## Target

The independence number H(d,n) of the d-th strong power of the
triangular graph T_n (complement of KG(n,2)) is the maximum number
of disjoint boxes in [n]^d with two symbols per side.
[Mathew, Östergård and Popa, Table 1](https://doi.org/10.37236/3214)
leave gaps in dimension three for n=13,15,21 and in dimension four.
The associated capacity question is also the two-subset case of
[Luchnikov, Wittebol and Zuiddam, Section 10, Kneser problem (2)](https://arxiv.org/abs/2512.05357).

## Central gap
The volume bound ignores integrality of every slice. The basic
upper recurrence H(d+1,n) ≤ floor(n H(d,n)/2) is exact through d=2
for several n. Can we attain it for all odd n in dimension three?
An explicit uniform construction could settle the full third-power
problem. Also seek an asymptotic construction or a strict capacity
obstruction for the complementary Petersen graph.

## Ruled out
- **Argument.** Taking Cartesian products of optimal packings of
  dimensions one and two loses the one-dimensional rounding in
  every slice, so cannot generally attain the nested upper bound.

- **Argument.** Trying to spend the rounding gain solely on disjoint
  Latin subsquares of order two and a singleton cannot handle order
  three (a proper Latin subsquare has at most half the order).

## Next
A uniform construction now appears to close all third powers.
Formalize it and the matching upper bound. Independent enumeration
of the construction verified all widths 8t+5 and 8t+7 through 55,
including 253, 390, 1102 at 13, 15, 21.

Split 4(2t+1) symbols into 4-sets paired off except for one, and
use one or three shared symbols. On the index set take the idempotent
Latin square of midpoints. Tile off-group triples by 8 boxes or, if
marked by the Latin square, 12 boxes extending each axis by one label
(but using at most one extended coordinate at a time). The extension
is a common symbol unless the other two indices are partners, when
the whole face is transferred to a reserved plane inside their group.
A search found a packing of 73 boxes in two 4-sets plus one shared
symbol avoiding the six reserved planes and the all-shared point.
For three shared symbols augment it by 66 boxes, and add 4 boxes
per orientation for each ordered pair of indices in distinct groups.
Use the optimal 5 or 7 packing for the leftover group. The other
odd widths follow from cyclic sum levels and a two-symbol extension.

## Branch / PR
No submission yet.
