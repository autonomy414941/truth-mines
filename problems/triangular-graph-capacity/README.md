# Triangular graph capacity and Kneser normalization

Status: open

## Target

Improve the asymptotic gap n/2 − Θ(T_n) for odd n, where T_n is the
line graph of K_n. This is the two-subset case of
[Luchnikov, Wittebol and Zuiddam, Section 10, Kneser problem (2)](https://arxiv.org/abs/2512.05357).
[Mathew, Östergård and Popa](https://doi.org/10.37236/3214) give finite
power constructions. Seek a uniform polynomial decay bound, or equality.

## Central gap

Equivalently, pack [n]^d by products of arbitrary two-element sets as
densely as possible. The volume bound gives Θ≤n/2. For odd n each
line loses a cell, so large d is necessary for small additive error.
The earlier exact third-power result is insufficient for this.

## Ruled out

- **Argument.** No fixed dimension can give vanishing additive error
  as n tends to infinity through odd values. A slice along a line
  leaves at least one of the n points uncovered.

## Proof

The O(1/n) gap is proved in Lean. For n=2q+1, q a power of two,
pair the ordinary letters as a binary vector and one bit, plus a
single exceptional letter. Reserve distinct group sums for exceptions
in the 16 positions of one block. After using one-exception boxes,
the ordinary points with a given bit pattern fall into q−z remaining
sum layers, z the number of zeros. The union of any two layers tiles
by full boxes, by toggling their nonzero difference independently on
all axes. Use a code for T_(q−z) to select these pairs of layers in
long products. This gives a recursion for capacity, losing only points
with two or more exceptional letters at the top level and a fraction
of the smaller problem's gap. Extra unused letters pair off for
general n.

## Next

Separate unrestricted from connected boxes for every sufficiently
large odd n. Target an error at most 1.2/n, below the Lovász loss
for C_n. In a block of three axes, reserve all but a fixed number
of ordinary sum layers as the large recursive alphabet. A search
found a pattern on eight letters plus the exceptional letter that
packs every double exception and trades the resulting parity
defects for short sides. Extend those short sides by switching
pairs with nearby blocks. Prove the construction, the resulting
constant recursion and the strict comparison in Lean.

## Branch / PR

[Merged PR #607](https://github.com/tomato414941/truth-mines/pull/607),
`triangular-graph-capacity`, commit 619e51b2dbf6. The theorem
TruthMines.TriangularCapacity.triangular_capacity gives the lower
bound n/2 − 128/n and upper bound n/2 using the strong-power
definition of Shannon capacity.
