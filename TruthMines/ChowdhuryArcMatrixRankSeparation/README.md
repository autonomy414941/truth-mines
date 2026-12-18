# Chowdhury arc matrices

For an arc of `m` points in dimension `b + 1`, Chowdhury's matrix has one row
per `b`-subset `C` and one column per disjoint pair `(U,S)` of sizes
`e` and `b − 1`. If `S ⊆ C` and `C ∩ U = ∅`, the entry is the product of
`det(vᵤ,v_C)` over `u ∈ U`, with the labels of `C` in increasing order.
All other entries are zero. A coordinate unit is a standard
basis vector in the matrix's column space. [Shared definitions](../Core/LinearAlgebra/ArcMatrix.lean) · [Experiment and references](../../experiments/chowdhury-arc-matrix-rank-separation/README.md)

## Eight points in dimension five

For `e = 1` over the field of order nine, every eight-point arc generates a
coordinate unit, and some have deficient rank. This resolves Chowdhury's proposed
fixed-field implication by counterexample. The proof normalizes each point
matrix, enumerates its possible tails, and checks an explicit projectivity
from each of the 315 tails to one of two representatives. Sparse column
certificates produce a coordinate unit for both representatives. [Finite census](CensusCoverage.lean) · [Representative certificates](UnitWitnesses9.lean) · [Theorem A](Separation9.lean)

The two projective classes have different ranks. The table counts unordered eight-point plane arcs through the three
coordinate points and `(1,1,1)`. The five-dimensional representative is
their Gale dual.

| Framed plane arcs | Row rank | Coordinate units |
| ---: | ---: | ---: |
| 210 | 70 | 70 |
| 105 | 69 | 10 |

Two sparse LU factorizations give the rank lower bounds. In the deficient
class, the column space is the hyperplane defined by a left null vector with
exactly ten zero coordinates. Both pairs occur over every field of order nine.
[Rank certificates](RepresentativeRanks.lean) · [Left null vector](DeficientKernel.lean) · [Rank and unit counts](Profiles.lean) · [Plane census](PlaneFrames.lean) · [Gale duality and table](PlaneTable.lean)

For any odd finite field of order `q ≥ 7` and characteristic `p`, every such
arc has full row rank exactly when `p ≥ 5`. Every such arc generates a
coordinate unit exactly when `p ≥ 5` or `q = 9`. In larger fields of
characteristic three an explicit eight-point arc has a left kernel vector
with full support. [Theorem B](Classification.lean) · [Grid construction](Grid8Points.lean)

## Converse to Fan's rank interval

Let `p` be prime and `1 ≤ b < m`. Outside the closed interval with endpoints
`b + e` and `b + e + min (b − 1) ((e + 1)(p − 2))`, there is a normal rational
subarc over a finite extension of the prime field with no coordinate unit in
the column space. Above the upper endpoint, every normal rational subarc in
characteristic `p` has deficient rank, including parameter sets that exhaust
the projective line. Fan's Theorem 4.4 supplies the positive result inside
the interval. [Theorem C](Converse.lean) · [Projective rank obstruction](Projective.lean)

Build with `lake build TruthMines.ChowdhuryArcMatrixRankSeparation.Questions`.
The [frontier registrations](Questions.lean) expose the eight-point classification,
the exceptional rank and unit counts, and both conclusions outside Fan's interval.
