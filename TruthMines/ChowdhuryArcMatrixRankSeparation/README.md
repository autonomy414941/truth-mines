# Chowdhury arc matrices and Fan's rank interval

For an arc of `m` points in dimension `b + 1`, Chowdhury's matrix has one row
per `b`-subset and one column per disjoint pair of sizes `e` and `b − 1`.
Each nonzero entry is a product of ordered determinants. The definitions of the
arc and matrix are in [Core/ArcMatrix.lean](../Core/ArcMatrix.lean).

Theorem C of the [experiment](../../experiments/chowdhury-arc-matrix-rank-separation/README.md)
gives the converse to Fan's Theorem 4.4. Assume `1 ≤ b < m` and let `p` be
prime. Outside the closed interval with endpoints
`b + e` and `b + e + min (b − 1) ((e + 1)(p − 2))`, some normal rational
subarc over a finite extension of the prime field has **no coordinate unit**
in the column space. Above the upper endpoint, every normal rational subarc
in characteristic `p` has deficient rank, including projective parameter sets
that exhaust the parameter line. Fan's sufficiency theorem inside the interval
is a separate result.

- [Converse.lean](Converse.lean) proves the finite-extension statement at both endpoints of the complement.
- [Projective.lean](Projective.lean) proves rank deficiency in every projective frame.
- [Obstruction.lean](Obstruction.lean) transfers the interpolation and Frobenius moment identities to the original determinant matrix.
- [Specialization.lean](Specialization.lean) moves a generic kernel witness to each row by permutation and specializes all witnesses simultaneously.
- [Questions.lean](Questions.lean) registers the results with `#frontier`.

Build the package with `lake build TruthMines.ChowdhuryArcMatrixRankSeparation.Questions`.
