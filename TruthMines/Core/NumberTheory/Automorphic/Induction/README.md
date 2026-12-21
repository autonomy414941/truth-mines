# Exactness of smooth induction

[Proposition 2.4.4 of Casselman's
notes](https://www.math.utah.edu/~ptrapa/math-library/casselman/casselman-p-adic-book.pdf#page=28)
asserts that smooth induction from a closed subgroup is exact, and that it
preserves and reflects injectivity and surjectivity. Smooth induction is
right translation on the equivariant functions with an open right stabilizer.
The model here is the smooth part of the existing
`locallyConstantCoind`, which itself is built on Mathlib's `Representation.coind`.
We do not assume that the subgroup or its quotient is compact.

The Draft supplies the induced representation and its map, and the target types
`SmoothInductionExactness` and `SmoothInductionMapComparison`. The proofs use
compact fixed-vector lifting on the stabilizers of double-coset representatives.
For reflection, any vector of a smooth inducing representation can be realized
as the value at the identity of an induced vector supported on the identity
double coset. The finite-place application uses the existing `FinitePlaceGL`
and its compact open integer subgroup.
