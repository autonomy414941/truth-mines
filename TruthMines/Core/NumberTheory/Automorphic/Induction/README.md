# Exactness of smooth induction

[Proposition 2.4.4 of Casselman's
notes](https://www.math.utah.edu/~ptrapa/math-library/casselman/casselman-p-adic-book.pdf#page=28)
asserts that smooth induction from a closed subgroup is exact, and that it
preserves and reflects injectivity and surjectivity. Smooth induction is
right translation on equivariant functions with an open right stabilizer.
The model here is the smooth part of the existing `locallyConstantCoind`,
which itself is built on Mathlib's `Representation.coind`. No compactness
of the inducing subgroup or its quotient is assumed.

- `smoothInduction_exact` preserves every exact pair of complex intertwiners,
  not just split or short exact sequences. It needs one ambient compact open
  subgroup and smoothness of the representation from which pointwise values
  are lifted.
- `smoothInduction_mapComparison` proves both biconditionals for injectivity
  and surjectivity. Given the compact open subgroup, the Hausdorff and totally
  disconnected assumptions give the small open subgroups needed to prescribe
  a value at the identity. This agrees with the locally profinite setting
  of Casselman §2.4.
- `finitePlace_smoothInduction_exact` gives both theorems over every existing
  `FinitePlaceGL n v` for a closed subgroup and smooth inducing
  representations. The ambient compact open subgroup is the existing
  `finitePlaceIntegralSubgroup n v`, not additional user data.
- `smoothInductionV_unramified_eq_top` identifies the whole already-landed
  normalized unramified principal series with its smooth subspace.

The exactness proof first uses compact fixed-vector lifting on the stabilizer
of each representative of the double coset space. A fixed lift per
representative glues to a smooth equivariant function. For reflection,
the same gluing prescribes any smooth inducing vector at the identity,
with zero values outside the identity double coset. No semisimplicity
or finite-dimensional assumption is used.
