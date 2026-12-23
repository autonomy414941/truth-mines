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
  representations. The standalone finitePlace_smoothInduction_mapComparison
  needs only the one intertwiner under consideration. The ambient compact
  open subgroup is the existing
  `finitePlaceIntegralSubgroup n v`, not additional user data.
- `smoothInductionV_unramified_eq_top` identifies the whole already-landed
  normalized unramified principal series with its smooth subspace.

The exactness proof first uses compact fixed-vector lifting on the stabilizer
of each representative of the double coset space. A fixed lift per
representative glues to a smooth equivariant function. For reflection,
the same gluing prescribes any smooth inducing vector at the identity,
with zero values outside the identity double coset. No semisimplicity
or finite-dimensional assumption is used.

## Provenance and track boundary

The complete source proof was developed in
[PR #1021](https://github.com/tomato414941/truth-mines/pull/1021);
the recovery preserves those commits and rechecks them on current
Core. This is the smooth-induction exactness used for local parabolic
and principal-series constructions, not exactness of a second
algebraic coinduction model or a new mathematical result. The same
native finite-local group, closed subgroup, and normalized principal
series are retained. Compact induction of mirabolic quotients and
the derived filtration are separate constructions.


## Related formalizations

At the examined hgt source pin, [SmoothParabolicInduction](https://github.com/michael-haufschild-gib/hgt/blob/1bfed6b6d22d985f6fd34c41fa4413cbaea66b5b/formal/GaloisForLFunctions/WindowedLandauTheory/Development/AutomorphicArithmetic/Foundations/LocalLanglands/SmoothParabolicInduction.lean#L37-L50)
defines the smooth part of algebraic coinduction and proves preservation
of injections. [SmoothInductionDoubleCosetFunction](https://github.com/michael-haufschild-gib/hgt/blob/1bfed6b6d22d985f6fd34c41fa4413cbaea66b5b/formal/GaloisForLFunctions/WindowedLandauTheory/Development/AutomorphicArithmetic/Foundations/LocalLanglands/SmoothInductionDoubleCosetFunction.lean#L76-L101)
constructs a section on one double coset from a given fixed vector;
[SmoothInductionSurjective](https://github.com/michael-haufschild-gib/hgt/blob/1bfed6b6d22d985f6fd34c41fa4413cbaea66b5b/formal/GaloisForLFunctions/WindowedLandauTheory/Development/AutomorphicArithmetic/Foundations/LocalLanglands/SmoothInductionSurjective.lean#L24-L46)
treats a surjective group homomorphism, not a surjective intertwiner.
These supply related models or local ingredients, not the exact-pair
statement and both reflection equivalences checked here. The real
minimal-principal-series equivalence in
[Langlands-lib](https://github.com/math-yiluo/Langlands-lib/blob/ff6bd8167d96342c071f00d396e5d802261c6743/Langlands/Representation/RealReductive/MinimalPrincipalSeriesEquivalence.lean)
is a different category. No external implementation is a dependency
and no claim of historical priority is made.
