# Exactness of smooth induction

[Proposition 2.4.4 of Casselman's
notes](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf#page=28)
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
- finitePlace_smoothInduction_exact gives exactness for every closed
  subgroup of the actual finite-place GL(n). The separate
  finitePlace_smoothInduction_mapComparison needs only the one
  intertwiner under consideration. Both use the existing
  finitePlaceIntegralSubgroup, without additional user data.
- finitePlace_upperBorel_locallyConstantCoind_exact transfers
  exactness directly to Core's existing Borel-induced representations
  with arbitrary smooth complex coefficients. Compact integral
  representatives from Iwasawa and the existing common right
  neighborhood theorem give smoothness for the locally constant
  model. The comparison is an actual equivalence of representations.
- smoothInduction_unramifiedEquiv identifies the full existing
  normalized unramified principal series with this true smooth
  induction and preserves evaluation at every group element.

The exactness proof first uses compact fixed-vector lifting on the stabilizer
of each representative of the double coset space. A fixed lift per
representative glues to a smooth equivariant function. For reflection,
the same gluing prescribes any smooth inducing vector at the identity,
with zero values outside the identity double coset. No semisimplicity
or finite-dimensional assumption is used.

## Provenance and track boundary

The source proof was developed in
[PR #1021](https://github.com/tomato414941/truth-mines/pull/1021);
the recovery preserves the original commit history and integrates
the comparison with Core's native Borel induction and principal series.
It supplies the exactness used when forming subquotients of these
induced local representations. The mirabolic compact induction and
its derivatives are separate constructions.

## Related formalizations

[Tau Ceti's closed-subgroup exactness theorem](https://github.com/TauCetiProject/TauCeti/blob/0670fb5269bc23cb10717fced45ebb3c279a9910/TauCeti/RepresentationTheory/Smooth/Induction/Exact.lean#L273-L318)
already proves exactness of smooth induction in its category of
smooth representations, more generally for coefficients for which
the relevant compact open subgroups have invertible pro-order.
The complex-coefficient case overlaps the exactness proved here.
Its [induction module](https://github.com/TauCetiProject/TauCeti/blob/0670fb5269bc23cb10717fced45ebb3c279a9910/TauCeti/RepresentationTheory/Smooth/Induction.lean)
also has surjectivity of evaluation at one. The purpose here is the
unbundled exactness and both injectivity/surjectivity biconditionals
on Core's existing coinduction model, and their direct application
to the local Borel induction already used in this repository.

At the examined hgt source pin, [SmoothParabolicInduction](https://github.com/michael-haufschild-gib/hgt/blob/1bfed6b6d22d985f6fd34c41fa4413cbaea66b5b/formal/GaloisForLFunctions/WindowedLandauTheory/Development/AutomorphicArithmetic/Foundations/LocalLanglands/SmoothParabolicInduction.lean#L37-L50)
defines the smooth part of algebraic coinduction and proves preservation
of injections. [SmoothInductionDoubleCosetFunction](https://github.com/michael-haufschild-gib/hgt/blob/1bfed6b6d22d985f6fd34c41fa4413cbaea66b5b/formal/GaloisForLFunctions/WindowedLandauTheory/Development/AutomorphicArithmetic/Foundations/LocalLanglands/SmoothInductionDoubleCosetFunction.lean#L76-L101)
constructs a section on one double coset from a given fixed vector;
[SmoothInductionSurjective](https://github.com/michael-haufschild-gib/hgt/blob/1bfed6b6d22d985f6fd34c41fa4413cbaea66b5b/formal/GaloisForLFunctions/WindowedLandauTheory/Development/AutomorphicArithmetic/Foundations/LocalLanglands/SmoothInductionSurjective.lean#L24-L46)
treats a surjective group homomorphism, not a surjective intertwiner.
These hgt files supply related models and local ingredients; the
closest complete prior theorem is the Tau Ceti result above. The real
minimal-principal-series equivalence in
[Langlands-lib](https://github.com/math-yiluo/Langlands-lib/blob/ff6bd8167d96342c071f00d396e5d802261c6743/Langlands/Representation/RealReductive/MinimalPrincipalSeriesEquivalence.lean)
is a different category. No external implementation is a dependency
and no claim of historical priority is made.
