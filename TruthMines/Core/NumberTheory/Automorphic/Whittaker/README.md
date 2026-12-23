# Finite-place Whittaker models

The existing principal-series modules construct the standard character and
compute its twisted coinvariants for normalized principal series. The
mirabolic modules here use that same character, the same finite
completions, and Mathlib's smooth-action and coinduction machinery.
The local and global packages share the [mirabolic subgroup](../MirabolicSubgroup.lean)
and the [simple-root coordinates and finite-place character](SimpleRootCoordinates.lean).

## Compact-test realization and the generic mirabolic socle

The new classical package is the compact-test inclusion of the local
Kirillov model and the essential irreducible compact induction for the
actual mirabolic. See Bernstein and Zelevinsky,
[*Induced representations of reductive p-adic groups I*](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/),
§§3.2–3.5 and Corollary 3.9 (highest derivative at k = n), and Matringe and Moss,
[*The Kirillov model in families*](https://arxiv.org/abs/2005.13484), §3.1 (the Schwartz-function submodule).
There is no claim of mathematical novelty. The distinction from the
injectivity theorem of Bernstein–Zelevinsky 4.9 is intentional.

- [MirabolicRealization.lean](MirabolicRealization.lean), **exists_compact_whittaker_test**:
  for every arithmetic finite place and rank n+1, any smooth complex
  representation of the actual local GL with a nonzero standard
  Whittaker functional realizes every smooth compactly supported
  modulo-unipotents test on the genuine mirabolic Levi GL(n).
  This is not restricted to principal series or hyperspecial vectors.
- [MirabolicStandardTest.lean](MirabolicStandardTest.lean),
  **exists_shared_compact_whittaker_test**: two such representations
  for the same standard character realize the same compact test of
  value one at the identity. Their Whittaker functions agree on the
  entire mirabolic. This gives a single input at each finite
  exceptional place for the global comparison under construction.
- [MirabolicSocle.lean](MirabolicSocle.lean),
  **mirabolicCompactInduced_essential_socle**: on genuine Mathlib
  Whittaker coinduction, compact induction is nonzero and irreducible,
  and is contained in every nonzero smooth subrepresentation. Both
  right translation and the compact-modulo-unipotent condition refer
  to the actual matrix subgroup.

The direct row-cut proof does not formalize the derivative functors.
The induction descends to one last-row fiber at a time. Local row
sections and open stabilizers propagate equality to a neighborhood.
Compact averaging on the integral column groups cuts by equality of
the arithmetic row characters, and compactness makes the resulting
patching finite. In particular, the averaging is an algebraic
operation on smooth vectors, not an integral into an untopologized
representation. It reuses the existing compact-coinvariant theorem.

The global compatibility in
[Global/WhittakerPeriod.lean](../Global/WhittakerPeriod.lean) restricts
the global generic character to the same finite-place standard
character on canonical upper unipotents, in the theorem
**globalGenericChar_comp_placeUnipotentEmbed**. It does not assert the archimedean analog, global
strong multiplicity one, local functional equations, or injectivity
of restriction from arbitrary generic GL.

The fixed source
[LocalGelfand.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Modularity/Aut/LocalGelfand.lean#L380-L428)
already proves rank-two rational-local-field restriction injectivity
and later a controlled unit-indicator specialization. The native
integration here is different: completions of all number fields at finite
places, all ranks and compact tests, and the essential compact subrepresentation
among nonzero smooth subrepresentations, without
a local injectivity assumption.

## The Bernstein–Zelevinsky short exact sequence

[MirabolicBernsteinZelevinsky.lean](MirabolicBernsteinZelevinsky.lean)
states the short exact sequence in
[Bernstein–Zelevinsky I, Proposition 3.2(e)](https://www.numdam.org/article/ASENS_1977_4_10_4_441_0.pdf#page=12)
on the canonical matrix groups, at each finite place of every number
field and in every rank n+2 with n ≥ 0 (the Lean index). For a smooth
complex representation V of P_(n+2), let U be its additive column of
dimension n+1, let θ be the adopted Whittaker character restricted to U,
and let H be the inverse image of P_(n+1) under
the top-left projection. The sequence is

    0 → c-Ind_H^P (V_(U,θ)) → V → Infl_GL_(n+1)^P (V_U) → 0.

The left map is characterized by theta-evaluation after translation:
if it sends a compactly induced function f to x, then the class of p·x
in V_(U,θ) is f(p) for every p
(`mirabolicBernsteinZelevinsky_inclusion_evaluate`). The right map is
the native ordinary coinvariant quotient; the short exactness theorem
returns injectivity, `Function.Exact`, and surjectivity together. [MirabolicColumnJacquet.lean](MirabolicColumnJacquet.lean)
uses the native quotient representation of the relation submodule.
It handles both the arithmetic-column action and the character twist
with its smaller stabilizer, whereas the normal-subgroup convenience
wrapper applies directly only to a normal subgroup with untwisted
restriction. The paired half-modulus factors in the classical composites
cancel. The theorem mirabolicBernsteinZelevinsky_smoothTerms places all
these terms in the smooth category and proves the right term is exactly
inflated from its smooth lower general-linear representation.

[MirabolicBernsteinZelevinskyNaturality.lean](MirabolicBernsteinZelevinskyNaturality.lean)
proves both commuting squares for every intertwiner, using the standard
coinvariant maps and the restriction of the standard coinduction map.
In particular the left arrow, not just an arbitrarily chosen
identification of the kernel, is natural.

[MirabolicColumnJointDetection.lean](MirabolicColumnJointDetection.lean)
proves that the ordinary and all translated theta quotients jointly
detect every smooth vector. Finite relation witnesses cover a compact
dual lattice. One uniform finite quotient and the exact double
annihilator identity then give a nonzero scalar multiple of the vector
after summing its character projections. The dual radius is the one
from the actual arithmetic additive character, not an assumed
self-dual integer lattice. The ordinary kernel's evaluations have
support in a compact row shell disjoint from zero; continuous charts
lift it to compact representatives. All compactly induced sections
are obtained by lifting on individual row fibers and gluing with
the shared compact character cuts, now with vector-valued coefficients.

This is the finite-local sequence asserted in Proposition 3.2(e),
with its evaluation-characterized inclusion. The adjunctions and
the separate isomorphisms i′ and j′ in (e) are not formalized here.
This does not assert local GL-to-mirabolic restriction injectivity (Theorem 4.9),
the full iterated derivative filtration, archimedean results, local
functional equations, or global strong multiplicity one. It reuses
the existing matrix groups, compact averaging and coinduction; in
particular the earlier scalar compact induction still uses the same
actual representation and support condition.

For comparison, the public [ordinary coinvariant exactness catalogue
entry](https://andrewodesky.com/rh/lean/GlobalTheory.T.mirabolic_psi_minus_exact/)
concerns preservation of exactness by ordinary coinvariants, rather
than identification of the kernel of the quotient map itself. The
[Tau Ceti compact induction implementation](https://github.com/TauCetiProject/TauCeti/blob/0670fb5269bc23cb10717fced45ebb3c279a9910/TauCeti/RepresentationTheory/Smooth/CompactInduction.lean)
is an antecedent for the general coinduction support construction;
its [Kirillov function-space implementation](https://github.com/TauCetiProject/TauCeti/blob/0670fb5269bc23cb10717fced45ebb3c279a9910/TauCeti/RepresentationTheory/Mirabolic/Kirillov/Functions.lean)
concerns the rank-two p-adic function models. No first-formalization
claim is made, and neither implementation is a dependency.
