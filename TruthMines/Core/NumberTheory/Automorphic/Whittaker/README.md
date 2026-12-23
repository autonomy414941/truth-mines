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
