# All-degree field étale and continuous Galois cohomology

The classical field comparison is stated in J. S. Milne,
[Lectures on Étale Cohomology, §9, “The dimension axiom”, p. 65](https://www.jmilne.org/math/CourseNotes/LEC.pdf#page=65),
and [Stacks Project, Lemma 59.59.2(3), tag 03QU](https://stacks.math.columbia.edu/tag/03QU).
For every field K, separable closure Ω, abelian sheaf F on the actual
small étale site of Spec K, and natural number n, the additive
equivalence

```lean
fieldEtaleContinuousCohomologyEquiv K Ω F n
```

identifies Core's actual `etaleH` with Mathlib's `continuousCohomology`
of the Krull absolute Galois group, with its genuine discrete geometric
stalk representation. The accompanying
`fieldEtaleContinuousCohomologyEquiv_natural` uses the native
coefficient morphisms on both sides. This includes arbitrary infinite
and nontorsion discrete modules and every cohomological degree.

## Proof structure

1. [FieldGaloisNativeResolution.lean](FieldGaloisNativeResolution.lean)
   uses the existing discrete representation lift, now universe
   polymorphic, and the actual iterated native coinduced-term resolution.
   Compactness makes every continuous function space into a discrete
   coefficient module discrete. Joint continuity propagates and
   evaluation at the identity contracts the augmented resolution
   after forgetting the action.
2. [FieldGaloisCoindSkyscraper.lean](FieldGaloisCoindSkyscraper.lean)
   identifies sections of a genuine coinduced module with arbitrary
   functions on a finite Galois fibre by evaluation at the identity.
   The inverse sends a function a to the equivariant section
   x ↦ (g ↦ ρ(g) a(g⁻¹x)). The natural isomorphism is transported
   through the actual étale site equivalence and the adjunction of
   the geometric point.
3. [PointSkyscraperCohomology.lean](PointSkyscraperCohomology.lean)
   proves the standard vanishing of positive-degree global-sections
   cohomology of skyscrapers. Products of surjective abelian group
   morphisms are surjective, hence the skyscraper functor is exact.
   The stalk of the constant integral sheaf is the original projective
   abelian group of integers. The exact adjunction on Ext gives
   acyclicity without assuming injectivity of the coefficient.
4. [FieldGaloisSheafResolution.lean](FieldGaloisSheafResolution.lean)
   and [FieldGaloisSheafAugmentation.lean](FieldGaloisSheafAugmentation.lean)
   transport the native differential and its coefficient morphisms to
   the accepted sheaf equivalence. The actual geometric stalk is
   faithful and exact, so it detects exactness and the augmentation
   kernel. Every resolution term is acyclic by step 3.
5. [SheafAcyclicDimensionShift.lean](SheafAcyclicDimensionShift.lean),
   [SheafAcyclicResolutionComparison.lean](SheafAcyclicResolutionComparison.lean)
   and [SheafAcyclicResolutionAllDegrees.lean](SheafAcyclicResolutionAllDegrees.lean)
   compute the cohomology of an acyclic resolution using short exact
   sequences of consecutive cycles, the actual sheaf Ext long exact
   sequence, iterated connecting maps and the cokernel universal
   property. Degree zero uses the initial kernel. The comparison is
   natural for cochain maps.
6. [FieldGaloisCochains.lean](FieldGaloisCochains.lean) compares the
   complex of global sections with the actual native homogeneous
   continuous cochains by the ordinary sections-invariant comparison
   and the equivalence counit. Forgetting the topology preserves
   homology. [FieldEtaleContinuousCohomology.lean](FieldEtaleContinuousCohomology.lean)
   composes these natural comparisons.

## Scope and formalization context

The result proves the ordinary group comparison in every degree; it is
not a construction of the derived-category RΓ comparison in part (1)
of the Stacks lemma. Nor is it a claim about base-change naturality,
cup products, or étale duality on general schemes.

The pre-existing Mathlib continuous homogeneous cohomology complex,
abelian sheaf Ext, site points, skyscraper adjunction, and exact
functor Ext comparison are used directly. Core's existing field
étale Galois equivalence and stalk comparison are reused rather than
reimplemented. The external AxiomMath/Stacks project has related
formalizations on a separate small-site/discrete-module presentation;
this is an independent native integration, not a mathematical novelty
or first-formalization claim. No external implementation is imported.
